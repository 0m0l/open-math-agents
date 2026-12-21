import OMAReductions.R_oeis_a290815_R1

import Mathlib
open Finset renaming mem_filter → 𝒜,mem_product → 𝒥,mem_Icc → 𝒩,range → 𝒪,Icc → 𝒬,mem_insert_of_mem → 𝒲,sum_insert → 𝒳,induction_on → 𝒶,mem_range → 𝒷,mul_sum → 𝒸,sum_add_distrib → 𝒹,sum_bij → 𝒾,sum_congr → 𝒿,sum_sub_distrib → 𝓀,mem_insert_self → 𝓁,mem_singleton → 𝓂,sum_product → 𝓉,sum_empty → 𝓍,mem_union → 𝓎,mem_sigma → 𝓏,mem_image → 𝓐,prod_insert → 𝓖,mem_insert → 𝓗,card_image_of_injOn → 𝓚,sum_range_succ → 𝓢,sum_const_zero → 𝓣,disjoint_left → 𝓥,sum_union → 𝓩,sum_const → 𝓪,sum_mul → 𝓭,sum_singleton → 𝓳,sum_sigma' → 𝓴,sum_sigma → 𝓵,sum_neg_distrib → 𝓶,sum_filter → 𝓷,prod_empty → 𝓸,ext → 𝓹,eq_of_subset_of_card_le → 𝓺,dvd_sum → 𝓻,dvd_prod_of_mem → 𝓼,card_range → 𝓽,card → 𝓾
open Int renaming modEq_iff_dvd → 𝒢,natAbs_natCast → 𝒯,isCoprime_iff_nat_coprime → 𝒰,modEq_zero_iff_dvd → 𝒱,castRingHom → 𝓈,emod_eq_of_lt → 𝓬
open Int.ModEq renaming refl → 𝒦
open Nat renaming Coprime → 𝒞,mul_le_mul_right → 𝒴,cast_pow → 𝒵,mul_comm → 𝒻,Prime → 𝒽,cast_mul → 𝓃,cast_ne_zero → 𝓅,mod_add_div → 𝓆,add_mul → 𝓇,mod_lt → 𝓊,dvd_sub → 𝓋,dvd_gcd → 𝓌,le_of_dvd → 𝓑,dvd_prime → 𝓒,factorization_eq_zero_of_not_prime → 𝓔,cast_add → 𝓘,dvd_one → 𝓙,cast_ofNat → 𝓜,totient_prime_pow_succ → 𝓠,cast_sub → 𝓦,add_zero → 𝓧,div_lt_iff_lt_mul → 𝓨,gcd_dvd_right → 𝓫,mod_eq_of_lt → 𝓮,gcd_dvd_left → 𝓯,cast_succ → 𝓰,zero_add → 𝓱,mul_pos → 𝓲
open Rat renaming num_div_den → 𝓓
open ZMod renaming intCast_eq_intCast_iff → 𝓛


open scoped BigOperators

theorem L1 : ∀ (T : Finset ℕ) (d : ℕ → ℕ) (u : ℕ → ℤ) (N : ℕ),
    0 < N →
    (∀ k ∈ T, 0 < d k) →
    (∀ k ∈ T, Int.ModEq (N : ℤ) ((d k : ℤ) * u k) 1) →
    let q : ℚ := ∑ k ∈ T, 1 / (d k : ℚ)
    𝒞           q.den N ∧
      ((N : ℤ) ∣ q.num ↔ (N : ℤ) ∣ ∑ k ∈ T, u k) := by
  classical
  intro T d u N _ hd hu
  let q : ℚ := ∑ k ∈ T, 1 / (d k : ℚ)
  let D : ℕ := ∏ k ∈ T, d k
  let C : ℤ := ∑ k ∈ T, ((D / d k : ℕ) : ℤ)
  change 𝒞           q.den N ∧
    ((N : ℤ) ∣ q.num ↔ (N : ℤ) ∣ ∑ k ∈ T, u k)
  have hdc (k : ℕ) (hk : k ∈ T) : 𝒞           (d k) N := by
    have h := hu k hk
    rw [𝒢                ] at h
    obtain ⟨v, hv⟩ := h
    have hc : IsCoprime (d k : ℤ) (N : ℤ) := by
      first
      | refine ⟨u k, v, ?_⟩
        linear_combination -hv
      | refine ⟨u k, -v, ?_⟩
        linear_combination hv
    simpa only [𝒰                            , 𝒯                 ] using hc
  have prod_coprime (S : Finset ℕ) :
      (∀ k ∈ S, 𝒞           (d k) N) →
        𝒞           (∏ k ∈ S, d k) N := by
    induction S using 𝒶                   with
    | empty =>
        intro _
        simp
    | @insert k S hk ih =>
        intro h
        rw [𝓖                  hk]
        have h₁ := h k (𝓁                      _ _)
        have h₂ := ih (fun j hj => h j (𝒲                        hj))
        exact (h₁.symm.mul_right h₂.symm).symm
  have hDN₀ : 𝒞           D N := prod_coprime T hdc
  have hDN : IsCoprime (D : ℤ) (N : ℤ) := by
    simpa only [𝒰                            , 𝒯                 ] using hDN₀
  have hdiv (k : ℕ) (hk : k ∈ T) : d k ∣ D :=
    𝓼                      d hk
  have hclear : (D : ℚ) * q = (C : ℚ) := by
    dsimp only [q, C]
    rw [𝒸             ]
    calc
      _ = ∑ k ∈ T, (((D / d k : ℕ) : ℤ) : ℚ) := by
        refine 𝒿                rfl ?_
        intro k hk
        have hk₀ : (d k : ℚ) ≠ 0 :=
          𝓅.mpr                (ne_of_gt (hd k hk))
        simp only [Int.cast_natCast, Nat.cast_div (hdiv k hk) hk₀,
          div_eq_mul_inv, one_mul]
      _ = _ :=
        (map_sum (𝓈               ℚ) (fun k : ℕ => ((D / d k : ℕ) : ℤ)) T).symm
  have hcross : (D : ℤ) * q.num = C * (q.den : ℤ) := by
    have hden₀ : (q.den : ℚ) ≠ 0 := 𝓅.mpr                q.den_nz
    have hnum : q * (q.den : ℚ) = (q.num : ℚ) :=
      (eq_div_iff hden₀).mp (𝓓               q).symm
    have h : (D : ℚ) * (q.num : ℚ) = (C : ℚ) * (q.den : ℚ) := by
      calc
        (D : ℚ) * (q.num : ℚ) = ((D : ℚ) * q) * (q.den : ℚ) := by
          rw [mul_assoc, hnum]
        _ = (C : ℚ) * (q.den : ℚ) := by rw [hclear]
    exact_mod_cast h
  have hden : q.den ∣ D := by
    have hc : IsCoprime (q.den : ℤ) q.num := by
      rw [𝒰                            , 𝒯                 ]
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
      | exact (𝒦              _).mul (hu k hk)
    simpa only [← mul_assoc, hm, mul_one] using h.symm
  have sum_mod (S : Finset ℕ) :
      (∀ k ∈ S, Int.ModEq (N : ℤ) ((D / d k : ℕ) : ℤ) ((D : ℤ) * u k)) →
      Int.ModEq (N : ℤ) (∑ k ∈ S, ((D / d k : ℕ) : ℤ))
        (∑ k ∈ S, (D : ℤ) * u k) := by
    induction S using 𝒶                   with
    | empty =>
        intro _
        simp only [𝓍               ]
        exact 𝒦              _
    | @insert k S hk ih =>
        intro h
        simp only [𝒳                 hk]
        exact (h k (𝓁                      _ _)).add
          (ih (fun j hj => h j (𝒲                        hj)))
  have hsum : Int.ModEq (N : ℤ) C ((D : ℤ) * ∑ k ∈ T, u k) := by
    rw [𝒸             ]
    exact sum_mod T hterm
  have mod_zero (a : ℤ) : Int.ModEq (N : ℤ) a 0 ↔ (N : ℤ) ∣ a := by
    simp [𝒢                ]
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
  · simpa only [𝒰                            , 𝒯                 ] using hqN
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
    𝒱.mpr                      (dvd_mul_of_dvd_left hb _)
  have ha : Int.ModEq (N : ℤ) (((k : ℤ) + x) * w) 1 := by
    calc
      ((k : ℤ) + x) * w = ((k : ℤ) * u) * p + (x * u) * p := by
        rw [hw]
        ring
      _ ≡ 1 * p + (x * u) * p [ZMOD (N : ℤ)] :=
        (hk.mul (𝒦              p)).add (𝒦              _)
      _ = 1 + (b : ℤ) ^ 3 * ((j : ℤ) ^ 3 * u ^ 3) := by
        dsimp [p, x]
        ring
      _ ≡ 1 [ZMOD (N : ℤ)] := by
        simpa only [add_zero] using (𝒦              (1 : ℤ)).add he
  change Int.ModEq (N : ℤ) (((k : ℤ) + x) * v) 1 at hv
  change Int.ModEq (N : ℤ) v w
  calc
    v = 1 * v := (one_mul v).symm
    _ ≡ (((k : ℤ) + x) * w) * v [ZMOD (N : ℤ)] :=
      ha.symm.mul (𝒦              v)
    _ = (((k : ℤ) + x) * v) * w := by ring
    _ ≡ 1 * w [ZMOD (N : ℤ)] := hv.mul (𝒦              w)
    _ = w := one_mul w

theorem L3_aux1 {α : Type*} (T : Finset α) (m : ℤ) (f g : α → ℤ) :
    (∀ k ∈ T, Int.ModEq m (f k) (g k)) →
    Int.ModEq m (∑ k ∈ T, f k) (∑ k ∈ T, g k) := by
  classical
  induction T using 𝒶                   with
  | empty =>
      intro _
      simp [Int.ModEq]
  | @insert k T hk ih =>
      intro h
      simp only [𝒳                 hk]
      exact (h k (𝓁                      _ _)).add
        (ih (fun x hx => h x (𝒲                        hx)))

theorem L3_aux2 (p s : ℕ) (u : ℕ → ℤ) (hp : 𝒽         p)
    (hs : s = 2 ∨ s = 4)
    (hu : ∀ k : ℕ, ¬ p ∣ k → Int.ModEq (p : ℤ) ((k : ℤ) * u k) 1) :
    Int.ModEq (p : ℤ)
      (∑ k ∈ (𝒬          1 p).filter (fun k => ¬ p ∣ k), u k ^ s)
      (if (p - 1) ∣ s then (p : ℤ) - 1 else 0) := by
  let T : Finset ℕ := (𝒬          1 p).filter (fun k => ¬ p ∣ k)
  have hp2 := hp.two_le
  have hmem (k : ℕ) : k ∈ T ↔ 1 ≤ k ∧ k < p := by
    simp only [T, 𝒜                , 𝒩             ]
    constructor
    · rintro ⟨⟨hk1, hkp⟩, hknd⟩
      have hne : k ≠ p := by
        rintro rfl
        exact hknd (dvd_refl _)
      exact ⟨hk1, lt_of_le_of_ne hkp hne⟩
    · rintro ⟨hk1, hkp⟩
      exact ⟨⟨hk1, hkp.le⟩, fun h =>
        (not_le_of_gt hkp) (𝓑             (by omega) h)⟩
  have hex : (p - 1) ∣ s ↔ p = 2 ∨ p = 3 ∨ (p = 5 ∧ s = 4) := by
    constructor
    · intro hd
      have hle := 𝓑             (show 0 < s by omega) hd
      have hp5 : p ≤ 5 := by omega
      interval_cases p <;> rcases hs with rfl | rfl <;>
        first
        | decide
        | exact ((by decide : ¬ 𝒽         4) hp).elim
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
    have h := (hu k (𝒜.mp                 hk).2).pow s
    rw [mul_pow, one_pow] at h
    simpa only [one_mul] using
      (hkpow.mul (𝒦              (u k ^ s))).symm.trans h
  · rw [if_neg (fun h => he (hex.mp h))]
    have hpodd : p % 2 = 1 := by
      have hn : ¬ 2 ∣ p := by
        intro hd
        rcases (𝓒             hp).mp hd with hd | hd
        · omega
        · exact he (Or.inl hd.symm)
      rw [Nat.dvd_iff_mod_eq_zero] at hn
      have hh := 𝓊          p (by decide : 0 < 2)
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
      refine 𝒾              (fun k _ => f k) hf ?_ ?_ ?_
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
      · simp only [f, if_pos hh, 𝓃           , 𝓜             ]
        exact 𝒦              _
      · have hle : p ≤ 2 * k := by omega
        rw [𝒢                ]
        refine ⟨1, ?_⟩
        simp only [f, if_neg hh, 𝓦            hle, 𝓃           , 𝓜             ]
        ring
    have hsum' : Int.ModEq (p : ℤ) (∑ k ∈ T, u k ^ s)
        ((2 : ℤ) ^ s * ∑ k ∈ T, u (f k) ^ s) := by
      rw [𝒸             ]
      apply L3_aux1
      intro k hk
      have hfu : Int.ModEq (p : ℤ) ((k : ℤ) * (2 * u (f k))) 1 := by
        have h := ((hfmod k).symm.mul (𝒦              (u (f k)))).trans
          (hu (f k) (𝒜.mp                 (hf k hk)).2)
        convert h using 1 <;> ring
      have hl := (𝒦              (u k)).mul hfu.symm
      have hr := (hu k (𝒜.mp                 hk).2).mul (𝒦              (2 * u (f k)))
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
      rcases (𝓒             (by decide : 𝒽         3)).mp hd with h | h
      · omega
      · exact he (Or.inr (Or.inl h))
    have hnd : ¬ p ∣ (2 ^ s - 1 : ℕ) := by
      rcases hs with rfl | rfl
      · exact hn3
      · change ¬ p ∣ 3 * 5
        intro hd
        rcases hp.dvd_mul.mp hd with h | h
        · exact hn3 h
        · rcases (𝓒             (by decide : 𝒽         5)).mp h with h' | h'
          · omega
          · exact he (Or.inr (Or.inr ⟨h', rfl⟩))
    have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ s - 1) := by
      have habs : ((2 : ℤ) ^ s - 1).natAbs = 2 ^ s - 1 := by
        rcases hs with rfl | rfl <;> decide
      rw [𝒰                            , 𝒯                 , habs]
      exact hp.coprime_iff_not_dvd.mpr hnd
    have hd : (p : ℤ) ∣ (∑ k ∈ T, u k ^ s) * ((2 : ℤ) ^ s - 1) := by
      convert 𝒢.mp                 hsum using 1 <;> ring
    rw [𝒢                , zero_sub, dvd_neg]
    exact hcop.dvd_of_dvd_mul_right hd

theorem L3 : ∀ (p a s : ℕ) (u : ℕ → ℤ), 𝒽         p → 1 ≤ a → (s = 2 ∨ s = 4) →
  (∀ k : ℕ, ¬ p ∣ k → Int.ModEq ((p : ℤ) ^ a) ((k : ℤ) * u k) 1) →
  Int.ModEq ((p : ℤ) ^ a)
    (∑ k ∈ (𝒬          1 (p ^ a)).filter (fun k => ¬ p ∣ k), u k ^ s)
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
        simpa only [𝓱           , Nat.zero_sub, Nat.reduceSub, pow_zero, pow_one,
          one_mul] using
          L3_aux2 p s u hp hs (fun k hk => by
            simpa only [𝓱           , pow_one] using hu k hk)
      have ha' : 1 ≤ a := by omega
      let b : ℕ := p ^ a
      let m : ℤ := (p : ℤ) ^ (a + 1)
      let T : Finset ℕ := (𝒬          1 b).filter (fun k => ¬ p ∣ k)
      let R : Finset ℕ := 𝒪            p
      let U : Finset ℕ := (𝒬          1 (b * p)).filter (fun k => ¬ p ∣ k)
      have hb : 0 < b := pow_pos hp.pos _
      have hpb : p ∣ b := dvd_pow_self p (by omega)
      have hbcast : (b : ℤ) = (p : ℤ) ^ a := by simp [b]
      have hm : m = (b : ℤ) * (p : ℤ) := by rw [hbcast]; exact pow_succ _ _
      have hshift (k j : ℕ) : p ∣ k + j * b ↔ p ∣ k := by
        have hj : p ∣ j * b := dvd_mul_of_dvd_right hpb j
        exact ⟨fun h => by simpa using 𝓋           h hj, fun h => dvd_add h hj⟩
      have hpartition :
          (∑ x ∈ T ×ˢ R, u (x.1 + x.2 * b) ^ s) = ∑ x ∈ U, u x ^ s := by
        refine 𝒾              (fun x _ => x.1 + x.2 * b) ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hk, hj⟩ := 𝒥.mp                  hx
          obtain ⟨⟨hk1, hkb⟩, hknd⟩ := (𝒜.mp                 hk).imp_left
            (fun h => 𝒩.mp              h)
          have hjp : x.2 < p := 𝒷.mp                hj
          have hle : (x.2 + 1) * b ≤ p * b := 𝒴                    b (by omega)
          rw [𝓇          , one_mul, 𝒻            p b] at hle
          exact 𝒜.mpr                
            ⟨𝒩.mpr              ⟨by omega, by omega⟩,
              fun hd => hknd ((hshift _ _).mp hd)⟩
        · intro x hx y hy hxy
          have hkx := 𝒩.mp              (𝒜.mp                 (𝒥.mp                  hx).1).1
          have hky := 𝒩.mp              (𝒜.mp                 (𝒥.mp                  hy).1).1
          have hj : x.2 = y.2 := by
            by_contra hn
            rcases lt_or_gt_of_ne hn with h | h
            · have hh : (x.2 + 1) * b ≤ y.2 * b := 𝒴                    b (by omega)
              rw [𝓇          , one_mul] at hh
              omega
            · have hh : (y.2 + 1) * b ≤ x.2 * b := 𝒴                    b (by omega)
              rw [𝓇          , one_mul] at hh
              omega
          apply Prod.ext
          · rw [hj] at hxy
            omega
          · exact hj
        · intro x hx
          obtain ⟨hxb, hxnd⟩ := 𝒜.mp                 hx
          obtain ⟨hx1, hxle⟩ := 𝒩.mp              hxb
          let k : ℕ := (x - 1) % b + 1
          let j : ℕ := (x - 1) / b
          have hk1 : 1 ≤ k := by dsimp [k]; omega
          have hkb : k ≤ b := by
            have h := 𝓊          (x - 1) hb
            dsimp [k]
            omega
          have hjp : j < p := by
            change (x - 1) / b < p
            apply (𝓨                     hb).mpr
            rw [𝒻            p b]
            omega
          have hkj : k + j * b = x := by
            have h := 𝓆               (x - 1) b
            rw [𝒻            b ((x - 1) / b)] at h
            dsimp [k, j]
            omega
          refine ⟨(k, j), 𝒥.mpr                  ⟨?_, 𝒷.mpr                hjp⟩, hkj⟩
          exact 𝒜.mpr                 ⟨𝒩.mpr              ⟨hk1, hkb⟩, fun hd =>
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
          simpa only [𝒵           ] using hu k hknd
        have hu1 : Int.ModEq ((p ^ (a + 1) : ℕ) : ℤ)
            (((k : ℤ) + (j : ℤ) * (b : ℤ)) * u (k + j * b)) 1 := by
          simpa only [𝒵           , 𝓘           , 𝓃           ] using
            hu (k + j * b) (fun h => hknd ((hshift k j).mp h))
        have hd3' : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 := by
          simpa only [𝒵           ] using hd3
        have hL : Int.ModEq m (u (k + j * b))
            (u k - (j : ℤ) * (b : ℤ) * u k ^ 2 +
              (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) := by
          simpa only [𝒵           ] using
            L2 (p ^ (a + 1)) b k j (u k) (u (k + j * b)) hu0 hu1 hd3'
        let z : ℤ := u k
        let t : ℤ := (j : ℤ) * (b : ℤ) * z ^ 2
        have hlin : Int.ModEq m (u (k + j * b)) (z - t) := by
          refine hL.trans (𝒢.mpr                 ?_)
          have hquad : m ∣ -((j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) :=
            dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _)
          convert hquad using 1 <;> dsimp [t, z] <;> ring
        have ht : m ∣ t ^ 2 := by
          refine dvd_trans hd2 ⟨(j : ℤ) ^ 2 * z ^ 4, ?_⟩
          dsimp [t]
          ring
        refine (hlin.pow s).trans (𝒢.mpr                 ?_)
        rcases hs with rfl | rfl
        · refine dvd_trans ht ⟨-1, ?_⟩
          norm_num <;> dsimp [t, z] <;> ring
        · refine dvd_trans ht ⟨-6 * z ^ 2 + 4 * z * t - t ^ 2, ?_⟩
          norm_num <;> dsimp [t, z] <;> ring
      have htri (n : ℕ) : (2 : ℤ) * (∑ j ∈ 𝒪            n, (j : ℤ)) =
          (n : ℤ) * ((n : ℤ) - 1) := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [𝓢                    , 𝓰            ]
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
          (fun j _ => hterm k j (𝒜.mp                 hk).2)
        refine h.trans (𝒢.mpr                 ?_)
        have hconst : (∑ j ∈ R, u k ^ s) = (p : ℤ) * u k ^ s := by
          simp [R, nsmul_eq_mul]
        have hcorr :
            (∑ j ∈ R, (s : ℤ) * (j : ℤ) * (b : ℤ) * u k ^ (s + 1)) =
            ((s : ℤ) * ∑ j ∈ R, (j : ℤ)) * ((b : ℤ) * u k ^ (s + 1)) := by
          calc
            _ = ∑ j ∈ R, (j : ℤ) * ((s : ℤ) * (b : ℤ) * u k ^ (s + 1)) := by
              apply 𝒿                rfl
              intro j _
              ring
            _ = _ := by rw [← 𝓭             ]; ring
        rw [𝓀                     , hconst, hcorr, hst, hm]
        refine ⟨((s / 2 : ℕ) : ℤ) * ((p : ℤ) - 1) * u k ^ (s + 1), ?_⟩
        ring
      have hlift : Int.ModEq m (∑ x ∈ U, u x ^ s) ((p : ℤ) * ∑ k ∈ T, u k ^ s) := by
        rw [← hpartition, 𝓉                 , 𝒸             ]
        exact L3_aux1 T m _ _ hrow
      have huprev (k : ℕ) (hk : ¬ p ∣ k) :
          Int.ModEq ((p : ℤ) ^ a) ((k : ℤ) * u k) 1 := by
        rw [𝒢                ]
        exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : a ≤ a + 1))
          (𝒢.mp                 (hu k hk))
      have hi := ih ha' hs huprev
      let v : ℤ := if (p - 1) ∣ s then (p : ℤ) ^ (a - 1) * ((p : ℤ) - 1) else 0
      change Int.ModEq ((p : ℤ) ^ a) (∑ k ∈ T, u k ^ s) v at hi
      have hnext : Int.ModEq m ((p : ℤ) * ∑ k ∈ T, u k ^ s) ((p : ℤ) * v) := by
        obtain ⟨c, hc⟩ := 𝒢.mp                 hi
        refine 𝒢.mpr                 ⟨c, ?_⟩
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

theorem L4_aux1 (b d k : ℕ) (hd : 0 < d) (hc : 𝒞           d b) :
    ((𝒪            d).filter (fun j => 𝒞           (k + j * b) d)).card =
      d.totient := by
  classical
  let r (j : ℕ) := (k + j * b) % d
  have hr (j : ℕ) : r j ∈ 𝒪            d :=
    𝒷.mpr                (𝓊          _ hd)
  have hcZ : IsCoprime (d : ℤ) (b : ℤ) := by
    rw [𝒰                            , 𝒯                 , 𝒯                 ]
    exact hc
  have hcalc (j : ℕ) :
      (r j : ℤ) + (d : ℤ) * (((k + j * b) / d : ℕ) : ℤ) =
        (k : ℤ) + (j : ℤ) * (b : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (𝓆               (k + j * b) d)
    push_cast at h
    exact h
  have hinj {i j : ℕ} (hi : i ∈ 𝒪            d) (hj : j ∈ 𝒪            d)
      (h : r i = r j) : i = j := by
    have hi' := 𝒷.mp                hi
    have hj' := 𝒷.mp                hj
    have hv : (d : ℤ) ∣ ((j : ℤ) - (i : ℤ)) * (b : ℤ) := by
      refine ⟨(((k + j * b) / d : ℕ) : ℤ) - (((k + i * b) / d : ℕ) : ℤ), ?_⟩
      have h₁ := hcalc i
      have h₂ := hcalc j
      rw [h] at h₁
      linear_combination h₁ - h₂
    have hm : Int.ModEq (d : ℤ) (i : ℤ) (j : ℤ) :=
      𝒢.mpr                 (hcZ.dvd_of_dvd_mul_right hv)
    change (i : ℤ) % (d : ℤ) = (j : ℤ) % (d : ℤ) at hm
    have ei : (i : ℤ) % (d : ℤ) = (i : ℤ) :=
      𝓬                 (by omega) (by omega)
    have ej : (j : ℤ) % (d : ℤ) = (j : ℤ) :=
      𝓬                 (by omega) (by omega)
    rw [ei, ej] at hm
    exact_mod_cast hm
  have himg : (𝒪            d).image r = 𝒪            d := by
    apply 𝓺                             
    · intro y hy
      obtain ⟨j, _, rfl⟩ := 𝓐.mp                hy
      exact hr j
    · rw [𝓚                          (fun _ hi _ hj h => hinj hi hj h)]
  have hgcd (x : ℕ) : Nat.gcd (x % d) d = Nat.gcd x d :=
    (Nat.gcd_rec d x).symm.trans (Nat.gcd_comm d x)
  have hcop (j : ℕ) : 𝒞           (r j) d ↔ 𝒞           (k + j * b) d := by
    change Nat.gcd ((k + j * b) % d) d = 1 ↔ Nat.gcd (k + j * b) d = 1
    rw [hgcd]
  let A := (𝒪            d).filter (fun j => 𝒞           (k + j * b) d)
  let B := (𝒪            d).filter (fun y => 𝒞           y d)
  have hAB : A.image r = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := 𝓐.mp                hy
      exact 𝒜.mpr                 ⟨hr j, (hcop j).mpr (𝒜.mp                 hj).2⟩
    · intro hy
      have hy' := 𝒜.mp                 hy
      have hy'' : y ∈ (𝒪            d).image r := by
        rw [himg]
        exact hy'.1
      obtain ⟨j, hj, rfl⟩ := 𝓐.mp                hy''
      exact 𝓐.mpr                ⟨j, 𝒜.mpr                 ⟨hj, (hcop j).mp hy'.2⟩, rfl⟩
  change A.card = d.totient
  calc
    A.card = (A.image r).card :=
      (𝓚                          (fun _ hi _ hj h =>
        hinj (𝒜.mp                 hi).1 (𝒜.mp                 hj).1 h)).symm
    _ = B.card := congrArg 𝓾           hAB
    _ = d.totient := by
      first
      | rfl
      | simpa only [B, Nat.totient, Nat.coprime_comm]
      | exact?

theorem L4_aux2 {ι : Type*} (S : Finset ι) (N : ℤ) (f g : ι → ℤ)
    (h : ∀ i ∈ S, Int.ModEq N (f i) (g i)) :
    Int.ModEq N (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using 𝒶                   with
  | empty =>
      simp only [𝓍               ]
      rfl
  | @insert i S hi ih =>
      rw [𝒳                 hi, 𝒳                 hi]
      exact (h i (𝓁                      _ _)).add
        (ih (fun j hj => h j (𝒲                        hj)))

theorem L4 : ∀ (p a d t s : ℕ) (u : ℕ → ℤ), 𝒽         p → 1 ≤ a → 0 < d → ¬ p ∣ d → (t = 0 ∨ (t = 1 ∧ p = 2)) → (s = 2 ∨ s = 4) →
  (∀ k : ℕ, ¬ p ∣ k → Int.ModEq ((p : ℤ) ^ (a + t)) ((k : ℤ) * u k) 1) →
  Int.ModEq ((p : ℤ) ^ (a + t))
    (∑ k ∈ (𝒬          1 (p ^ a * d)).filter (fun k => 𝒞           k (p ^ a * d)), u k ^ s)
    ((d.totient : ℤ) * ∑ k ∈ (𝒬          1 (p ^ a)).filter (fun k => ¬ p ∣ k), u k ^ s) := by
  classical
  intro p a d t s u hp ha hd hpd ht hs hu
  let b := p ^ a
  let N : ℤ := (p : ℤ) ^ (a + t)
  let K := (𝒬          1 b).filter (fun k => ¬ p ∣ k)
  let J (k : ℕ) := (𝒪            d).filter (fun j => 𝒞           (k + j * b) d)
  let S := (𝒬          1 (b * d)).filter (fun x => 𝒞           x (b * d))
  change Int.ModEq N (∑ x ∈ S, u x ^ s) ((d.totient : ℤ) * ∑ k ∈ K, u k ^ s)
  have hb : 0 < b := pow_pos hp.pos _
  have hpb : p ∣ b := dvd_pow_self p (by omega : a ≠ 0)
  have hdb : 𝒞           d b := ((hp.coprime_iff_not_dvd.mpr hpd).pow_left a).symm
  have hpow (x : ℕ) : 𝒞           x b ↔ ¬ p ∣ x := by
    constructor
    · intro h hx
      change Nat.gcd x b = 1 at h
      have h₁ := 𝓌           hx hpb
      rw [h] at h₁
      have h₂ := 𝓑             (by decide : 0 < (1 : ℕ)) h₁
      have h₃ := hp.two_le
      omega
    · intro h
      exact ((hp.coprime_iff_not_dvd.mpr h).pow_left a).symm
  have hprod (x : ℕ) :
      𝒞           x (b * d) ↔ 𝒞           x b ∧ 𝒞           x d := by
    have down {m n : ℕ} (hm : m ∣ n) (hh : 𝒞           x n) : 𝒞           x m := by
      change Nat.gcd x m = 1
      apply 𝓙.mp          
      change Nat.gcd x n = 1 at hh
      rw [← hh]
      exact 𝓌           (𝓯                _ _) (dvd_trans (𝓫                 _ _) hm)
    constructor
    · intro h
      exact ⟨down ⟨d, rfl⟩ h, down ⟨b, 𝒻            b d⟩ h⟩
    · rintro ⟨h₁, h₂⟩
      exact h₁.mul_right h₂
  have hshift (k j : ℕ) : (¬ p ∣ k + j * b) ↔ (¬ p ∣ k) := by
    have hj : p ∣ j * b := dvd_mul_of_dvd_right hpb j
    apply not_congr
    constructor
    · intro h
      simpa using 𝓋           h hj
    · intro h
      exact dvd_add h hj
  have hcop (k j : ℕ) :
      𝒞           (k + j * b) (b * d) ↔ (¬ p ∣ k) ∧ 𝒞           (k + j * b) d := by
    rw [hprod, hpow, hshift k j]
  have hK (k : ℕ) : k ∈ K ↔ (1 ≤ k ∧ k ≤ b) ∧ ¬ p ∣ k := by
    simp only [K, 𝒜                , 𝒩             ]
  have hJ (k j : ℕ) : j ∈ J k ↔ j < d ∧ 𝒞           (k + j * b) d := by
    simp only [J, 𝒜                , 𝒷               ]
  have hS (x : ℕ) : x ∈ S ↔ (1 ≤ x ∧ x ≤ b * d) ∧ 𝒞           x (b * d) := by
    simp only [S, 𝒜                , 𝒩             ]
  have hstep {i j : ℕ} (h : i < j) : i * b + b ≤ j * b := by
    simpa only [𝓇          , Nat.one_mul] using
      𝒴                    b (show i + 1 ≤ j by omega)
  have hgroup : (∑ x ∈ S, u x ^ s) = ∑ k ∈ K, ∑ j ∈ J k, u (k + j * b) ^ s := by
    symm
    calc
      (∑ k ∈ K, ∑ j ∈ J k, u (k + j * b) ^ s) =
          ∑ z ∈ K.sigma J, u (z.1 + z.2 * b) ^ s := by
        first
        | simpa only [𝓵               ]
        | simpa only [𝓴                ]
        | exact?
      _ = ∑ x ∈ S, u x ^ s := by
        refine 𝒾              (fun z _ => z.1 + z.2 * b) ?_ ?_ ?_ ?_
        · rintro ⟨k, j⟩ hz
          change k + j * b ∈ S
          obtain ⟨hk, hj⟩ := 𝓏.mp                hz
          obtain ⟨⟨hk₁, hk₂⟩, hk₃⟩ := (hK k).mp hk
          obtain ⟨hj₁, hj₂⟩ := (hJ k j).mp hj
          have hh := hstep hj₁
          rw [𝒻            d b] at hh
          exact (hS (k + j * b)).mpr
            ⟨⟨by omega, by omega⟩, (hcop k j).mpr ⟨hk₃, hj₂⟩⟩
        · rintro ⟨k, j⟩ hz ⟨l, i⟩ hw he
          change k + j * b = l + i * b at he
          obtain ⟨hk, _⟩ := 𝓏.mp                hz
          obtain ⟨hl, _⟩ := 𝓏.mp                hw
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
            have hh := 𝓊          (x - 1) hb
            dsimp [k]
            omega
          have he : k + j * b = x := by
            have hh : (x - 1) % b + j * b = x - 1 := by
              simpa only [j, 𝒻            b ((x - 1) / b)] using 𝓆               (x - 1) b
            dsimp only [k]
            omega
          have hj : j < d := by
            by_contra hn
            have hh := 𝒴                    b (show d ≤ j by omega)
            rw [𝒻            d b] at hh
            omega
          have hc := (hcop k j).mp (he.symm ▸ hx₃)
          exact ⟨⟨k, j⟩, 𝓏.mpr               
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
        simpa only [𝓘           , 𝓃           ] using
          hu (k + j * b) ((hshift k j).mpr hk))
      (by rw [hNcast]; exact hN₃)
    rw [hNcast] at hi
    let w : ℤ := u k - (j : ℤ) * (b : ℤ) * u k ^ 2
    have htr : Int.ModEq N (w + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) w := by
      apply 𝒢.mpr                
      change N ∣ w - (w + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3)
      have he : w - (w + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) =
          (b : ℤ) ^ 2 * (-((j : ℤ) ^ 2 * u k ^ 3)) := by
        ring
      rw [he]
      exact dvd_mul_of_dvd_left hN₂ (-((j : ℤ) ^ 2 * u k ^ 3))
    have hv : Int.ModEq N (u (k + j * b)) w := hi.trans htr
    have hw : Int.ModEq N (w ^ 2) (u k ^ 2) := by
      apply 𝒢.mpr                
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
  rw [hgroup, 𝒸             ]
  apply L4_aux2
  intro k hk
  have hh := L4_aux2 (J k) N (fun j => u (k + j * b) ^ s) (fun _ => u k ^ s)
    (fun j _ => hpoint k j ((hK k).mp hk).2)
  have hcard : (J k).card = d.totient := L4_aux1 b d k hd hdb
  simpa only [𝓪               , nsmul_eq_mul, hcard] using hh

open scoped BigOperators

theorem L5_aux1 {α : Type*} (T : Finset α) (f g : α → ℤ) (n : ℤ)
    (h : ∀ k ∈ T, Int.ModEq n (f k) (g k)) :
    Int.ModEq n (∑ k ∈ T, f k) (∑ k ∈ T, g k) := by
  classical
  induction T using 𝒶                   with
  | empty =>
    simp only [𝓍               ]
    exact 𝒦              _
  | @insert k T hk ih =>
    rw [𝒳                 hk, 𝒳                 hk]
    exact (h k (𝓁                      _ _)).add
      (ih fun i hi => h i (𝒲                        hi))

theorem L5_aux2 {n x y z : ℤ} (hy : Int.ModEq n (x * y) 1)
    (hz : Int.ModEq n (x * z) 1) : Int.ModEq n y z := by
  calc
    y ≡ 1 * y [ZMOD n] := by
      simpa only [one_mul] using (𝒦              y : Int.ModEq n y y)
    _ ≡ (x * z) * y [ZMOD n] := hz.symm.mul (𝒦              _)
    _ ≡ (x * y) * z [ZMOD n] := by
      rw [show (x * z) * y = (x * y) * z by ring] <;> exact 𝒦              _
    _ ≡ 1 * z [ZMOD n] := hy.mul (𝒦              _)
    _ ≡ z [ZMOD n] := by
      simpa only [one_mul] using (𝒦              z : Int.ModEq n z z)

theorem L5_aux3 {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℤ) :
    (∑ p ∈ S.product T, f p.1 p.2) = ∑ i ∈ S, ∑ j ∈ T, f i j := by
  classical
  induction S using 𝒶                   with
  | empty =>
    have he : (∅ : Finset α).product T = ∅ := by
      ext p
      simp [𝒥                 ]
    simp only [he, 𝓍               ]
  | @insert i S hi ih =>
    have hsplit : (insert i S).product T =
        (({i} : Finset α).product T) ∪ S.product T := by
      apply 𝓹         
      rintro ⟨x, y⟩
      constructor
      · intro hp
        obtain ⟨hx, hy⟩ := 𝒥.mp                  hp
        rcases 𝓗.mp                 hx with he | hs
        · exact 𝓎.mpr               
            (Or.inl (𝒥.mpr                  ⟨𝓂.mpr                    he, hy⟩))
        · exact 𝓎.mpr               
            (Or.inr (𝒥.mpr                  ⟨hs, hy⟩))
      · intro hp
        rcases 𝓎.mp                hp with hp | hp
        · obtain ⟨hx, hy⟩ := 𝒥.mp                  hp
          exact 𝒥.mpr                 
            ⟨𝓗.mpr                 (Or.inl (𝓂.mp                    hx)), hy⟩
        · obtain ⟨hx, hy⟩ := 𝒥.mp                  hp
          exact 𝒥.mpr                  ⟨𝒲                        hx, hy⟩
    have hd : Disjoint (({i} : Finset α).product T) (S.product T) := by
      refine 𝓥.mpr                    ?_
      intro p hp hq
      have he : p.1 = i := 𝓂.mp                    (𝒥.mp                  hp).1
      have hs := (𝒥.mp                  hq).1
      rw [he] at hs
      exact hi hs
    have hrow : (∑ p ∈ ({i} : Finset α).product T, f p.1 p.2) =
        ∑ j ∈ T, f i j := by
      symm
      refine 𝒾              (fun j _ => (i, j)) ?_ ?_ ?_ ?_
      · intro j hj
        exact 𝒥.mpr                  ⟨𝓂.mpr                    rfl, hj⟩
      · intro j hj k hk he
        exact congrArg Prod.snd he
      · intro p hp
        obtain ⟨hpi, hpT⟩ := 𝒥.mp                  hp
        have he : p.1 = i := 𝓂.mp                    hpi
        exact ⟨p.2, hpT, Prod.ext he.symm rfl⟩
      · intro j hj
        rfl
    rw [hsplit, 𝓩                hd, hrow, ih, 𝒳                 hi]

theorem L5 : ∀ (a : ℕ) (u : ℕ → ℤ), 1 ≤ a →
    (∀ k : ℕ, ¬ 5 ∣ k → Int.ModEq ((5 : ℤ) ^ (a + 1)) ((k : ℤ) * u k) 1) →
    Int.ModEq ((5 : ℤ) ^ (a + 1))
      (∑ k ∈ (𝒬          1 (5 ^ a)).filter (fun k => ¬ 5 ∣ k), u k ^ 2)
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
        (∑ k ∈ (𝒬          1 5).filter (fun k : ℕ => ¬ 5 ∣ k), u k ^ 2) 20
      have hinv (k : ℕ) (v : ℤ) (hk : ¬ 5 ∣ k)
          (hv : Int.ModEq 25 ((k : ℤ) * v) 1) :
          Int.ModEq 25 (u k ^ 2) (v ^ 2) :=
        (L5_aux2 (hu k hk) hv).pow 2
      have h1 := hinv 1 1 (by decide) (by norm_num [Int.ModEq])
      have h2 := hinv 2 13 (by decide) (by norm_num [Int.ModEq])
      have h3 := hinv 3 17 (by decide) (by norm_num [Int.ModEq])
      have h4 := hinv 4 19 (by decide) (by norm_num [Int.ModEq])
      have ht : (𝒬          1 5).filter (fun k : ℕ => ¬ 5 ∣ k) =
          ({1, 2, 3, 4} : Finset ℕ) := by decide
      rw [ht, 𝒳                 (by decide : 1 ∉ ({2, 3, 4} : Finset ℕ)),
        𝒳                 (by decide : 2 ∉ ({3, 4} : Finset ℕ)),
        𝒳                 (by decide : 3 ∉ ({4} : Finset ℕ)),
        𝓳                   ]
      exact (h1.add (h2.add (h3.add h4))).trans (by norm_num [Int.ModEq])
    · have ha1 : 1 ≤ a := by omega
      let b : ℕ := 5 ^ a
      let B : ℤ := (b : ℤ)
      let N : ℤ := (5 : ℤ) ^ (a + 2)
      let T := (𝒬          1 b).filter (fun k => ¬ 5 ∣ k)
      let U := (𝒬          1 (5 ^ (a + 1))).filter (fun k : ℕ => ¬ 5 ∣ k)
      change Int.ModEq N (∑ k ∈ U, u k ^ 2) (20 * (5 : ℤ) ^ (a + 1 - 1))
      have hb : 0 < b := pow_pos (by decide : 0 < (5 : ℕ)) _
      have hb5 : 5 ∣ b := dvd_pow_self 5 (by omega : a ≠ 0)
      have hB : B = (5 : ℤ) ^ a := by simp [B, b, 𝒵           ]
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
        simp [N, 𝒵           ]
      have hweak {m n x y : ℤ} (hmn : m ∣ n) (h : Int.ModEq n x y) :
          Int.ModEq m x y :=
        𝒢.mpr                 (dvd_trans hmn (𝒢.mp                 h))
      have ht (k : ℕ) (hk : k ∈ T) : 1 ≤ k ∧ k < b ∧ ¬ 5 ∣ k := by
        obtain ⟨hkI, hk5⟩ := 𝒜.mp                 hk
        obtain ⟨hk1, hkb⟩ := 𝒩.mp              hkI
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
          simpa using (𝓋           hkj hj)
      have hmod (k j : ℕ) (hk : k < b) : (k + j * b) % b = k := by
        have hj : (j * b) % b = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_refl b) j)
        rw [Nat.add_mod, hj, 𝓮                hk, 𝓧           , 𝓮                hk]
      have hsplit :
          (∑ x ∈ U, u x ^ 2) =
            ∑ k ∈ T, ∑ j ∈ 𝒪            5, u (k + j * b) ^ 2 := by
        symm
        calc
          (∑ k ∈ T, ∑ j ∈ 𝒪            5, u (k + j * b) ^ 2) =
              ∑ x ∈ T.product (𝒪            5), u (x.1 + x.2 * b) ^ 2 :=
            (L5_aux3 T (𝒪            5) (fun k j => u (k + j * b) ^ 2)).symm
          _ = ∑ x ∈ U, u x ^ 2 := by
            refine 𝒾              (fun x _ => x.1 + x.2 * b) ?_ ?_ ?_ ?_
            · intro x hx
              obtain ⟨hk, hj⟩ := 𝒥.mp                  hx
              obtain ⟨hk1, hkb, hk5⟩ := ht x.1 hk
              have hj5 := 𝒷.mp                hj
              have hle : (x.2 + 1) * b ≤ 5 * b :=
                𝒴                    b (by omega)
              rw [𝓇          , one_mul, 𝒻            5 b] at hle
              refine 𝒜.mpr                 ⟨𝒩.mpr              ⟨by omega, ?_⟩,
                (hshift x.1 x.2).mpr hk5⟩
              rw [hbnext]
              omega
            · intro x hx y hy he
              have hx' := (ht x.1 (𝒥.mp                  hx).1).2.1
              have hy' := (ht y.1 (𝒥.mp                  hy).1).2.1
              have hk : x.1 = y.1 := by
                have hh := congrArg (fun n : ℕ => n % b) he
                simpa only [hmod x.1 x.2 hx', hmod y.1 y.2 hy'] using hh
              have hj : x.2 * b = y.2 * b := by omega
              exact Prod.ext hk (mul_right_cancel₀ (ne_of_gt hb) hj)
            · intro x hx
              obtain ⟨hxI, hx5⟩ := 𝒜.mp                 hx
              have hxb := (𝒩.mp              hxI).2
              rw [hbnext] at hxb
              have hxlt : x < b * 5 := by
                refine lt_of_le_of_ne hxb ?_
                intro he
                exact hx5 (he.symm ▸ dvd_mul_of_dvd_left hb5 5)
              have he : x % b + (x / b) * b = x := by
                simpa only [𝒻            (x / b) b] using 𝓆               x b
              have hr5 : ¬ 5 ∣ x % b := (hshift (x % b) (x / b)).mp (by rwa [he])
              have hr0 : 1 ≤ x % b := by
                by_contra h
                have hz : x % b = 0 := by omega
                exact hr5 (by rw [hz]; exact dvd_zero _)
              have hrb := 𝓊          x hb
              have hq : x / b < 5 :=
                (𝓨                     hb).mpr (by simpa only [𝒻            5 b] using hxlt)
              exact ⟨(x % b, x / b), 𝒥.mpr                 
                ⟨𝒜.mpr                 ⟨𝒩.mpr              ⟨hr0, hrb.le⟩, hr5⟩,
                  𝒷.mpr                hq⟩, he⟩
            · intro x hx
              rfl
      have hu5 (k : ℕ) (hk : ¬ 5 ∣ k) : Int.ModEq 5 ((k : ℤ) * u k) 1 := by
        have hd : (5 : ℤ) ∣ N := by
          rw [hN']
          exact ⟨(5 : ℤ) ^ (a + 1), rfl⟩
        exact hweak hd (hu k hk)
      have href (k : ℕ) (hk : k ∈ T) : b - k ∈ T := by
        obtain ⟨hk1, hkb, hk5⟩ := ht k hk
        refine 𝒜.mpr                 ⟨𝒩.mpr              ⟨by omega, by omega⟩, ?_⟩
        intro hd
        have hh := 𝓋           hb5 hd
        rw [show b - (b - k) = k by omega] at hh
        exact hk5 hh
      have hcubic : (5 : ℤ) ∣ ∑ k ∈ T, u k ^ 3 := by
        have hpair (k : ℕ) (hk : k ∈ T) : Int.ModEq 5 (u (b - k)) (-u k) := by
          have hkb := (ht k hk).2.1
          have hk5 := (ht k hk).2.2
          have hr : Int.ModEq 5 ((b - k : ℕ) : ℤ) (-(k : ℤ)) := by
            rw [𝓦            hkb.le]
            simpa only [zero_sub, B] using
              (𝒱.mpr                      hB5).sub (𝒦              (k : ℤ))
          apply L5_aux2 (hu5 (b - k) (ht _ (href k hk)).2.2)
          exact (hr.mul (𝒦              (-u k))).trans
            (by simpa only [neg_mul_neg] using hu5 k hk5)
        have hperm : (∑ k ∈ T, u (b - k) ^ 3) = ∑ k ∈ T, u k ^ 3 := by
          refine 𝒾              (fun k _ => b - k) ?_ ?_ ?_ ?_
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
          rw [← 𝓶                     ]
          exact 𝒿                rfl (fun k _ => by ring)
        have hh := L5_aux1 T (fun k => u (b - k) ^ 3) (fun k => (-u k) ^ 3)
          5 (fun k hk => (hpair k hk).pow 3)
        rw [hperm, hneg, 𝒢                ] at hh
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
          (by simpa only [hcastN, 𝓘           , 𝓃           ] using hinv)
          (by simpa only [hcastN, B] using hcube)
        rw [hcastN] at hh
        apply (hh.pow 2).trans
        rw [𝒢                ]
        apply dvd_trans hcube
        refine ⟨2 * (j : ℤ) ^ 3 * u k ^ 5 - (j : ℤ) ^ 4 * B * u k ^ 6, ?_⟩
        dsimp only [F, B]
        ring
      have hlift := L5_aux1 T
        (fun k => ∑ j ∈ 𝒪            5, u (k + j * b) ^ 2)
        (fun k => ∑ j ∈ 𝒪            5, F k j) N
        (fun k hk => L5_aux1 (𝒪            5) _ _ N (fun j _ => hpoint k j hk))
      have hj1 : (∑ j ∈ 𝒪            5, (j : ℤ)) = 10 := by decide
      have hj2 : (∑ j ∈ 𝒪            5, (j : ℤ) ^ 2) = 30 := by decide
      have hF (k : ℕ) : (∑ j ∈ 𝒪            5, F k j) =
          5 * u k ^ 2 - 20 * B * u k ^ 3 + 90 * B ^ 2 * u k ^ 4 := by
        have he (j : ℕ) : F k j =
            u k ^ 2 - (j : ℤ) * (2 * B * u k ^ 3) +
              (j : ℤ) ^ 2 * (3 * B ^ 2 * u k ^ 4) := by
          dsimp only [F]
          ring
        simp only [he, 𝒹                     , 𝓀                     ,
          ← 𝓭             , hj1, hj2, 𝓪               , 𝓽                ,
          nsmul_eq_mul, 𝓜             ] <;> ring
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
      have hdrop : Int.ModEq N (∑ k ∈ T, ∑ j ∈ 𝒪            5, F k j)
          (5 * ∑ k ∈ T, u k ^ 2) := by
        have hsum : (∑ k ∈ T, ∑ j ∈ 𝒪            5, F k j) =
            5 * (∑ k ∈ T, u k ^ 2) -
              20 * B * (∑ k ∈ T, u k ^ 3) +
              90 * B ^ 2 * (∑ k ∈ T, u k ^ 4) := by
          simp only [hF, 𝒹                     , 𝓀                     , 𝒸             ]
        rw [𝒢                , hsum]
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
        rw [𝒢                ] at hi ⊢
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
    simpa using 𝓋           h hj
  · intro h
    exact dvd_add h hj

theorem L6_aux2 {G : Type*} [AddCommMonoid G] (b d : ℕ)
    (hbpos : 0 < b) (hb5 : 5 ∣ b) (f : ℕ → G) :
    (∑ k ∈ (𝒬          1 (b * d)).filter (fun k => ¬ 5 ∣ k), f k) =
      ∑ j ∈ 𝒪            d,
        ∑ k ∈ (𝒬          1 b).filter (fun k => ¬ 5 ∣ k), f (k + j * b) := by
  let T := (𝒬          1 b).filter (fun k => ¬ 5 ∣ k)
  let U := (𝒬          1 (b * d)).filter (fun k => ¬ 5 ∣ k)
  have hmem (k : ℕ) (hk : k ∈ T) : 1 ≤ k ∧ k ≤ b ∧ ¬ 5 ∣ k := by
    obtain ⟨hi, h5⟩ := 𝒜.mp                 hk
    exact ⟨(𝒩.mp              hi).1, (𝒩.mp              hi).2, h5⟩
  have hbij :
      (∑ x ∈ (𝒪            d).product T, f (x.2 + x.1 * b)) =
        ∑ k ∈ U, f k := by
    refine 𝒾              (fun x _ => x.2 + x.1 * b) ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hx
      obtain ⟨hj, hk⟩ := 𝒥.mp                  hx
      obtain ⟨hk1, hk2, hk5⟩ := hmem k hk
      have hj' := 𝒷.mp                hj
      have hle := 𝒴                    b (show j + 1 ≤ d by omega)
      rw [𝓇          , one_mul, 𝒻            d b] at hle
      exact 𝒜.mpr                
        ⟨𝒩.mpr              ⟨by dsimp; omega, by dsimp; omega⟩,
          fun h => hk5 ((L6_aux1 b j k hb5).mp h)⟩
    · rintro ⟨j, k⟩ hx ⟨l, r⟩ hy heq
      change k + j * b = r + l * b at heq
      obtain ⟨hk1, hk2, _⟩ := hmem k (𝒥.mp                  hx).2
      obtain ⟨hr1, hr2, _⟩ := hmem r (𝒥.mp                  hy).2
      have hstep (x y : ℕ) (h : x < y) : x * b + b ≤ y * b := by
        simpa only [𝓇          , one_mul] using
          𝒴                    b (show x + 1 ≤ y by omega)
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
      obtain ⟨hi, hk5⟩ := 𝒜.mp                 hk
      obtain ⟨hk1, hk2⟩ := 𝒩.mp              hi
      let j := (k - 1) / b
      let r := (k - 1) % b + 1
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      have hr2 : r ≤ b := by
        have hh := 𝓊          (k - 1) hbpos
        dsimp [r]
        omega
      have hkr : r + j * b = k := by
        have hh : (k - 1) % b + j * b = k - 1 := by
          dsimp [j]
          rw [𝒻            ((k - 1) / b) b]
          exact 𝓆               (k - 1) b
        dsimp [r]
        omega
      have hj : j < d := by
        by_contra! hh
        have hle := 𝒴                    b hh
        rw [𝒻            d b] at hle
        omega
      have hr5 : ¬ 5 ∣ r := by
        intro h
        apply hk5
        rw [← hkr]
        exact (L6_aux1 b j r hb5).mpr h
      exact ⟨(j, r), 𝒥.mpr                 
        ⟨𝒷.mpr                hj,
          𝒜.mpr                 ⟨𝒩.mpr              ⟨hr1, hr2⟩, hr5⟩⟩, hkr⟩
    · intros
      rfl
  change (∑ k ∈ U, f k) = ∑ j ∈ 𝒪            d, ∑ k ∈ T, f (k + j * b)
  refine hbij.symm.trans ?_
  first
  | exact 𝓉                  (𝒪            d) T
      (fun x : ℕ × ℕ => f (x.2 + x.1 * b))
  | exact 𝓉                  ..
  | rw [𝓉                 ]

theorem L6 : ∀ (a d : ℕ) (u : ℕ → ℤ), 1 ≤ a → 0 < d →
    (∀ k : ℕ, ¬ 5 ∣ k → Int.ModEq ((5 : ℤ) ^ (2 * a + 1)) ((k : ℤ) * u k) 1) →
    Int.ModEq ((5 : ℤ) ^ (2 * a + 1))
      (∑ k ∈ (𝒬          1 (5 ^ a * d)).filter (fun k => ¬ 5 ∣ k), u k)
      (-2 * (5 : ℤ) ^ (2 * a) * (d : ℤ) ^ 2) := by
  intro a d u ha _hd hu
  classical
  let b : ℕ := 5 ^ a
  let n : ℕ := 5 ^ (2 * a + 1)
  let R := ZMod n
  let F : ℤ →+* R := 𝓈               R
  let T := (𝒬          1 b).filter (fun k => ¬ 5 ∣ k)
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
    | exact 𝓛                           _ _ _
    | exact 𝓛                          
    | exact?
  have hdvd0 (x : ℤ) (hx : (n : ℤ) ∣ x) : F x = 0 := by
    have hh : Int.ModEq (n : ℤ) x 0 := by
      apply 𝒢.mpr                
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
    obtain ⟨hi, h5⟩ := 𝒜.mp                 hk
    exact ⟨(𝒩.mp              hi).1, (𝒩.mp              hi).2, h5⟩
  have href (k : ℕ) (hk : k ∈ T) : b - k ∈ T := by
    obtain ⟨hk1, hk2, hk5⟩ := hmem k hk
    have hkb : k ≠ b := fun h => hk5 (h.symm ▸ hb5)
    refine 𝒜.mpr                 ⟨𝒩.mpr              ⟨by omega, by omega⟩, ?_⟩
    intro h
    have hh := 𝓋           hb5 h
    rw [show b - (b - k) = k by omega] at hh
    exact hk5 hh
  have hrefsum (g : ℕ → R) :
      (∑ k ∈ T, g (b - k)) = ∑ k ∈ T, g k := by
    refine 𝒾              (fun k _ => b - k) href ?_ ?_ ?_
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
      simpa only [𝓘           , B] using congrArg (fun z : ℕ => (z : R)) hh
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
          ∑ _k ∈ T, (0 : R) := 𝒿                rfl hpair2
    simp only [𝒹                     , ← 𝒸             , hrefsum f,
      hrefsum (fun k => f k ^ 2), 𝓣                    ] at hh
    apply cancelTwo
    dsimp [A]
    simp only [pow_one]
    linear_combination hh
  have hA3 : B ^ 2 * A 3 = 0 := by
    have hh : (∑ k ∈ T, B ^ 2 * (f k ^ 3 + f (b - k) ^ 3)) =
        ∑ _k ∈ T, (0 : R) := 𝒿                rfl hpair3
    simp only [𝒹                     , ← 𝒸             ,
      hrefsum (fun k => f k ^ 3), 𝓣                    ] at hh
    apply cancelTwo
    dsimp [A]
    linear_combination hh
  have h5 : Int.ModEq ((5 : ℤ) ^ (a + 1))
      (∑ k ∈ T, u k ^ 2) (20 * (5 : ℤ) ^ (a - 1)) := by
    apply L5 a u ha
    intro k hk
    apply 𝒢.mpr                
    exact dvd_trans (pow_dvd_pow _ (show a + 1 ≤ 2 * a + 1 by omega))
      (𝒢.mp                 (hu k hk))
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
    apply 𝒢.mpr                
    obtain ⟨z, hz⟩ := 𝒢.mp                 h5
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
          𝒿                rfl (hshift j)
        simp only [𝒹                     , 𝓀                     , ← 𝒸             ] at hh
        simpa only [A, pow_one] using hh
      _ = _ := by
        linear_combination -(j : R) * hrel + (j : R) ^ 2 * hA3
  have htotal (m : ℕ) :
      (∑ j ∈ 𝒪            m, (A 1 + (j : R) * (2 * A 1))) =
        (m : R) ^ 2 * A 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [𝓢                    , ih, 𝓰            ]
      ring
  rw [← hn]
  apply (hcast _ _).mp
  simp only [map_sum, map_mul, map_neg, map_pow, map_ofNat, map_natCast]
  change (∑ k ∈ (𝒬          1 (b * d)).filter (fun k => ¬ 5 ∣ k), f k) =
    -2 * (5 : R) ^ (2 * a) * (d : R) ^ 2
  rw [L6_aux2 b d hbpos hb5 f]
  change (∑ j ∈ 𝒪            d, ∑ k ∈ T, f (k + j * b)) = _
  simp only [hsingle]
  rw [htotal, hA1]
  ring

theorem L7_aux1 (M : ℤ) (T : Finset ℕ) (f g : ℕ → ℤ)
    (h : ∀ k ∈ T, Int.ModEq M (f k) (g k)) :
    Int.ModEq M (∑ k ∈ T, f k) (∑ k ∈ T, g k) := by
  classical
  induction T using 𝒶                   with
  | empty => simp [Int.ModEq]
  | @insert k T hk ih =>
      rw [𝒳                 hk, 𝒳                 hk]
      exact (h k (by simp)).add (ih fun l hl => h l (𝒲                        hl))

theorem L7_aux2 {q d : ℕ} (hq : 𝒽         q) (hd : 0 < d) (hqd : q ∣ d) :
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
      have hc : 𝒞           (q ^ (e + 1)) b :=
        (hq.coprime_iff_not_dvd.mpr hb).pow_left _
      have ht : (q ^ (e + 1)).totient = q ^ e * (q - 1) := by
        first
        | exact 𝓠                          hq e
        | exact 𝓠                          e hq
        | exact?
      rw [he, Nat.totient_mul hc, ht]
      exact ⟨q ^ e * b.totient, by ac_rfl⟩

theorem L7 : ∀ (a d : ℕ) (u : ℕ → ℤ), 1 ≤ a → 0 < d → ¬ 5 ∣ d →
  (∀ k : ℕ, ¬ 5 ∣ k → Int.ModEq ((5 : ℤ) ^ (2 * a + 1)) ((k : ℤ) * u k) 1) →
  (5 : ℤ) ^ (2 * a + 1) ∣
    (∑ k ∈ (𝒬          1 (5 ^ a * d)).filter (fun k => 𝒞           k (5 ^ a * d)), u k) →
  5 ∣ d.totient := by
  -- Compute the closed ZMod facts before introducing a local field instance.
  have hz5 : (5 : ZMod 5) = 0 := by decide
  have hcast5 : (𝓈               (ZMod 5)) 5 = 0 := by decide
  have hcastNegTwo : (𝓈               (ZMod 5)) (-2) ≠ 0 := by decide
  have hcastFin : ∀ r : Fin 5, (r.val : ZMod 5) = 0 → r.val = 0 := by
    decide
  have hcubeFin : ∀ x : Fin 5, (show ZMod 5 from x) ^ (3 : ℕ) = 1 →
      (show ZMod 5 from x) = 1 := by
    decide
  classical
  intro a d u ha hd hd5 hu hdiv
  have hp5 : 𝒽         5 := by decide
  let M : ℤ := 5 ^ (2 * a + 1)
  let C : ℤ := -2 * (5 : ℤ) ^ (2 * a)
  let F (T : Finset ℕ) (e : ℕ) : Finset ℕ :=
    (𝒬          1 (5 ^ a * e)).filter (fun k => ¬ 5 ∣ k ∧ ∀ p ∈ T, ¬ p ∣ k)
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
        (𝒦              _).mul hprod.symm
      _ = (u q * u l) * (((q * l : ℕ) : ℤ) * u (q * l)) := by ring
      _ ≡ (u q * u l) * 1 [ZMOD M] := (𝒦              _).mul (hu _ hql)
      _ = u q * u l := by ring
  have sieve (T : Finset ℕ) : ∀ e : ℕ, 0 < e → (¬ 5 ∣ e) →
      (∀ p ∈ T, 𝒽         p ∧ p ∣ e) →
      Int.ModEq M (∑ k ∈ F T e, u k)
        (C * (e : ℤ) ^ 2 * ∏ p ∈ T, (1 - u p ^ 3)) := by
    induction T using 𝒶                   with
    | empty =>
        intro e he _ _
        have hF : F ∅ e = (𝒬          1 (5 ^ a * e)).filter (fun k => ¬ 5 ∣ k) := by
          ext k
          simp [F]
        rw [hF]
        simpa only [𝓸                , mul_one, M, C] using L6 a e u ha he hu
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
        have hpt (p : ℕ) (hp : p ∈ T) : 𝒽         p ∧ p ∣ q * b :=
          hT p (𝒲                        hp)
        have hpq (p : ℕ) (hp : p ∈ T) : ¬ p ∣ q := by
          intro h
          rcases (𝓒             hq).mp h with h1 | h2
          · exact (hpt p hp).1.ne_one h1
          · exact hqT (h2 ▸ hp)
        have hpb (p : ℕ) (hp : p ∈ T) : 𝒽         p ∧ p ∣ b :=
          ⟨(hpt p hp).1, ((hpt p hp).1.dvd_mul.mp (hpt p hp).2).resolve_left (hpq p hp)⟩
        let A := F T (q * b)
        let B := A.filter (fun k => q ∣ k)
        let D := A.filter (fun k => ¬ q ∣ k)
        let P : ℤ := ∏ p ∈ T, (1 - u p ^ 3)
        have hD : F (insert q T) (q * b) = D := by
          ext k
          simp only [F, D, A, 𝒜                , 𝓗                ]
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
              have := 𝓲           hq.pos (show 0 < l by omega)
              omega
          have hnd (p : ℕ) (hp : 𝒽         p) (hn : ¬ p ∣ q) :
              (¬ p ∣ q * l) ↔ (¬ p ∣ l) :=
            ⟨fun h hl => h (dvd_mul_of_dvd_right hl q),
              fun h hl => (hp.dvd_mul.mp hl).elim hn h⟩
          simp only [B, A, F, 𝒜                , 𝒩             , hle, hlo, hnd 5 hp5 hq5]
          constructor
          · rintro ⟨⟨hl, hl5, hlT⟩, _⟩
            exact ⟨hl, hl5, fun p hp => (hnd p (hpt p hp).1 (hpq p hp)).mp (hlT p hp)⟩
          · rintro ⟨hl, hl5, hlT⟩
            exact ⟨⟨hl, hl5, fun p hp => (hnd p (hpt p hp).1 (hpq p hp)).mpr (hlT p hp)⟩,
              ⟨l, rfl⟩⟩
        have hreindex : (∑ l ∈ F T b, u (q * l)) = ∑ k ∈ B, u k := by
          refine 𝒾              (fun l _ => q * l) ?_ ?_ ?_ ?_
          · intro l hl
            exact (hmem l).mpr hl
          · intro l _ r _ h
            exact mul_left_cancel₀ hq.ne_zero h
          · intro k hk
            obtain ⟨l, hl⟩ := (𝒜.mp                 hk).2
            have hk' : q * l ∈ B := by rwa [← hl]
            exact ⟨l, (hmem l).mp hk', hl.symm⟩
          · intros
            rfl
        have hsplit : (∑ k ∈ A, u k) = (∑ k ∈ D, u k) + ∑ k ∈ B, u k := by
          simp only [D, B, 𝓷                , ← 𝒹                     ]
          apply 𝒿                rfl
          intro k hk
          by_cases h : q ∣ k <;> simp [h]
        have hB : Int.ModEq M (∑ k ∈ B, u k) (u q * (C * (b : ℤ) ^ 2 * P)) := by
          have hs : Int.ModEq M (∑ k ∈ B, u k) (u q * ∑ l ∈ F T b, u l) := by
            rw [← hreindex, 𝒸             ]
            apply L7_aux1
            intro l hl
            exact huMul q l hq5 (𝒜.mp                 hl).2.1
          exact hs.trans ((𝒦              (u q)).mul (ih b hb hb5 hpb))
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
              (𝒦              _).mul hinv
            _ = _ := by ring
        rw [hD, 𝓖                  hqT]
        change Int.ModEq M (∑ k ∈ D, u k)
          (C * ((q * b : ℕ) : ℤ) ^ 2 * ((1 - u q ^ 3) * P))
        calc
          (∑ k ∈ D, u k) = (∑ k ∈ A, u k) - ∑ k ∈ B, u k := by
            linarith only [hsplit]
          _ ≡ C * ((q * b : ℕ) : ℤ) ^ 2 * P - u q * (C * (b : ℤ) ^ 2 * P) [ZMOD M] :=
            (ih (q * b) he he5 hpt).sub hB
          _ ≡ C * ((q * b : ℕ) : ℤ) ^ 2 * P -
                C * ((q * b : ℕ) : ℤ) ^ 2 * P * u q ^ 3 [ZMOD M] :=
            (𝒦              _).sub hscale.symm
          _ = _ := by ring
  have hpf (p : ℕ) : p ∈ d.primeFactors ↔ 𝒽         p ∧ p ∣ d := by
    simp [Nat.mem_primeFactors, ne_of_gt hd, and_comm, and_left_comm, and_assoc]
  have hcop (k : ℕ) : 𝒞           k (5 ^ a * d) ↔
      (¬ 5 ∣ k ∧ ∀ p ∈ d.primeFactors, ¬ p ∣ k) := by
    constructor
    · intro h
      have hn (p : ℕ) (hp : 𝒽         p) (hp' : p ∣ 5 ^ a * d) : ¬ p ∣ k := by
        intro hpk
        have hh := 𝓌           hpk hp'
        rw [show Nat.gcd k (5 ^ a * d) = 1 from h] at hh
        exact hp.ne_one (𝓙.mp           hh)
      exact ⟨hn 5 hp5 (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) d),
        fun p hp => hn p ((hpf p).mp hp).1
          (dvd_mul_of_dvd_right ((hpf p).mp hp).2 _)⟩
    · rintro ⟨hk5, hkT⟩
      have hkd : 𝒞           k d := by
        change Nat.gcd k d = 1
        by_contra hg
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
        exact hkT p ((hpf p).mpr ⟨hp, dvd_trans hpg (𝓫                 k d)⟩)
          (dvd_trans hpg (𝓯                k d))
      exact (((hp5.coprime_iff_not_dvd.mpr hk5).symm).pow_right a).mul_right hkd
  have hF : (𝒬          1 (5 ^ a * d)).filter (fun k => 𝒞           k (5 ^ a * d)) =
      F d.primeFactors d := by
    ext k
    simp only [F, 𝒜                , hcop]
  rw [hF] at hdiv
  let P : ℤ := ∏ p ∈ d.primeFactors, (1 - u p ^ 3)
  have hs := sieve d.primeFactors d hd hd5 (fun p hp => (hpf p).mp hp)
  have hzdiv : M ∣ C * (d : ℤ) ^ 2 * P :=
    𝒱.mp                      (hs.symm.trans (𝒱.mpr                      hdiv))
  obtain ⟨z, hz⟩ := hzdiv
  have hcancel : (-2 : ℤ) * (d : ℤ) ^ 2 * P = 5 * z := by
    apply mul_left_cancel₀ (show (5 : ℤ) ^ (2 * a) ≠ 0 by positivity)
    dsimp only [M, C] at hz
    rw [pow_succ (5 : ℤ) (2 * a)] at hz
    linear_combination hz
  let f : ℤ →+* ZMod 5 := 𝓈               _
  have hf5 : f 5 = 0 := hcast5
  have hfm2 : f (-2) ≠ 0 := hcastNegTwo
  have hzero (n : ℕ) (hn : (n : ZMod 5) = 0) : 5 ∣ n := by
    have hr := congrArg (fun x : ℕ => (x : ZMod 5)) (𝓆               n 5)
    push_cast at hr
    have hrem : ((n % 5 : ℕ) : ZMod 5) = 0 := by
      simpa [hz5, hn] using hr
    have hlt : n % 5 < 5 := 𝓊          n (by decide)
    have h0 : n % 5 = 0 := hcastFin ⟨n % 5, hlt⟩ hrem
    omega
  have hfd : f (d : ℤ) ≠ 0 := by
    intro h
    exact hd5 (hzero d (by simpa [f] using h))
  have hcast := congrArg f hcancel
  simp only [P, map_mul, map_pow, map_prod, hf5, zero_mul] at hcast
  letI : Fact (𝒽         5) := ⟨hp5⟩
  have hprod : ∏ p ∈ d.primeFactors, f (1 - u p ^ 3) = 0 :=
    (mul_eq_zero.mp hcast).resolve_left (mul_ne_zero hfm2 (pow_ne_zero _ hfd))
  have hpick (T : Finset ℕ) :
      (∏ p ∈ T, f (1 - u p ^ 3)) = 0 → ∃ q ∈ T, f (1 - u q ^ 3) = 0 := by
    induction T using 𝒶                   with
    | empty => simp
    | @insert p T hp ih =>
        rw [𝓖                  hp]
        intro h
        rcases mul_eq_zero.mp h with h | h
        · exact ⟨p, by simp, h⟩
        · obtain ⟨q, hq, hq0⟩ := ih h
          exact ⟨q, 𝒲                        hq, hq0⟩
  obtain ⟨q, hqT, hq0⟩ := hpick _ hprod
  obtain ⟨hq, hqd⟩ := (hpf q).mp hqT
  have huq3 : f (u q) ^ 3 = 1 := by
    rw [map_sub, map_one, map_pow] at hq0
    exact (sub_eq_zero.mp hq0).symm
  have hq5 : ¬ 5 ∣ q := fun h => hd5 (dvd_trans h hqd)
  have h5M : (5 : ℤ) ∣ M := dvd_pow_self 5 (by omega)
  have hh : M ∣ 1 - (q : ℤ) * u q := by
    first
    | exact 𝒢.mp                 (hu q hq5)
    | simpa only [neg_sub] using dvd_neg.mpr (𝒢.mp                 (hu q hq5))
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
    rw [𝓦            (show 1 ≤ q from hq.pos), Nat.cast_one, hq1, sub_self]
  exact dvd_trans hqsub (L7_aux2 hq hd hqd)

theorem L8 : ∀ (m p a d : ℕ) (u : ℕ → ℤ), 3 ≤ m → 𝒽         p → 1 ≤ a → 0 < d → ¬ p ∣ d → m = p ^ a * d →
  (∀ k : ℕ, ¬ p ∣ k → Int.ModEq ((p : ℤ) ^ (4 * a)) ((k : ℤ) * u k) 1) →
  (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num →
  (p : ℤ) ^ (a + if p = 2 then 1 else 0) ∣
    (∑ k ∈ (𝒬          1 m).filter (fun k => 𝒞           k m), u k ^ 4) := by
  intro m p a d u hm hp ha hd hpd hmd hu hnum
  let t : ℕ := if p = 2 then 1 else 0
  let T : Finset ℕ := (𝒬          1 m).filter (fun k => 𝒞           k m)
  let S (s : ℕ) : ℤ := ∑ k ∈ T, u k ^ s
  let B (s : ℕ) : ℤ :=
    ∑ k ∈ (𝒬          1 (p ^ a)).filter (fun k => ¬ p ∣ k), u k ^ s
  change (p : ℤ) ^ (a + t) ∣ S 4
  have hp₂ : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := by omega
  have hpz : (p : ℤ) ≠ 0 := 𝓅.mpr                (ne_of_gt hp_pos)
  have ht : t = 0 ∨ (t = 1 ∧ p = 2) := by
    by_cases he : p = 2 <;> simp [t, he]
  have hta : t ≤ a := by
    rcases ht with h | ⟨h, _⟩ <;> omega
  have hpm : p ∣ m := by
    rw [hmd]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d
  have hkpos (k : ℕ) (hk : k ∈ T) : 0 < k := by
    have hk' : k ∈ 𝒬          1 m := (𝒜.mp                 hk).1
    exact (𝒩.mp              hk').1
  have hkp (k : ℕ) (hk : k ∈ T) : ¬ p ∣ k := by
    intro hpk
    have hc : 𝒞           k m := (𝒜.mp                 hk).2
    change Nat.gcd k m = 1 at hc
    have hg := 𝓌           hpk hpm
    rw [hc] at hg
    have hh := 𝓑             (by decide : 0 < (1 : ℕ)) hg
    omega
  have hinv (r : ℕ) (hr : r ≤ 4 * a) (k : ℕ) (hk : ¬ p ∣ k) :
      Int.ModEq ((p : ℤ) ^ r) ((k : ℤ) * u k) 1 :=
    𝒢.mpr                
      (dvd_trans (pow_dvd_pow (p : ℤ) hr) (𝒢.mp                 (hu k hk)))
  have hpowm {r e : ℕ} (hr : r ≤ a * e) : (p : ℤ) ^ r ∣ (m : ℤ) ^ e := by
    rw [hmd, 𝓃           , 𝒵           , mul_pow, ← pow_mul]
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
      simpa only [𝒵           , ← mul_pow] using hpow s
    have hL := (L1 T (fun k => k ^ s) (fun k => u k ^ s) (p ^ r)
      (pow_pos hp_pos r) (fun k hk => pow_pos (hkpos k hk) s) hi).2
    simp only [𝒵           ] at hL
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
      exact 𝒱.mp                     
        (hc.symm.trans (𝒱.mpr                      h))
    · intro h
      exact 𝒱.mp                     
        (hc.trans (𝒱.mpr                      h))
  have hfactor (s : ℕ) (hs : s = 2 ∨ s = 4) (hsd : (p - 1) ∣ s) :
      ∃ c : ℤ, B s = (p : ℤ) ^ (a - 1) * ((p : ℤ) - 1 + (p : ℤ) * c) := by
    have hc := hbase s hs
    rw [if_pos hsd] at hc
    obtain ⟨c, hc⟩ := 𝒢.mp                 hc.symm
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
        exact (by decide : ¬ 𝒽         4) hp
      have hpgt : 5 < p := by omega
      have ht0 : t = 0 := if_neg hn2
      have hnd : ¬ (p - 1) ∣ 4 := by
        intro h
        have hh := 𝓑             (by decide : 0 < (4 : ℕ)) h
        omega
      have hzero : (p : ℤ) ^ a ∣ B 4 := by
        apply 𝒱.mp                     
        simpa only [if_neg hnd] using hbase 4 (Or.inr rfl)
      apply (htransfer 4 (Or.inr rfl)).mpr
      rw [ht0, 𝓧           ]
      exact dvd_mul_of_dvd_right hzero _

theorem L9_aux1 (n : ℕ) (f : ℕ → ℕ) :
    ∃ u : ℕ → ℤ, ∀ k, 𝒞           (f k) n →
      Int.ModEq (n : ℤ) ((f k : ℤ) * u k) 1 := by
  classical
  have h (k : ℕ) (hk : 𝒞           (f k) n) :
      ∃ x : ℤ, Int.ModEq (n : ℤ) ((f k : ℤ) * x) 1 := by
    have hc : IsCoprime (f k : ℤ) (n : ℤ) := by
      rw [𝒰                            , 𝒯                 , 𝒯                 ]
      exact hk
    obtain ⟨x, y, hxy⟩ := hc
    refine ⟨x, 𝒢.mpr                 ?_⟩
    first
    | exact ⟨y, by nlinarith only [hxy]⟩
    | exact ⟨-y, by nlinarith only [hxy]⟩
  refine ⟨fun k => if hk : 𝒞           (f k) n then Classical.choose (h k hk) else 0, ?_⟩
  intro k hk
  simpa only [dif_pos hk] using Classical.choose_spec (h k hk)

theorem L9_aux2 (m : ℕ) (hm : 3 ≤ m) :
    let T := (𝒬          1 m).filter (fun k => 𝒞           k m)
    let U := T.filter (fun k => 2 * k < m)
    (∀ k ∈ T, 1 ≤ k ∧ k < m ∧ 𝒞           k m ∧ 𝒞           (m - k) m) ∧
      (∀ f : ℕ → ℤ, (∑ k ∈ T, f k) = ∑ k ∈ U, (f k + f (m - k))) := by
  let T := (𝒬          1 m).filter (fun k => 𝒞           k m)
  let U := T.filter (fun k => 2 * k < m)
  let V := T.filter (fun k => m < 2 * k)
  change
    (∀ k ∈ T, 1 ≤ k ∧ k < m ∧ 𝒞           k m ∧ 𝒞           (m - k) m) ∧
      (∀ f : ℕ → ℤ, (∑ k ∈ T, f k) = ∑ k ∈ U, (f k + f (m - k)))
  have hg (k : ℕ) (hk : k ∈ T) :
      1 ≤ k ∧ k < m ∧ 𝒞           k m ∧ 𝒞           (m - k) m := by
    have ⟨hi, hc⟩ := 𝒜.mp                 hk
    have ⟨hk1, hkm⟩ := 𝒩.mp              hi
    have hlt : k < m := by
      by_contra! hn
      have he : k = m := le_antisymm hkm hn
      have h1 : m = 1 := by simpa [he, 𝒞          ] using hc
      omega
    refine ⟨hk1, hlt, hc, ?_⟩
    first
    | exact OMA.R_oeis_a290815_R1.coprime_sub_of_coprime hkm hc
    | exact?
  refine ⟨hg, ?_⟩
  intro f
  have hr (k : ℕ) (hk : k ∈ T) : m - k ∈ T := by
    obtain ⟨hk1, hkm, _, hc⟩ := hg k hk
    exact 𝒜.mpr                 ⟨𝒩.mpr              ⟨by omega, by omega⟩, hc⟩
  have hne (k : ℕ) (hk : k ∈ T) : 2 * k ≠ m := by
    intro he
    have hc := (hg k hk).2.2.1
    have hd : k ∣ m := ⟨2, by omega⟩
    have hdg : k ∣ k.gcd m := 𝓌           (dvd_refl k) hd
    change k.gcd m = 1 at hc
    rw [hc] at hdg
    have h1 := 𝓙.mp           hdg
    omega
  have huv : U ∪ V = T := by
    ext k
    simp only [U, V, 𝓎               , 𝒜                ]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      have hn := hne k hk
      by_cases hl : 2 * k < m
      · exact Or.inl ⟨hk, hl⟩
      · exact Or.inr ⟨hk, by omega⟩
  have hdj : Disjoint U V := by
    refine 𝓥.mpr                    ?_
    intro k hk hl
    have h₁ : 2 * k < m := (𝒜.mp                 hk).2
    have h₂ : m < 2 * k := (𝒜.mp                 hl).2
    omega
  have hv : (∑ k ∈ U, f (m - k)) = ∑ k ∈ V, f k := by
    refine 𝒾              (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hkT : k ∈ T := (𝒜.mp                 hk).1
      have hkl : 2 * k < m := (𝒜.mp                 hk).2
      exact 𝒜.mpr                 ⟨hr k hkT, by omega⟩
    · intro k hk l hl he
      have hk' := (hg k (𝒜.mp                 hk).1).2.1
      have hl' := (hg l (𝒜.mp                 hl).1).2.1
      change m - k = m - l at he
      omega
    · intro k hk
      have hkT : k ∈ T := (𝒜.mp                 hk).1
      have hkl : m < 2 * k := (𝒜.mp                 hk).2
      have hkm := (hg k hkT).2.1
      refine ⟨m - k, 𝒜.mpr                 ⟨hr k hkT, by omega⟩, ?_⟩
      change m - (m - k) = k
      omega
    · intro k hk
      rfl
  rw [← huv, 𝓩                hdj, 𝒹                     , hv]

theorem L9 : ∀ (m : ℕ), 3 ≤ m → (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num →
  let q : ℚ := ∑ k ∈ ((𝒬          1 m).filter (fun k => 𝒞           k m)).filter (fun k => 2 * k < m),
    1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  𝒞           q.den m ∧ (m : ℤ) ∣ q.num := by
  classical
  intro m hm hdvd
  let T := (𝒬          1 m).filter (fun k => 𝒞           k m)
  let U := T.filter (fun k => 2 * k < m)
  let D (k : ℕ) : ℕ := k ^ 2 * (m - k) ^ 2
  let q : ℚ := ∑ k ∈ U, 1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  change 𝒞           q.den m ∧ (m : ℤ) ∣ q.num
  have hq : (∑ k ∈ U, (1 : ℚ) / (D k : ℚ)) = q := by
    simp only [D, q, 𝓃           , 𝒵           ]
  obtain ⟨hg, hsplit⟩ := L9_aux2 m hm
  have hpos (k : ℕ) (hk : k ∈ U) : 0 < D k := by
    obtain ⟨hk1, hkm, _, _⟩ := hg k (𝒜.mp                 hk).1
    exact 𝓲           (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hcop (k : ℕ) (hk : k ∈ U) : 𝒞           (D k) m := by
    obtain ⟨_, _, h₁, h₂⟩ := hg k (𝒜.mp                 hk).1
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
    have hp : 𝒽         p := by
      by_contra hn
      apply ha0
      change m.factorization p = 0
      first
      | exact 𝓔                                      m hn
      | exact 𝓔                                      hn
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
      have hc : 𝒞           k (p ^ (4 * a)) :=
        (hp.coprime_iff_not_dvd.mpr hk).symm.pow_right _
      simpa only [𝒵           ] using hu₀ k hc
    have hunit (k : ℕ) (hk : 𝒞           k m) : ¬ p ∣ k := by
      intro hpk
      have h := 𝓌           hpk hpm
      change k.gcd m = 1 at hk
      rw [hk] at h
      exact hp.ne_one (𝓙.mp           h)
    let P : ℤ := (p : ℤ) ^ a
    let R : ℤ := (p : ℤ) ^ (a + if p = 2 then 1 else 0)
    let w (k : ℕ) : ℤ := u k ^ 2 * u (m - k) ^ 2
    have hPm : P ∣ (m : ℤ) := by
      refine ⟨(d : ℤ), ?_⟩
      change (m : ℤ) = (p : ℤ) ^ a * (d : ℤ)
      exact_mod_cast hmd
    have hsmall (k : ℕ) (hk : 𝒞           k m) :
        Int.ModEq P ((k : ℤ) * u k) 1 := by
      exact 𝒢.mpr                
        (dvd_trans (pow_dvd_pow (p : ℤ) (by omega : a ≤ 4 * a))
          (𝒢.mp                 (hu k (hunit k hk))))
    have hinv (k : ℕ) (hk : k ∈ U) :
        Int.ModEq ((p ^ a : ℕ) : ℤ) ((D k : ℤ) * w k) 1 := by
      obtain ⟨_, _, h₁, h₂⟩ := hg k (𝒜.mp                 hk).1
      have hx := hsmall k h₁
      have hy := hsmall (m - k) h₂
      have he : (D k : ℤ) * w k =
          (((k : ℤ) * u k) * ((k : ℤ) * u k)) *
          ((((m - k : ℕ) : ℤ) * u (m - k)) * (((m - k : ℕ) : ℤ) * u (m - k))) := by
        simp only [D, w, 𝓃           , 𝒵           ]
        ring
      rw [𝒵           , he]
      simpa only [mul_one] using (hx.mul hx).mul (hy.mul hy)
    have hplus (k : ℕ) (hk : k ∈ U) : P ∣ u k + u (m - k) := by
      obtain ⟨_, hkm, h₁, h₂⟩ := hg k (𝒜.mp                 hk).1
      have hx := (𝒦              (u (m - k))).mul (hsmall k h₁)
      have hy := (𝒦              (u k)).mul (hsmall (m - k) h₂)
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
        𝒱.mpr                      (dvd_mul_of_dvd_left hPm _)
      exact 𝒱.mp                      (hs.symm.trans hzero)
    have hprec : R ∣ (p : ℤ) ^ (a * 2) := by
      change (p : ℤ) ^ (a + if p = 2 then 1 else 0) ∣ _
      apply pow_dvd_pow
      split <;> omega
    have hdiff : R ∣
        (∑ k ∈ U, (u k ^ 4 + u (m - k) ^ 4)) - 2 * (∑ k ∈ U, w k) := by
      rw [𝒸             , ← 𝓀                     ]
      refine 𝓻              ?_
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
          have hh : (2 : ℕ) = 1 ∨ 2 = p := (𝓒             hp).mp h
          omega
        have hc : 𝒞           (p ^ a) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hpodd).symm.pow_left a
        have hcZ : IsCoprime ((p ^ a : ℕ) : ℤ) ((2 : ℕ) : ℤ) := by
          rw [𝒰                            , 𝒯                 , 𝒯                 ]
          exact hc
        have htwo : ((2 : ℕ) : ℤ) = (2 : ℤ) := by decide
        have hcP : IsCoprime P (2 : ℤ) := by
          simpa only [P, 𝒵           , htwo] using hcZ
        apply hcP.dvd_of_dvd_mul_right
        simpa only [R, P, hp2, if_false, 𝓧           , mul_comm (2 : ℤ) S] using htwice
    have hnum : ((p ^ a : ℕ) : ℤ) ∣ q.num := by
      rw [← hq]
      apply (L1 U D w (p ^ a) (pow_pos hp.pos _) hpos hinv).2.mpr
      simpa only [𝒵           ] using hhalf
    apply (hfac q.num.natAbs a hz').1
    obtain ⟨c, hc⟩ := hnum
    exact ⟨c.natAbs, by
      simpa only [Int.natAbs_mul, 𝒯                 ] using congrArg Int.natAbs hc⟩
  have hcrit : m.factorization ≤ q.num.natAbs.factorization ↔ m ∣ q.num.natAbs := by
    first
    | exact Nat.factorization_le_iff_dvd hm0 hz'
    | exact (Nat.dvd_iff_factorization_le hm0 hz').symm
    | exact?
  have hnat : (m : ℤ).natAbs ∣ q.num.natAbs := by
    simpa only [𝒯                 ] using hcrit.mp hle
  first
  | exact Int.natAbs_dvd_natAbs.mp hnat
  | exact?

theorem L10 : ∀ (m : ℕ), 3 ≤ m → (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num → (m : ℤ) ^ 3 ∣ (OMA.S_oeis_a290815.H 2 m).num := by
  intro m hm hdvd
  let H := OMA.S_oeis_a290815.H
  let q : ℚ :=
    ∑ k ∈ ((𝒬          1 m).filter (fun k => 𝒞           k m)).filter
      (fun k => 2 * k < m),
      1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  let d1 : ℕ := (H 1 m).den
  let d2 : ℕ := (H 2 m).den
  let dq : ℕ := q.den
  have h9 : 𝒞           dq m ∧ (m : ℤ) ∣ q.num := L9 m hm hdvd
  have hd10 : (d1 : ℚ) ≠ 0 := 𝓅.mpr                (H 1 m).den_nz
  have hd20 : (d2 : ℚ) ≠ 0 := 𝓅.mpr                (H 2 m).den_nz
  have hdq0 : (dq : ℚ) ≠ 0 := 𝓅.mpr                q.den_nz
  have hH1 : H 1 m = ((H 1 m).num : ℚ) / (d1 : ℚ) :=
    (𝓓               (H 1 m)).symm
  have hH2 : H 2 m = ((H 2 m).num : ℚ) / (d2 : ℚ) :=
    (𝓓               (H 2 m)).symm
  have hq : q = (q.num : ℚ) / (dq : ℚ) := (𝓓               q).symm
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
  have h1 : 𝒞           d1 m := by
    first
    | exact OMA.R_oeis_a290815_R1.den_H1_coprime m
    | exact den_H1_coprime m
  have hcop_nat : 𝒞           (m ^ 3) (d1 * dq) :=
    (h1.symm.mul_right h9.1.symm).pow_left 3
  have hcop_int : IsCoprime ((m : ℤ) ^ 3) ((d1 * dq : ℕ) : ℤ) := by
    rw [𝒰                            , ← Int.natCast_pow,
      𝒯                 , 𝒯                 ]
    exact hcop_nat
  exact hcop_int.dvd_of_dvd_mul_right hcancel

theorem OMA.solution : OMA.R_oeis_a290815_R1.H1 := by
  change ∀ m : ℕ, 3 ≤ m → (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num → (m : ℤ) ^ 3 ∣ (OMA.S_oeis_a290815.H 2 m).num
  exact L10

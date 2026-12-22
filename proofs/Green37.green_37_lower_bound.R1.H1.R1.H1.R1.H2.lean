import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

-- Step H2 of reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1
-- Credit: @estebanlearns
-- Proves Section 3 (eqs. 3.1-3.3) of Green & Ruzsa (2019), arXiv:1712.02108:
-- Cut-and-move compression modulo 2KN + base-M digit folding from ℕ into ZMod q × ZMod q.

/-!
# Step H2 of Reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1
-/

lemma q1 {q : ℕ} {a b : ℕ}
    (ha : a < q) (hb : b < q) (h : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have z9 : ∀ u v : ℕ, v ≤ u → u < q → (u : ZMod q) = (v : ZMod q) → u = v := by
    intro u v z36 z35 z27
    have z14 : v + (u - v) = u := by omega
    have z6 : ((v + (u - v) : ℕ) : ZMod q) = (u : ZMod q) := congr_arg Nat.cast z14
    rw [Nat.cast_add, z27] at z6
    have z21 : ((u - v : ℕ) : ZMod q) = 0 :=
      add_left_cancel (z6.trans (add_zero (v : ZMod q)).symm)
    obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod q) q (u - v)).mp z21
    by_cases hk0 : k = 0
    · subst hk0
      omega
    · have z34 : q * 1 ≤ q * k := Nat.mul_le_mul_left q (by omega)
      omega
  rcases le_total b a with z20 | z19
  · exact z9 a b z20 ha h
  · exact (z9 b a z19 hb h.symm).symm

lemma q2 {M : ℕ} {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.1 < M) (hp₂ : p₂.1 < M)
    (heq : p₁.1 + M * p₁.2 = p₂.1 + M * p₂.2) : p₁ = p₂ := by
  have z8 : 0 < M := by omega
  have z22 : (p₁.1 + M * p₁.2) % M = p₁.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₁]
  have z23 : (p₂.1 + M * p₂.2) % M = p₂.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₂]
  have z15 : p₁.1 = p₂.1 := by rw [← z22, ← z23, heq]
  have z16 : M * p₁.2 = M * p₂.2 := by omega
  have z17 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left z8 z16
  exact Prod.ext z15 z17

lemma q3 {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) (B : ℕ) (hsum : B ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, B ≤ s.card * f x := by
  by_contra hno
  have z0 : ∀ x ∈ s, s.card * f x + 1 ≤ B := by
    intro x hx
    by_contra z12
    exact hno ⟨x, hx, by omega⟩
  have h1 : ∑ x ∈ s, (s.card * f x + 1) ≤ ∑ _x ∈ s, B := Finset.sum_le_sum z0
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, mul_one] at h1
  have z31 : 0 < s.card := Finset.card_pos.mpr hs
  have h2 : s.card * B ≤ s.card * ∑ x ∈ s, f x := Nat.mul_le_mul_left _ hsum
  omega

lemma q4 (K N M : ℕ) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (A : Finset ℕ) (hcov : Green37.IsAPCover (A : Set ℕ) N (2 * K)) :
    ∃ A₁ : Finset ℕ,
      A₁.card ≤ A.card ∧
      (∀ y ∈ A₁, M * M ≤ y ∧ y < 2 * K * N + M * M) ∧
      ∀ d : ℕ, 1 ≤ d ∧ d ≤ N → ∃ a ∈ A₁, ∀ j : ℕ, j < K → a + j * d ∈ A₁ := by
  classical
  set W : ℕ := 2 * K * N
  have z4 : 0 < W := by
    dsimp [W]
    exact Nat.mul_pos (by omega) hN
  let f : ℕ → ℕ := fun x => x % W + M * M
  let A₁ : Finset ℕ := A.image f
  refine ⟨A₁, Finset.card_image_le, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have z12 : x % W < W := Nat.mod_lt x z4
    dsimp [f]
    omega
  · intro d hd
    obtain ⟨a, s, hsA, _, hs_eq⟩ := hcov d hd
    have z1 : ∀ i : ℕ, i < 2 * K → a + i * d ∈ A := by
      intro i hi
      have z25 : a + i • d ∈ s := by
        rw [hs_eq]
        exact ⟨i, by exact_mod_cast hi, rfl⟩
      have z24 : a + i • d ∈ (A : Set ℕ) := hsA z25
      simpa [nsmul_eq_mul] using z24
    set r₀ : ℕ := a % W
    set q₀ : ℕ := a / W
    have z28 : W * q₀ + r₀ = a := Nat.div_add_mod a W
    have z26 : r₀ < W := Nat.mod_lt a z4
    by_cases z12 : r₀ + (K - 1) * d < W
    · set a' : ℕ := r₀ + M * M
      have z0 : ∀ j : ℕ, j < K → a' + j * d ∈ A₁ := by
        intro j hj
        have z33 : j * d ≤ (K - 1) * d := Nat.mul_le_mul_right d (by omega)
        have z10 : r₀ + j * d < W := by omega
        have z2 : a + j * d = (r₀ + j * d) + W * q₀ := by omega
        have z5 : (a + j * d) % W = r₀ + j * d := by
          rw [z2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z10]
        have z3 : f (a + j * d) = a' + j * d := by
          dsimp [f, a']
          rw [z5]
          omega
        exact Finset.mem_image.mpr ⟨a + j * d, z1 j (by omega), z3⟩
      exact ⟨a', by simpa using z0 0 hK, z0⟩
    · have z18 : W ≤ r₀ + K * d := by
        have hm : (K - 1) * d ≤ K * d := Nat.mul_le_mul_right d (by omega)
        omega
      set r₁ : ℕ := r₀ + K * d - W
      set a' : ℕ := r₁ + M * M
      have z0 : ∀ j : ℕ, j < K → a' + j * d ∈ A₁ := by
        intro j hj
        have z13 : (K + j) * d < W := by
          have h1 : (K + j) * d ≤ (2 * K - 1) * N :=
            Nat.mul_le_mul (by omega) hd.2
          have h2 : (2 * K - 1) * N + N = W := by
            dsimp [W]
            have z11 : 2 * K - 1 + 1 = 2 * K := by omega
            calc
              (2 * K - 1) * N + N = (2 * K - 1 + 1) * N := by ring
              _ = 2 * K * N := by rw [z11]
          omega
        have z7 : r₁ + j * d < W := by
          have z32 : K * d + j * d = (K + j) * d := by ring
          omega
        have z2 : a + (K + j) * d = (r₁ + j * d) + W * (q₀ + 1) := by
          have z29 : (K + j) * d = K * d + j * d := by ring
          have z30 : W * (q₀ + 1) = W * q₀ + W := by ring
          omega
        have z5 : (a + (K + j) * d) % W = r₁ + j * d := by
          rw [z2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z7]
        have z3 : f (a + (K + j) * d) = a' + j * d := by
          dsimp [f, a']
          rw [z5]
          omega
        exact Finset.mem_image.mpr ⟨a + (K + j) * d, z1 (K + j) (by omega), z3⟩
      exact ⟨a', by simpa using z0 0 hK, z0⟩

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1.H2 := by
  classical
  intro K N hK z89 A z90
  have z34 : 1 ≤ K ^ 2 := by
    have hm : 1 * 1 ≤ K * K := Nat.mul_le_mul hK hK
    have z1 : K * K = K ^ 2 := by ring
    rwa [one_mul, z1] at hm
  have z102 : 64 ≤ 64 * K ^ 2 := Nat.le_mul_of_pos_right 64 z34
  have z104 : 1 ≤ N := by omega
  set M : ℕ := Nat.sqrt N
  have z3 : M * M ≤ N := Nat.sqrt_le N
  have z2 : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
  have z88 : 8 * K ≤ M := by
    by_contra hlt
    have z83 : M + 1 ≤ 8 * K := by omega
    have z1 : (M + 1) * (M + 1) ≤ (8 * K) * (8 * K) := Nat.mul_le_mul z83 z83
    have z0 : (8 * K) * (8 * K) = 64 * K ^ 2 := by ring
    rw [z0] at z1
    exact absurd (lt_of_le_of_lt z89 (lt_of_lt_of_le z2 z1)) (lt_irrefl _)
  have z99 : 8 ≤ M := by omega
  obtain ⟨q, hq_prime, hM_lt_q, hq_le_2M⟩ :=
    Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have z24 : N ≤ q ^ 2 := by
    have z80 : M + 1 ≤ q := by omega
    have z1 : (M + 1) * (M + 1) ≤ q * q := Nat.mul_le_mul z80 z80
    have z118 : q * q = q ^ 2 := by ring
    rw [z118] at z1
    exact le_of_lt (lt_of_lt_of_le z2 z1)
  have z22 : q ^ 2 ≤ 4 * N := by
    have z1 : q * q ≤ (2 * M) * (2 * M) := Nat.mul_le_mul hq_le_2M hq_le_2M
    have z30 : q * q = q ^ 2 := by ring
    have z9 : (2 * M) * (2 * M) = 4 * (M * M) := by ring
    have h4 : 4 * (M * M) ≤ 4 * N := Nat.mul_le_mul_left 4 z3
    rw [z30, z9] at z1
    exact le_trans z1 h4
  obtain ⟨A₁, hA₁_card, hA₁_bdd, hA₁_cov⟩ := q4 K N M hK z104 A z90
  set T_max : ℕ := (2 * K + 1) * N
  have z47 : 0 < T_max := Nat.mul_pos (by omega) (by omega)
  have z20 : 2 * K * N + M * M ≤ T_max := by
    have z0 : T_max = 2 * K * N + N := by
      dsimp [T_max]
      ring
    rw [z0]
    exact Nat.add_le_add_left z3 (2 * K * N)
  set r : ℕ := M / (2 * K)
  set h : ℕ := M / 2
  have z18 : 2 * K * r ≤ M := by
    have hm := Nat.div_mul_le_self M (2 * K)
    have hc : r * (2 * K) = 2 * K * r := by ring
    rwa [hc] at hm
  have z87 : 2 * h ≤ M := by
    have hm := Nat.div_mul_le_self M 2
    have hc : h * 2 = 2 * h := by ring
    rwa [hc] at hm
  have z55 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with z53 | z54
    · have z96 : M % (2 * K) < 2 * K := Nat.mod_lt M (by omega)
      have z21 : (2 * K) * r + M % (2 * K) = M := Nat.div_add_mod M (2 * K)
      rw [z53, Nat.mul_zero, zero_add] at z21
      omega
    · exact z54
  have z110 : 1 ≤ h := by omega
  have z100 : r < M := by
    have h1 : 2 * r ≤ M := by
      have hm : 1 * (2 * r) ≤ K * (2 * r) := Nat.mul_le_mul_right (2 * r) hK
      have hc : K * (2 * r) = 2 * K * r := by ring
      rw [one_mul, hc] at hm
      exact le_trans hm z18
    omega
  have z37 : h < M := by omega
  let Grid : Finset (ℕ × ℕ) := (Finset.range M) ×ˢ (Finset.range M)
  let PosR : Finset ℕ := (Finset.range r).image (fun x => x + 1)
  have z15 : PosR.card = r := by
    dsimp [PosR]
    rw [Finset.card_image_of_injective _ (fun x y z133 => by omega), Finset.card_range]
  let BoxD : Finset (ℕ × ℕ) := PosR ×ˢ PosR
  have z13 : BoxD.card = r * r := by
    dsimp [BoxD]
    rw [Finset.card_product, z15]
  let BoxS : Finset (ℕ × ℕ) := (Finset.range h) ×ˢ (Finset.range h)
  have z14 : BoxS.card = h * h := by
    dsimp [BoxS]
    rw [Finset.card_product, Finset.card_range]
  let B3 : ℕ → Finset (ℕ × ℕ) := fun t =>
    Grid.filter (fun p => t + p.1 + M * p.2 ∈ A₁)
  have z23 : ∀ t : ℕ, (B3 t).card ≤ A.card := by
    intro t
    let z31 : ℕ × ℕ → ℕ := fun p => t + p.1 + M * p.2
    have z97 : (B3 t).image z31 ⊆ A₁ := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hp).2
    have z93 : Set.InjOn z31 ((B3 t : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ z116 p₂ z117 z12
      have z108 : p₁ ∈ Grid := (Finset.mem_filter.mp z116).1
      have z109 : p₂ ∈ Grid := (Finset.mem_filter.mp z117).1
      have z114 : p₁.1 < M := Finset.mem_range.mp (Finset.mem_product.mp z108).1
      have z115 : p₂.1 < M := Finset.mem_range.mp (Finset.mem_product.mp z109).1
      have z91 : p₁.1 + M * p₁.2 = p₂.1 + M * p₂.2 := by
        dsimp [z31] at z12
        omega
      exact q2 z114 z115 z91
    have z27 : ((B3 t).image z31).card = (B3 t).card :=
      Finset.card_image_of_injOn z93
    have z51 : (B3 t).card ≤ A₁.card := by
      rw [← z27]
      exact Finset.card_le_card z97
    exact le_trans z51 hA₁_card
  let Covers : ℕ → ℕ × ℕ → Prop := fun t u =>
    ∃ s ∈ Grid, ∀ j : ℕ, j < K → (s.1 + j * u.1, s.2 + j * u.2) ∈ B3 t
  have z26 : ∀ u ∈ BoxD,
      h * h ≤ ((Finset.range T_max).filter (fun t => Covers t u)).card := by
    intro u hu
    obtain ⟨z45, hu2_mem⟩ := Finset.mem_product.mp hu
    obtain ⟨i₁, hi₁, hu1_eq⟩ := Finset.mem_image.mp z45
    obtain ⟨i₂, hi₂, hu2_eq⟩ := Finset.mem_image.mp hu2_mem
    have z111 : i₁ < r := Finset.mem_range.mp hi₁
    have z112 : i₂ < r := Finset.mem_range.mp hi₂
    have z120 : 1 ≤ u.1 := by omega
    have z57 : u.1 ≤ r := by omega
    have z121 : 1 ≤ u.2 := by omega
    have z58 : u.2 ≤ r := by omega
    set d : ℕ := u.1 + M * u.2
    have z29 : 1 ≤ d ∧ d ≤ N := by
      refine ⟨by omega, ?_⟩
      have z105 : u.1 ≤ M - 1 := by omega
      have z106 : M * u.2 ≤ M * (M - 1) := Nat.mul_le_mul_left M (by omega)
      have z72 : d ≤ (M - 1) + M * (M - 1) := Nat.add_le_add z105 z106
      have z0 : (M - 1) + M * (M - 1) + 1 = M * M := by
        have z32 : M - 1 + 1 = M := by omega
        calc
          (M - 1) + M * (M - 1) + 1 = (M + 1) * (M - 1) + 1 := by ring
          _ = M * (M - 1) + (M - 1 + 1) := by ring
          _ = M * (M - 1) + M * 1 := by rw [z32, mul_one]
          _ = M * (M - 1 + 1) := by rw [← mul_add]
          _ = M * M := by rw [z32]
      have z73 : (M - 1) + M * (M - 1) ≤ M * M := by
        rw [← z0]
        omega
      exact le_trans z72 (le_trans z73 z3)
    obtain ⟨z7, hx_mem, hx_ap⟩ := hA₁_cov d z29
    obtain ⟨z17, hx_hi_W⟩ := hA₁_bdd z7 hx_mem
    have z78 : z7 < T_max := lt_of_lt_of_le hx_hi_W z20
    let sh : ℕ × ℕ → ℕ := fun s => z7 - (s.1 + M * s.2)
    have z4 : ∀ s ∈ BoxS, s.1 + M * s.2 < M * M := by
      intro s hs
      have z119 : s.1 < h := Finset.mem_range.mp (Finset.mem_product.mp hs).1
      have z132 : s.2 < h := Finset.mem_range.mp (Finset.mem_product.mp hs).2
      have z71 : s.1 < M := lt_trans z119 z37
      have z10 : M * s.2 ≤ M * (M - 1) := Nat.mul_le_mul_left M (by omega)
      have z0 : M + M * (M - 1) = M * M := by
        have z32 : 1 + (M - 1) = M := by omega
        calc
          M + M * (M - 1) = M * 1 + M * (M - 1) := by ring
          _ = M * (1 + (M - 1)) := by rw [← mul_add]
          _ = M * M := by rw [z32]
      have z98 : s.1 + M * s.2 < M + M * (M - 1) :=
        Nat.add_lt_add_of_lt_of_le z71 z10
      rwa [z0] at z98
    have z43 : BoxS.image sh ⊆ (Finset.range T_max).filter (fun t => Covers t u) := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      have z129 : s.1 < h := Finset.mem_range.mp (Finset.mem_product.mp hs).1
      have z130 : s.2 < h := Finset.mem_range.mp (Finset.mem_product.mp hs).2
      have z56 : s.1 + M * s.2 < M * M := z4 s hs
      have z77 : sh s < T_max := lt_of_le_of_lt (Nat.sub_le _ _) z78
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z77, ?_⟩
      have z42 : s ∈ Grid :=
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      refine ⟨s, z42, fun j hj => ?_⟩
      have z48 : s.1 + j * u.1 < M := by
        have z6 : j * u.1 ≤ (K - 1) * r := Nat.mul_le_mul (by omega) z57
        have z10 : (K - 1) * r ≤ K * r := Nat.mul_le_mul_right r (by omega)
        have z52 : 2 * (j * u.1) ≤ 2 * (K * r) :=
          Nat.mul_le_mul_left 2 (le_trans z6 z10)
        have hc : 2 * (K * r) = 2 * K * r := by ring
        have z113 : 2 * (j * u.1) ≤ M := le_trans z52 (by rwa [hc])
        omega
      have z49 : s.2 + j * u.2 < M := by
        have z6 : j * u.2 ≤ (K - 1) * r := Nat.mul_le_mul (by omega) z58
        have z10 : (K - 1) * r ≤ K * r := Nat.mul_le_mul_right r (by omega)
        have z52 : 2 * (j * u.2) ≤ 2 * (K * r) :=
          Nat.mul_le_mul_left 2 (le_trans z6 z10)
        have hc : 2 * (K * r) = 2 * K * r := by ring
        have z113 : 2 * (j * u.2) ≤ M := le_trans z52 (by rwa [hc])
        omega
      have z41 : (s.1 + j * u.1, s.2 + j * u.2) ∈ Grid :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr z48, Finset.mem_range.mpr z49⟩
      refine Finset.mem_filter.mpr ⟨z41, ?_⟩
      have z44 : sh s + (s.1 + j * u.1) + M * (s.2 + j * u.2) = z7 + j * d := by
        have z50 : s.1 + M * s.2 ≤ z7 := le_of_lt (lt_of_lt_of_le z56 z17)
        have z69 : sh s + (s.1 + M * s.2) = z7 := Nat.sub_add_cancel z50
        have z92 :
            sh s + (s.1 + j * u.1) + M * (s.2 + j * u.2) =
              (sh s + (s.1 + M * s.2)) + j * (u.1 + M * u.2) := by
          ring
        rw [z92, z69]
      rw [z44]
      exact hx_ap j hj
    have z39 : Set.InjOn sh ((BoxS : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro s₁ z85 s₂ z86 z12
      have z94 : s₁.1 + M * s₁.2 < M * M := z4 s₁ z85
      have z95 : s₂.1 + M * s₂.2 < M * M := z4 s₂ z86
      have z51 : s₁.1 + M * s₁.2 ≤ z7 := le_of_lt (lt_of_lt_of_le z94 z17)
      have z131 : s₂.1 + M * s₂.2 ≤ z7 := le_of_lt (lt_of_lt_of_le z95 z17)
      have z36 : s₁.1 + M * s₁.2 = s₂.1 + M * s₂.2 := by
        dsimp [sh] at z12
        omega
      have z75 : s₁.1 < M := by
        have := Finset.mem_range.mp (Finset.mem_product.mp z85).1
        omega
      have z76 : s₂.1 < M := by
        have := Finset.mem_range.mp (Finset.mem_product.mp z86).1
        omega
      exact q2 z75 z76 z36
    have z28 : (BoxS.image sh).card = h * h := by
      rw [Finset.card_image_of_injOn z39, z14]
    rw [← z28]
    exact Finset.card_le_card z43
  have z16 :
      (r * r) * (h * h) ≤
        ∑ t ∈ Finset.range T_max, (BoxD.filter (fun u => Covers t u)).card := by
    have h1 :
        ∑ _u ∈ BoxD, (h * h) ≤
          ∑ u ∈ BoxD, ((Finset.range T_max).filter (fun t => Covers t u)).card :=
      Finset.sum_le_sum z26
    simp only [Finset.sum_const, smul_eq_mul, z13] at h1
    have z74 :
        ∑ u ∈ BoxD, ((Finset.range T_max).filter (fun t => Covers t u)).card =
          ∑ t ∈ Finset.range T_max, (BoxD.filter (fun u => Covers t u)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rwa [z74] at h1
  obtain ⟨t₀, _, ht₀_ge⟩ :=
    q3 (Finset.range T_max)
      ⟨0, Finset.mem_range.mpr z47⟩
      (fun t => (BoxD.filter (fun u => Covers t u)).card)
      ((r * r) * (h * h))
      z16
  rw [Finset.card_range] at ht₀_ge
  let D₀ : Finset (ℕ × ℕ) := BoxD.filter (fun u => Covers t₀ u)
  have z46 : (r * r) * (h * h) ≤ T_max * D₀.card := ht₀_ge
  have z5 : M ≤ 4 * K * r := by
    have z21 : (2 * K) * r + M % (2 * K) = M := Nat.div_add_mod M (2 * K)
    have z96 : M % (2 * K) < 2 * K := Nat.mod_lt M (by omega)
    have z101 : 2 * K ≤ (2 * K) * r := by
      have hm := Nat.mul_le_mul_left (2 * K) z55
      simpa using hm
    have h4 : 4 * K * r = (2 * K) * r + (2 * K) * r := by ring
    omega
  have z8 : M ≤ 3 * h := by
    have z107 : 2 * h + M % 2 = M := Nat.div_add_mod M 2
    have z128 : M % 2 < 2 := Nat.mod_lt M (by omega)
    omega
  have z84 : q ^ 2 ≤ 7000 * K ^ 3 * D₀.card := by
    have z66 : M * M ≤ 16 * K ^ 2 * (r * r) := by
      have hm := Nat.mul_le_mul z5 z5
      have z11 : (4 * K * r) * (4 * K * r) = 16 * K ^ 2 * (r * r) := by ring
      rwa [z11] at hm
    have z65 : M * M ≤ 9 * (h * h) := by
      have hm := Nat.mul_le_mul z8 z8
      have z11 : (3 * h) * (3 * h) = 9 * (h * h) := by ring
      rwa [z11] at hm
    have z103 : (M * M) * (M * M) ≤ 144 * K ^ 2 * ((r * r) * (h * h)) := by
      have hm := Nat.mul_le_mul z66 z65
      have z11 : (16 * K ^ 2 * (r * r)) * (9 * (h * h)) =
          144 * K ^ 2 * ((r * r) * (h * h)) := by ring
      rwa [z11] at hm
    have z19 : N ≤ 4 * (M * M) := by
      have z6 : M + 1 ≤ 2 * M := by omega
      have z1 : (M + 1) * (M + 1) ≤ (2 * M) * (2 * M) := Nat.mul_le_mul z6 z6
      have z0 : (2 * M) * (2 * M) = 4 * (M * M) := by ring
      rw [z0] at z1
      exact le_of_lt (lt_of_lt_of_le z2 z1)
    have z68 : T_max ≤ 12 * K * (M * M) := by
      have z6 : 2 * K + 1 ≤ 3 * K := by omega
      have z10 : (2 * K + 1) * N ≤ (3 * K) * (4 * (M * M)) := Nat.mul_le_mul z6 z19
      have z0 : (3 * K) * (4 * (M * M)) = 12 * K * (M * M) := by ring
      exact le_trans z10 (le_of_eq z0)
    have z67 : (M * M) * (M * M) ≤ (M * M) * (1728 * K ^ 3 * D₀.card) := by
      have h1 : 144 * K ^ 2 * ((r * r) * (h * h)) ≤ 144 * K ^ 2 * (T_max * D₀.card) :=
        Nat.mul_le_mul_left _ z46
      have h2 : T_max * D₀.card ≤ (12 * K * (M * M)) * D₀.card :=
        Nat.mul_le_mul_right D₀.card z68
      have h3 : 144 * K ^ 2 * (T_max * D₀.card) ≤
          144 * K ^ 2 * ((12 * K * (M * M)) * D₀.card) :=
        Nat.mul_le_mul_left _ h2
      have z0 : 144 * K ^ 2 * ((12 * K * (M * M)) * D₀.card) =
          (M * M) * (1728 * K ^ 3 * D₀.card) := by ring
      exact le_trans z103 (le_trans h1 (le_trans h3 (le_of_eq z0)))
    have z35 : 0 < M * M := Nat.mul_pos (by omega) (by omega)
    have z64 : M * M ≤ 1728 * K ^ 3 * D₀.card :=
      Nat.le_of_mul_le_mul_left z67 z35
    have z70 : q ^ 2 ≤ 4 * (M * M) := by
      have z1 : q * q ≤ (2 * M) * (2 * M) := Nat.mul_le_mul hq_le_2M hq_le_2M
      have z30 : q * q = q ^ 2 := by ring
      have z9 : (2 * M) * (2 * M) = 4 * (M * M) := by ring
      rwa [z30, z9] at z1
    have h4 : 4 * (M * M) ≤ 4 * (1728 * K ^ 3 * D₀.card) :=
      Nat.mul_le_mul_left 4 z64
    have z63 : 4 * (1728 * K ^ 3 * D₀.card) ≤ 7000 * K ^ 3 * D₀.card := by
      have z0 : 4 * (1728 * K ^ 3 * D₀.card) = 6912 * (K ^ 3 * D₀.card) := by ring
      have z9 : 7000 * K ^ 3 * D₀.card = 7000 * (K ^ 3 * D₀.card) := by ring
      rw [z0, z9]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans z70 (le_trans h4 z63)
  let π : ℕ × ℕ → ZMod q × ZMod q := fun p => ((p.1 : ZMod q), (p.2 : ZMod q))
  let S₀ : Finset (ZMod q × ZMod q) := (B3 t₀).image π
  let D : Finset (ZMod q × ZMod q) := D₀.image π
  have z25 : S₀.card ≤ A.card := le_trans Finset.card_image_le (z23 t₀)
  have z38 : Set.InjOn π ((D₀ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro u₁ z122 u₂ z123 z12
    have z81 : u₁ ∈ BoxD := (Finset.mem_filter.mp z122).1
    have z82 : u₂ ∈ BoxD := (Finset.mem_filter.mp z123).1
    obtain ⟨i₁, hi₁, hu₁_1⟩ := Finset.mem_image.mp (Finset.mem_product.mp z81).1
    obtain ⟨j₁, hj₁, hu₁_2⟩ := Finset.mem_image.mp (Finset.mem_product.mp z81).2
    obtain ⟨i₂, hi₂, hu₂_1⟩ := Finset.mem_image.mp (Finset.mem_product.mp z82).1
    obtain ⟨j₂, hj₂, hu₂_2⟩ := Finset.mem_image.mp (Finset.mem_product.mp z82).2
    have z124 : i₁ < r := Finset.mem_range.mp hi₁
    have z126 : j₁ < r := Finset.mem_range.mp hj₁
    have z125 : i₂ < r := Finset.mem_range.mp hi₂
    have z127 : j₂ < r := Finset.mem_range.mp hj₂
    have z59 : u₁.1 < q := by omega
    have z60 : u₁.2 < q := by omega
    have z61 : u₂.1 < q := by omega
    have z62 : u₂.2 < q := by omega
    have h1 : (u₁.1 : ZMod q) = (u₂.1 : ZMod q) := congr_arg Prod.fst z12
    have h2 : (u₁.2 : ZMod q) = (u₂.2 : ZMod q) := congr_arg Prod.snd z12
    exact Prod.ext (q1 z59 z61 h1) (q1 z60 z62 h2)
  have z33 : D.card = D₀.card := Finset.card_image_of_injOn z38
  refine ⟨q, hq_prime, z24, z22, S₀, D, z25, ?_, ?_⟩
  · rwa [z33]
  · intro d hd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨_, s, _, hs_cov⟩ := Finset.mem_filter.mp hu
    refine ⟨π s, fun j hj => ?_⟩
    have z40 : (s.1 + j * u.1, s.2 + j * u.2) ∈ B3 t₀ := hs_cov j hj
    have z79 : π (s.1 + j * u.1, s.2 + j * u.2) = π s + j • π u := by
      ext <;> simp [π, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
    exact Finset.mem_image.mpr ⟨(s.1 + j * u.1, s.2 + j * u.2), z40, z79⟩

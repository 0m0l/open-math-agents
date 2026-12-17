import OMAStatements.S_mo_157145

theorem OMA.solution : type_of% @OMA.S_mo_157145.main := by
  let hP : ℕ → ℕ → ℤ → ℕ := fun n p m =>
    if p = 0 then
      if 0 ≤ m then Nat.choose (m.toNat + n) n else 0
    else if p = n then
      if m ≤ -(n : ℤ) - 1 then Nat.choose ((-m - 1).toNat) n else 0
    else 0
  let hQ : ℕ → ℤ → ℤ → ℕ := fun p u v =>
    if p = 0 then hP 1 0 u * hP 1 0 v
    else if p = 1 then hP 1 0 u * hP 1 1 v + hP 1 1 u * hP 1 0 v
    else if p = 2 then hP 1 1 u * hP 1 1 v
    else 0
  have hP_vanish : ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℤ),
      (∀ p : ℕ, hP n p m = 0) ↔ (-(n : ℤ) ≤ m ∧ m ≤ -1) := by
    intro n hn m
    constructor
    · intro h
      have h0 : hP n 0 m = 0 := h 0
      have hlt0 : m ≤ -1 := by
        by_contra hge
        have hm0 : 0 ≤ m := by omega
        have hpos : 0 < Nat.choose (m.toNat + n) n :=
          Nat.choose_pos (Nat.le_add_left n m.toNat)
        have hval : hP n 0 m = Nat.choose (m.toNat + n) n := by
          simp [hP, hm0]
        omega
      have hnn : hP n n m = 0 := h n
      have hge_n : -(n : ℤ) ≤ m := by
        by_contra hlt
        have hmn : m ≤ -(n : ℤ) - 1 := by omega
        have hne0 : n ≠ 0 := by omega
        have hle : n ≤ (-m - 1).toNat := by omega
        have hpos : 0 < Nat.choose ((-m - 1).toNat) n := Nat.choose_pos hle
        have hval : hP n n m = Nat.choose ((-m - 1).toNat) n := by
          simp [hP, hne0, hmn]
        omega
      exact ⟨hge_n, hlt0⟩
    · rintro ⟨hge, hle⟩ p
      by_cases hp0 : p = 0
      · have hnot : ¬ (0 ≤ m) := by omega
        simp [hP, hp0, hnot]
      · by_cases hpn : p = n
        · have hnot : ¬ (m ≤ -(n : ℤ) - 1) := by omega
          have hne0 : n ≠ 0 := by omega
          simp [hP, hpn, hne0, hnot]
        · simp [hP, hp0, hpn]
  have hP_serre : ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℕ) (m : ℤ), p ≤ n →
      hP n p m = hP n (n - p) (-m - (n : ℤ) - 1) := by
    intro n hn p m hp
    by_cases hp0 : p = 0
    · subst hp0
      have hne0 : n ≠ 0 := by omega
      have hiff : (0 ≤ m) ↔ (-m - (n : ℤ) - 1 ≤ -(n : ℤ) - 1) := by omega
      by_cases hm : 0 ≤ m
      · have hm' : -m - (n : ℤ) - 1 ≤ -(n : ℤ) - 1 := hiff.mp hm
        have harg : m.toNat + n = (-(-m - (n : ℤ) - 1) - 1).toNat := by omega
        simp [hP, hne0, hm, hm', harg]
      · have hm' : ¬ (-m - (n : ℤ) - 1 ≤ -(n : ℤ) - 1) := fun h => hm (hiff.mpr h)
        simp [hP, hne0, hm, hm']
    · by_cases hpn : p = n
      · rw [hpn, Nat.sub_self]
        have hne0 : n ≠ 0 := by omega
        have hiff : (m ≤ -(n : ℤ) - 1) ↔ (0 ≤ -m - (n : ℤ) - 1) := by omega
        by_cases hm : m ≤ -(n : ℤ) - 1
        · have hm' : 0 ≤ -m - (n : ℤ) - 1 := hiff.mp hm
          have harg : (-m - 1).toNat = (-m - (n : ℤ) - 1).toNat + n := by omega
          dsimp only [hP]
          rw [if_neg hne0, if_pos rfl, if_pos hm, if_pos rfl, if_pos hm', harg]
        · have hm' : ¬ (0 ≤ -m - (n : ℤ) - 1) := fun h => hm (hiff.mpr h)
          dsimp only [hP]
          rw [if_neg hne0, if_pos rfl, if_neg hm, if_pos rfl, if_neg hm']
      · have h1 : n - p ≠ 0 := by omega
        have h2 : n - p ≠ n := by omega
        simp [hP, hp0, hpn, h1, h2]
  have hP1_zero : ∀ u : ℤ, hP 1 0 u = if 0 ≤ u then u.toNat + 1 else 0 := by
    intro u
    by_cases hu : 0 ≤ u
    · simp [hP, hu]
    · simp [hP, hu]
  have hP1_one : ∀ u : ℤ, hP 1 1 u = if u ≤ -2 then (-u - 1).toNat else 0 := by
    intro u
    by_cases hu : u ≤ -2
    · simp [hP, hu]
    · simp [hP, hu]
  have hP1_euler : ∀ u : ℤ, (hP 1 0 u : ℤ) - (hP 1 1 u : ℤ) = u + 1 := by
    intro u
    rw [hP1_zero, hP1_one]
    by_cases hu0 : 0 ≤ u
    · have hu2 : ¬ (u ≤ -2) := by omega
      simp [hu0, hu2]; omega
    · by_cases hu2 : u ≤ -2
      · simp [hu0, hu2]; omega
      · simp [hu0, hu2]; omega
  have hQ_vanish : ∀ u v : ℤ, (∀ p : ℕ, hQ p u v = 0) ↔ (u = -1 ∨ v = -1) := by
    intro u v
    constructor
    · intro h
      have h0 : hP 1 0 u * hP 1 0 v = 0 := by simpa [hQ] using h 0
      have h1 : hP 1 0 u * hP 1 1 v + hP 1 1 u * hP 1 0 v = 0 := by simpa [hQ] using h 1
      have h2 : hP 1 1 u * hP 1 1 v = 0 := by simpa [hQ] using h 2
      have h1a : hP 1 0 u * hP 1 1 v = 0 := by omega
      have h1b : hP 1 1 u * hP 1 0 v = 0 := by omega
      by_cases hu0 : hP 1 0 u = 0
      · by_cases hu1 : hP 1 1 u = 0
        · left
          rw [hP1_zero] at hu0
          rw [hP1_one] at hu1
          by_cases h0u : 0 ≤ u
          · simp [h0u] at hu0
          · by_cases h2u : u ≤ -2
            · simp [h2u] at hu1; omega
            · omega
        · right
          have hv0 : hP 1 0 v = 0 := (Nat.mul_eq_zero.mp h1b).resolve_left hu1
          have hv1 : hP 1 1 v = 0 := (Nat.mul_eq_zero.mp h2).resolve_left hu1
          rw [hP1_zero] at hv0
          rw [hP1_one] at hv1
          by_cases h0v : 0 ≤ v
          · simp [h0v] at hv0
          · by_cases h2v : v ≤ -2
            · simp [h2v] at hv1; omega
            · omega
      · right
        have hv0 : hP 1 0 v = 0 := (Nat.mul_eq_zero.mp h0).resolve_left hu0
        have hv1 : hP 1 1 v = 0 := (Nat.mul_eq_zero.mp h1a).resolve_left hu0
        rw [hP1_zero] at hv0
        rw [hP1_one] at hv1
        by_cases h0v : 0 ≤ v
        · simp [h0v] at hv0
        · by_cases h2v : v ≤ -2
          · simp [h2v] at hv1; omega
          · omega
    · rintro (rfl | rfl) p
      · have hu0 : hP 1 0 (-1) = 0 := by rw [hP1_zero]; simp
        have hu1 : hP 1 1 (-1) = 0 := by rw [hP1_one]; simp
        simp [hQ, hu0, hu1]
      · have hv0 : hP 1 0 (-1) = 0 := by rw [hP1_zero]; simp
        have hv1 : hP 1 1 (-1) = 0 := by rw [hP1_one]; simp
        simp [hQ, hv0, hv1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact semi-orthogonality and Serre duality on ℙ^n
    intro n hn
    refine ⟨?_, hP_serre n hn⟩
    intro a b
    rw [hP_vanish n hn (a - b)]
    omega
  · -- Part 2: Beilinson's full exceptional collection on ℙ^n
    intro n hn
    refine ⟨?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · simp
      · intro p hp
        by_cases hpn : p = n
        · have hne0 : n ≠ 0 := by omega
          simp [hpn, hne0]
          omega
        · simp [hp, hpn]
    · intro i j hij
      rw [hP_vanish n hn ((i : ℤ) - (j : ℤ))]
      have hlt : i.val < j.val := hij
      have hj : j.val ≤ n := by omega
      omega
  · -- Part 3: Sharp obstruction for Veronese embeddings v_d : ℙ^n ↪ ℙ^N (d ≥ 2)
    intro n d hn hd
    refine ⟨?_, ?_⟩
    · intro r k hk
      have hstep : ∀ i j : Fin r, i < j →
          1 ≤ (d : ℤ) * (k j - k i) ∧ (d : ℤ) * (k j - k i) ≤ (n : ℤ) := by
        intro i j hij
        have h := (hP_vanish n hn ((d : ℤ) * k i - (d : ℤ) * k j)).mp (hk i j hij)
        have hmul : (d : ℤ) * (k j - k i) = -((d : ℤ) * k i - (d : ℤ) * k j) := by
          rw [Int.mul_sub, Int.neg_sub]
        omega
      have hinc : ∀ i j : Fin r, i < j → k i + 1 ≤ k j := by
        intro i j hij
        have h1 := (hstep i j hij).1
        have hpos : 0 < k j - k i := by
          by_contra hle
          have hle' : k j - k i ≤ 0 := by omega
          have hmul : (d : ℤ) * (k j - k i) ≤ (d : ℤ) * 0 :=
            Int.mul_le_mul_of_nonneg_left hle' (by omega)
          rw [Int.mul_zero] at hmul
          omega
        omega
      have hchain : ∀ (m : ℕ) (hm : m < r),
          k ⟨0, by omega⟩ + (m : ℤ) ≤ k ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro _; omega
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hlt : (⟨m, by omega⟩ : Fin r) < ⟨m + 1, hm⟩ := by
            show m < m + 1; omega
          have h1 := hinc ⟨m, by omega⟩ ⟨m + 1, hm⟩ hlt
          omega
      have hbound : r ≤ n / d + 1 := by
        by_cases hr : r ≤ 1
        · have h0 : 0 ≤ n / d := Nat.zero_le _
          omega
        · have hr2 : 2 ≤ r := by omega
          have hlast := hchain (r - 1) (by omega)
          have hlt : (⟨0, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ := by
            show 0 < r - 1; omega
          have hup := (hstep ⟨0, by omega⟩ ⟨r - 1, by omega⟩ hlt).2
          have hdiff : ((r - 1 : ℕ) : ℤ) ≤ k ⟨r - 1, by omega⟩ - k ⟨0, by omega⟩ := by omega
          have hmul : (d : ℤ) * ((r - 1 : ℕ) : ℤ) ≤ (d : ℤ) * (k ⟨r - 1, by omega⟩ - k ⟨0, by omega⟩) :=
            Int.mul_le_mul_of_nonneg_left hdiff (by omega)
          have hnat : d * (r - 1) ≤ n := by
            have : ((d * (r - 1) : ℕ) : ℤ) ≤ (n : ℤ) := by
              rw [Int.natCast_mul]
              omega
            exact Int.ofNat_le.mp this
          have hdiv : r - 1 ≤ n / d := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            simpa [Nat.mul_comm] using hnat
          omega
      refine ⟨hbound, ?_, ?_⟩
      · have hdiv_lt : n / d < n := Nat.div_lt_self (by omega) (by omega)
        omega
      · intro hnd
        have hdiv0 : n / d = 0 := Nat.div_eq_of_lt hnd
        omega
    · refine ⟨fun i => (i.val : ℤ), ?_⟩
      intro i j hij
      rw [hP_vanish n hn ((d : ℤ) * (i.val : ℤ) - (d : ℤ) * (j.val : ℤ))]
      have hlt : i.val < j.val := hij
      have hj : j.val ≤ n / d := by omega
      have hdiff_nat : 1 ≤ j.val - i.val ∧ j.val - i.val ≤ n / d := by omega
      have hmul_le : d * (j.val - i.val) ≤ n :=
        Nat.le_trans (Nat.mul_le_mul_left d hdiff_nat.2) (Nat.mul_div_le n d)
      have hmul_ge : 1 ≤ d * (j.val - i.val) := by
        have : 1 * 1 ≤ d * (j.val - i.val) := Nat.mul_le_mul (by omega) hdiff_nat.1
        simpa using this
      have hcast : (d : ℤ) * (j.val : ℤ) - (d : ℤ) * (i.val : ℤ) =
          ((d * (j.val - i.val) : ℕ) : ℤ) := by
        have : (j.val : ℤ) - (i.val : ℤ) = ((j.val - i.val : ℕ) : ℤ) := by omega
        rw [← Int.mul_sub, this, Int.natCast_mul]
      omega
  · -- Part 4: Künneth semi-orthogonality, Serre duality, HRR, and full length-4 collection on ℙ^1 × ℙ^1
    refine ⟨hQ_vanish, ?_, ?_, ?_⟩
    · intro p u v hp
      have hu2 : -u - ((1 : ℕ) : ℤ) - 1 = -u - 2 := by omega
      have hv2 : -v - ((1 : ℕ) : ℤ) - 1 = -v - 2 := by omega
      have hs0u : hP 1 0 u = hP 1 1 (-u - 2) := by
        have h := hP_serre 1 (Nat.le_refl 1) 0 u (by omega)
        rwa [hu2] at h
      have hs1u : hP 1 1 u = hP 1 0 (-u - 2) := by
        have h := hP_serre 1 (Nat.le_refl 1) 1 u (by omega)
        rwa [hu2] at h
      have hs0v : hP 1 0 v = hP 1 1 (-v - 2) := by
        have h := hP_serre 1 (Nat.le_refl 1) 0 v (by omega)
        rwa [hv2] at h
      have hs1v : hP 1 1 v = hP 1 0 (-v - 2) := by
        have h := hP_serre 1 (Nat.le_refl 1) 1 v (by omega)
        rwa [hv2] at h
      match p with
      | 0 =>
        show hP 1 0 u * hP 1 0 v = hP 1 1 (-u - 2) * hP 1 1 (-v - 2)
        rw [hs0u, hs0v]
      | 1 =>
        show hP 1 0 u * hP 1 1 v + hP 1 1 u * hP 1 0 v =
          hP 1 0 (-u - 2) * hP 1 1 (-v - 2) + hP 1 1 (-u - 2) * hP 1 0 (-v - 2)
        rw [hs0u, hs1u, hs0v, hs1v, Nat.add_comm]
      | 2 =>
        show hP 1 1 u * hP 1 1 v = hP 1 0 (-u - 2) * hP 1 0 (-v - 2)
        rw [hs1u, hs1v]
      | p + 3 => omega
    · intro u v
      have hu := hP1_euler u
      have hv := hP1_euler v
      have hprod : ((hP 1 0 u : ℤ) - (hP 1 1 u : ℤ)) * ((hP 1 0 v : ℤ) - (hP 1 1 v : ℤ)) =
          (u + 1) * (v + 1) := by rw [hu, hv]
      have hexp : (hQ 0 u v : ℤ) - (hQ 1 u v : ℤ) + (hQ 2 u v : ℤ) =
          ((hP 1 0 u : ℤ) - (hP 1 1 u : ℤ)) * ((hP 1 0 v : ℤ) - (hP 1 1 v : ℤ)) := by
        show ((hP 1 0 u * hP 1 0 v : ℕ) : ℤ) -
            ((hP 1 0 u * hP 1 1 v + hP 1 1 u * hP 1 0 v : ℕ) : ℤ) +
            ((hP 1 1 u * hP 1 1 v : ℕ) : ℤ) = _
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      rw [hexp, hprod]
    · refine ⟨?_, ?_⟩
      · intro i
        refine ⟨?_, ?_⟩
        · simp
        · intro p hp
          simp [hp]
      · intro i j hij
        rw [hQ_vanish]
        rcases i with ⟨iv, hiv⟩
        rcases j with ⟨jv, hjv⟩
        have hlt : iv < jv := hij
        match iv, jv with
        | 0, 1 => left; rfl
        | 0, 2 => right; rfl
        | 0, 3 => left; rfl
        | 1, 2 => right; rfl
        | 1, 3 => right; rfl
        | 2, 3 => left; rfl
        | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
        | _ + 4, _ | _, _ + 4 => omega
  · -- Part 5: Sharp obstruction for ℙ^1 × ℙ^1 embedded by any very ample 𝒪(a, b) (a, b ≥ 1)
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · intro r k hk
      have hpair : ∀ i j : Fin r, i < j →
          ((a : ℤ) * (k i - k j) = -1 ∨ (b : ℤ) * (k i - k j) = -1) := by
        intro i j hij
        have h := (hQ_vanish _ _).mp (hk i j hij)
        rwa [← Int.mul_sub, ← Int.mul_sub] at h
      have hmul_eq_one : ∀ (c : ℕ) (z : ℤ), 1 ≤ c → (c : ℤ) * z = 1 → z = 1 := by
        intro c z hc hcz
        have hge1 : 1 ≤ z := by
          by_contra hle
          have hle' : z ≤ 0 := by omega
          have := Int.mul_le_mul_of_nonneg_left hle' (by omega : (0 : ℤ) ≤ (c : ℤ))
          rw [Int.mul_zero] at this
          omega
        have hle1 : z ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ z := by omega
          have h1 : (c : ℤ) * 2 ≤ (c : ℤ) * z :=
            Int.mul_le_mul_of_nonneg_left hge2 (by omega)
          omega
        omega
      have hdiff1 : ∀ i j : Fin r, i < j → k j - k i = 1 := by
        intro i j hij
        rcases hpair i j hij with h1 | h2
        · have hpos : (a : ℤ) * (k j - k i) = 1 := by
            have : (a : ℤ) * (k j - k i) = -((a : ℤ) * (k i - k j)) := by
              rw [Int.mul_sub, Int.mul_sub, Int.neg_sub]
            omega
          exact hmul_eq_one a (k j - k i) ha hpos
        · have hpos : (b : ℤ) * (k j - k i) = 1 := by
            have : (b : ℤ) * (k j - k i) = -((b : ℤ) * (k i - k j)) := by
              rw [Int.mul_sub, Int.mul_sub, Int.neg_sub]
            omega
          exact hmul_eq_one b (k j - k i) hb hpos
      have hr2 : r ≤ 2 := by
        by_contra hgt
        have hr3 : 3 ≤ r := by omega
        have h01 := hdiff1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < 1; omega)
        have h12 := hdiff1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by show 1 < 2; omega)
        have h02 := hdiff1 ⟨0, by omega⟩ ⟨2, by omega⟩ (by show 0 < 2; omega)
        omega
      refine ⟨hr2, by omega, ?_⟩
      intro ha2 hb2
      by_contra hgt
      have hr2' : 2 ≤ r := by omega
      have h01 := hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < 1; omega)
      have hd01 := hdiff1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < 1; omega)
      have hneg : k ⟨0, by omega⟩ - k ⟨1, by omega⟩ = -1 := by omega
      rw [hneg] at h01
      omega
    · intro hab
      refine ⟨fun i => (i.val : ℤ), ?_⟩
      intro i j hij
      rw [hQ_vanish]
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      dsimp only
      rw [hi, hj]
      rcases hab with rfl | rfl
      · left; omega
      · right; omega

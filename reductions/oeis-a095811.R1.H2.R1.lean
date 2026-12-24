import OMAReductions.R_oeis_a095811_R1

/-!
For A095811, the Gauss count of primitive three-square representations bounds an
imaginary quadratic order class number. Filtering the class-number table above
each proposed maximum leaves 37 pairs. The finite computations below exclude
every one of them.

Credit: @TheBeems; the class-number route and the global cutoff were recorded
by @ilpoli in LTS desk note 2233328. The square counter is due to @sashaMSU.
Gauss's formula: Voight, Quaternion Algebras, Theorem 30.1.3.
Class-number data: https://github.com/AndrewVSutherland/EndECNF/blob/1cbb56fc2d973227e4309e90dd510689ae7d19d7/cmdiscs1000.txt
Census completeness: https://arxiv.org/abs/2610.21511, section 6.1.
-/

namespace OMA.R_oeis_a095811_R1_H2_R1

open Finset OMA.S_oeis_a095811

-- The counting argument recovers the third square root from the first two.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c273e51d4dd4db2e943e7b0d2ca0ecdce1c10488/proofs/oeis-a095811.R1.H1.lean
-- Credit: @sashaMSU
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exceptions_exclude {n m : ℕ} :
    let exceptions : List (ℕ × ℕ) :=
      [(3, 4075), (4, 7987), (6, 17803), (6, 19723),
       (7, 23083), (7, 27547), (7, 30067), (8, 35275),
       (10, 58507), (10, 58843), (12, 111763),
       (14, 106723), (14, 107083), (14, 111763), (14, 113107), (14, 126043),
       (16, 156643), (16, 159307), (16, 164803), (16, 166147),
       (18, 217627), (18, 222643), (20, 260947), (20, 274003), (20, 289963),
       (21, 301387), (24, 462883), (25, 462883),
       (27, 510547), (27, 517147), (27, 532123), (27, 546067), (28, 546067),
       (30, 598123), (30, 606523), (30, 615883), (30, 662803)]
    (n,m) ∈ exceptions → OMA.S_oeis_a095811.r m ≠ n := by
  intro exceptions h
  have odd_coordinates {m a b c : ℕ} (hm : m % 8 = 3)
      (hs : a ^ 2 + b ^ 2 + c ^ 2 = m) : a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
    have table : ∀ i j k : Fin 8, (i.val ^ 2 + j.val ^ 2 + k.val ^ 2) % 8 = 3 →
        i.val % 2 = 1 ∧ j.val % 2 = 1 ∧ k.val % 2 = 1 := by decide
    have h := (((Nat.mod_modEq a 8).pow 2).add ((Nat.mod_modEq b 8).pow 2)).add
      ((Nat.mod_modEq c 8).pow 2)
    rw [Nat.ModEq, hs, hm] at h
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using
      table ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩
        ⟨c % 8, Nat.mod_lt _ (by decide)⟩ h

  let oddValue (i : ℕ) : ℕ := 2 * i + 1

  let boundA (m : ℕ) : ℕ := ((m / 3).sqrt + 1) / 2

  let boundB (m i : ℕ) : ℕ := (((m - oddValue i ^ 2) / 2).sqrt + 1) / 2

  let remaining (m i j : ℕ) : ℕ := m - oddValue i ^ 2 - oddValue j ^ 2

  -- Bit sets of the square residues modulo 63 and 65.
  let possibleSquare (n : ℕ) : Bool :=
    (288872697407275667 : ℕ).testBit (n % 63) && (20863489977805260307 : ℕ).testBit (n % 65)

  have possibleSquare_sq (c : ℕ) : possibleSquare (c ^ 2) = true := by
    have h63 : ∀ u : Fin 63, (288872697407275667 : ℕ).testBit (u.val ^ 2 % 63) = true := by decide
    have h65 : ∀ u : Fin 65, (20863489977805260307 : ℕ).testBit (u.val ^ 2 % 65) = true := by decide
    simp only [possibleSquare, Bool.and_eq_true]
    exact ⟨by rw [Nat.pow_mod]; exact h63 ⟨c % 63, Nat.mod_lt _ (by decide)⟩,
      by rw [Nat.pow_mod]; exact h65 ⟨c % 65, Nat.mod_lt _ (by decide)⟩⟩

  let checkPair (m i j : ℕ) : Bool :=
    let t := remaining m i j
    decide (i ≤ j) && possibleSquare t && decide (t.sqrt ^ 2 = t)

  let pairSet (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
    (range (boundA m)).sigma fun i => (range (boundB m i)).filter fun j => checkPair m i j = true

  let countFast (m : ℕ) : ℕ :=
    ∑ i ∈ range (boundA m), Nat.count (fun j => checkPair m i j = true) (boundB m i)

  have countFast_eq_card (m : ℕ) : countFast m = (pairSet m).card := by
    simp only [countFast, pairSet, card_sigma, Nat.count_eq_card_filter_range]

  have encode_mem {m a b c : ℕ} (hm : m % 8 = 3) (hab : a ≤ b) (hbc : b ≤ c)
      (hs : a ^ 2 + b ^ 2 + c ^ 2 = m) : (Sigma.mk (a / 2) (b / 2) : Σ _ : ℕ, ℕ) ∈ pairSet m := by
    obtain ⟨haodd, hbodd, _⟩ := odd_coordinates hm hs
    have ha : oddValue (a / 2) = a := by dsimp only [oddValue]; omega
    have hb : oddValue (b / 2) = b := by dsimp only [oddValue]; omega
    have hab2 := Nat.pow_le_pow_left hab 2
    have hbc2 := Nat.pow_le_pow_left hbc 2
    have ha2 : a ≤ (m / 3).sqrt := Nat.le_sqrt'.mpr (by omega)
    have hb2 : b ≤ ((m - a ^ 2) / 2).sqrt := Nat.le_sqrt'.mpr (by omega)
    have hrem : remaining m (a / 2) (b / 2) = c ^ 2 := by dsimp only [remaining]; rw [ha, hb]; omega
    simp only [pairSet, mem_sigma, mem_range, mem_filter, boundA, boundB, ha]
    refine ⟨by omega, by omega, ?_⟩
    simp [checkPair, hrem, possibleSquare_sq, Nat.sqrt_eq', Nat.div_le_div_right hab]

  let decode (m : ℕ) (p : Σ _ : ℕ, ℕ) : ℕ × ℕ × ℕ :=
    (oddValue p.1, oddValue p.2, (remaining m p.1 p.2).sqrt)

  have decode_valid {m : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ pairSet m) :
      (decode m p).1 ≤ (decode m p).2.1 ∧ (decode m p).2.1 ≤ (decode m p).2.2 ∧
      (decode m p).1 ^ 2 + (decode m p).2.1 ^ 2 + (decode m p).2.2 ^ 2 = m := by
    simp only [pairSet, mem_sigma, mem_range, mem_filter] at hp
    obtain ⟨hA, hB, hpair⟩ := hp
    have ha : oddValue p.1 ^ 2 ≤ m / 3 := Nat.le_sqrt'.mp (by
      dsimp only [boundA] at hA
      dsimp only [oddValue]
      omega)
    have hb : oddValue p.2 ^ 2 ≤ (m - oddValue p.1 ^ 2) / 2 :=
      Nat.le_sqrt'.mp (by
        dsimp only [boundB] at hB
        change 2 * p.2 + 1 ≤ ((m - oddValue p.1 ^ 2) / 2).sqrt
        omega)
    simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hpair
    obtain ⟨⟨hle, _⟩, hsq⟩ := hpair
    have hab : oddValue p.1 ≤ oddValue p.2 := by dsimp only [oddValue]; omega
    have hbc : oddValue p.2 ≤ (remaining m p.1 p.2).sqrt :=
      Nat.le_sqrt'.mpr (by dsimp only [remaining]; omega)
    refine ⟨hab, hbc, ?_⟩
    change oddValue p.1 ^ 2 + oddValue p.2 ^ 2 + (remaining m p.1 p.2).sqrt ^ 2 = m
    rw [hsq]
    dsimp only [remaining]
    omega

  have count_eq_fast {m : ℕ} (hm : m % 8 = 3) : r m = countFast m := by
    rw [countFast_eq_card]
    unfold r
    refine card_bij' (fun (t : ℕ × ℕ × ℕ) _ => (⟨t.1 / 2, t.2.1 / 2⟩ : Σ _ : ℕ, ℕ))
      (fun p _ => decode m p) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter] at ht
      exact encode_mem hm ht.2.1 ht.2.2.1 ht.2.2.2
    · intro p hp
      obtain ⟨hab, hbc, hs⟩ := decode_valid hp
      have root_bound (z : ℕ) (hz : z ^ 2 ≤ m) : z < m + 1 :=
        Nat.lt_succ_of_le ((Nat.le_sqrt'.mpr hz).trans (Nat.sqrt_le_self _))
      simp only [mem_filter, mem_product, mem_range]
      exact ⟨⟨root_bound _ (by omega), root_bound _ (by omega), root_bound _ (by omega)⟩,
        hab, hbc, hs⟩
    · rintro ⟨a, b, c⟩ ht
      simp only [mem_filter] at ht
      have hs := ht.2.2.2
      obtain ⟨haodd, hbodd, _⟩ := odd_coordinates hm hs
      have ha : oddValue (a / 2) = a := by dsimp only [oddValue]; omega
      have hb : oddValue (b / 2) = b := by dsimp only [oddValue]; omega
      have hrem : remaining m (a / 2) (b / 2) = c ^ 2 := by dsimp only [remaining]; rw [ha, hb]; omega
      simp [decode, ha, hb, hrem, Nat.sqrt_eq']
    · rintro ⟨i, j⟩ _
      have h (k : ℕ) : oddValue k / 2 = k := by dsimp only [oddValue]; omega
      simp [decode, h]

  have counted_exceptions (i : Fin 37) :
      let p := exceptions.get ⟨i.val, i.isLt⟩
      p.2 % 8 = 3 ∧ countFast p.2 ≠ p.1 := by
    fin_cases i <;> decide +kernel +zetaReduce

  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  have hc := counted_exceptions ⟨i.val, i.isLt⟩
  change (exceptions.get i).2 % 8 = 3 ∧
    countFast (exceptions.get i).2 ≠ (exceptions.get i).1 at hc
  rw [hi] at hc
  rw [count_eq_fast hc.1]
  exact hc.2

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cfa750bce968b6cda228a86a84b8e414d77839a1/reductions/oeis-a223732.R2.lean#L178-L313 (via LTS Wiki)
private theorem sign_choice (a : ℤ) :
    ∃ s : Bool, (if s then -(a.natAbs : ℤ) else (a.natAbs : ℤ)) = a := by
  rcases Int.natAbs_eq a with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

private theorem abs_square (a : ℤ) : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by
  rcases Int.natAbs_eq a with h | h
  · exact congrArg (fun z : ℤ => z ^ 2) h.symm
  · simpa using congrArg (fun z : ℤ => z ^ 2) h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cfa750bce968b6cda228a86a84b8e414d77839a1/reductions/oeis-a223732.R2.lean#L7-L9 (via LTS Wiki)
/-- An ordered partition contributes at most six orders and eight sign choices. -/
theorem signed_le (m : ℕ) :
    ({t : ℤ × ℤ × ℤ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1} : Set _).ncard ≤
        48 * OMA.S_oeis_a095811.r m := by
  let orderedReps : Finset (ℕ × ℕ × ℕ) :=
    (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter fun t =>
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m
  let permuteThree (i : Fin 6) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    match i.val with
    | 0 => t
    | 1 => (t.1, t.2.2, t.2.1)
    | 2 => (t.2.1, t.1, t.2.2)
    | 3 => (t.2.1, t.2.2, t.1)
    | 4 => (t.2.2, t.1, t.2.1)
    | _ => (t.2.2, t.2.1, t.1)
  have sort_three (a b c : ℕ) :
      ∃ t : ℕ × ℕ × ℕ, ∃ i : Fin 6,
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
        permuteThree i t = (a, b, c) := by
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · exact ⟨(a, b, c), 0, hab, hbc, rfl, rfl⟩
      · by_cases hac : a ≤ c
        · exact ⟨(a, c, b), 1, hac, (lt_of_not_ge hbc).le, by ring, rfl⟩
        · exact ⟨(c, a, b), 3, (lt_of_not_ge hac).le, hab, by ring, rfl⟩
    · by_cases hac : a ≤ c
      · exact ⟨(b, a, c), 2, (lt_of_not_ge hab).le, hac, by ring, rfl⟩
      · by_cases hbc : b ≤ c
        · exact ⟨(b, c, a), 4, hbc, (lt_of_not_ge hac).le, by ring, rfl⟩
        · exact ⟨(c, b, a), 5, (lt_of_not_ge hbc).le, (lt_of_not_ge hab).le, by ring, rfl⟩
  let signedPermutation (k : Fin 6 × Bool × Bool × Bool)
      (t : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
    let p := permuteThree k.1 t
    (if k.2.1 then -(p.1 : ℤ) else (p.1 : ℤ),
     if k.2.2.1 then -(p.2.1 : ℤ) else (p.2.1 : ℤ),
     if k.2.2.2 then -(p.2.2 : ℤ) else (p.2.2 : ℤ))
  let tags : Finset (Fin 6 × Bool × Bool × Bool) := univ
  let inputs := tags ×ˢ orderedReps
  let orbit := inputs.image fun v => signedPermutation v.1 v.2
  have tags_card : tags.card = 48 := by
    change (Finset.univ : Finset (Fin 6 × Bool × Bool × Bool)).card = 48
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
  have sub : {t : ℤ × ℤ × ℤ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ) ∧
        Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1} ⊆
      (orbit : Set (ℤ × ℤ × ℤ)) := by
    rintro ⟨x, y, z⟩ hxyz
    have hcast : (x.natAbs : ℤ)^2 + (y.natAbs : ℤ)^2 + (z.natAbs : ℤ)^2 = (m : ℤ) := by
      rw [abs_square, abs_square, abs_square]
      exact hxyz.1
    have hs : x.natAbs^2 + y.natAbs^2 + z.natAbs^2 = m := by exact_mod_cast hcast
    obtain ⟨t, i, hab, hbc, hsum, hperm⟩ := sort_three x.natAbs y.natAbs z.natAbs
    rw [hs] at hsum
    have root_bound (u : ℕ) (hu : u^2 ≤ m) : u < m + 1 :=
      Nat.lt_succ_of_le ((Nat.le_sqrt'.mpr hu).trans (Nat.sqrt_le_self _))
    have ht : t ∈ orderedReps := by
      simp only [orderedReps, mem_filter, mem_product, mem_range]
      exact ⟨⟨root_bound _ (by omega), root_bound _ (by omega), root_bound _ (by omega)⟩,
        hab, hbc, hsum⟩
    obtain ⟨sx, hsx⟩ := sign_choice x
    obtain ⟨sy, hsy⟩ := sign_choice y
    obtain ⟨sz, hsz⟩ := sign_choice z
    change (x, y, z) ∈ orbit
    refine Finset.mem_image.mpr ⟨((i, sx, sy, sz), t), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, ht⟩
    · change signedPermutation (i, sx, sy, sz) t = (x, y, z)
      simp only [signedPermutation, hperm, Prod.fst, Prod.snd]
      rw [hsx, hsy, hsz]
  calc
    _ ≤ orbit.card := by
      rw [← Set.ncard_coe_finset orbit]
      exact Set.ncard_le_ncard sub orbit.finite_toSet
    _ ≤ inputs.card := Finset.card_image_le
    _ = 48 * OMA.S_oeis_a095811.r m := by
      change (tags ×ˢ orderedReps).card = 48 * orderedReps.card
      rw [Finset.card_product, tags_card]

open OMA.S_oeis_a095811

-- Reduced forms in H1 and H2 are from https://github.com/lefttosolve2/open-math-agents/blob/cfa750bce968b6cda228a86a84b8e414d77839a1/reductions/oeis-a223732.R2.lean#L16-L21 (via LTS Wiki).
private theorem residue_ne_seven {m : ℕ} (h : 0 < r m) : m % 8 ≠ 7 := by
  intro hseven
  obtain ⟨t, ht⟩ := Finset.card_pos.mp h
  have hs := (Finset.mem_filter.mp ht).2.2.2
  have hmod := (((Nat.mod_modEq t.1 8).pow 2).add ((Nat.mod_modEq t.2.1 8).pow 2)).add
    ((Nat.mod_modEq t.2.2 8).pow 2)
  rw [Nat.ModEq, hs, hseven] at hmod
  have table : ∀ i j k : Fin 8, (i.val ^ 2 + j.val ^ 2 + k.val ^ 2) % 8 ≠ 7 := by decide
  exact table ⟨t.1 % 8, Nat.mod_lt _ (by decide)⟩
    ⟨t.2.1 % 8, Nat.mod_lt _ (by decide)⟩ ⟨t.2.2 % 8, Nat.mod_lt _ (by decide)⟩ hmod

/-- The lower-bound direction of Gauss's primitive three-square formula. -/
def H1 : Prop :=
  let reducedForms (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
    {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
      ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
      (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
      Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}
  let signedReps (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
    {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}
  ∀ m : ℕ, 3 < m → ¬ 4 ∣ m → m % 8 ≠ 7 →
    (if m % 8 = 3 then 24 else 12) *
      (reducedForms (if m % 8 = 3 then m else 4 * m)).ncard ≤ (signedReps m).ncard

/-- The portion of the imaginary quadratic order census above the thirty proposed bounds. -/
def H2 : Prop :=
  let reducedForms (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
    {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
      ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
      (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
      Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}
  let exceptions : List (ℕ × ℕ) :=
    [(3, 4075), (4, 7987), (6, 17803), (6, 19723),
     (7, 23083), (7, 27547), (7, 30067), (8, 35275),
     (10, 58507), (10, 58843), (12, 111763),
     (14, 106723), (14, 107083), (14, 111763), (14, 113107), (14, 126043),
     (16, 156643), (16, 159307), (16, 164803), (16, 166147),
     (18, 217627), (18, 222643), (20, 260947), (20, 274003), (20, 289963),
     (21, 301387), (24, 462883), (25, 462883),
     (27, 510547), (27, 517147), (27, 532123), (27, 546067), (28, 546067),
     (30, 598123), (30, 606523), (30, 615883), (30, 662803)]
  ∀ n m : ℕ, 1 ≤ n → n ≤ 30 → vals.getD (n - 1) 0 < m → ¬ 4 ∣ m → m % 8 ≠ 7 →
    (reducedForms (if m % 8 = 3 then m else 4 * m)).ncard ≤
      (if m % 8 = 3 then 2 else 4) * n → (n, m) ∈ exceptions

theorem main : H1 → H2 → OMA.R_oeis_a095811_R1.H2 := by
  intro hgauss hcensus n hn hn30 m hm
  obtain ⟨hfour, hr⟩ := hm
  by_contra! hlarge
  have lower : ∀ i : Fin 30, 3 ≤ vals.getD i.val 0 := by decide
  have hmin := lower ⟨n - 1, by omega⟩
  change 3 ≤ vals.getD (n - 1) 0 at hmin
  have hseven := residue_ne_seven (m := m) (by omega)
  have hg := hgauss m (by omega) hfour hseven
  have horbit := signed_le m
  rw [hr] at horbit
  apply exceptions_exclude (hcensus n m hn hn30 hlarge hfour hseven ?_) hr
  by_cases h : m % 8 = 3 <;> simp only [h, if_true, if_false] at hg ⊢ <;> omega

end OMA.R_oeis_a095811_R1_H2_R1

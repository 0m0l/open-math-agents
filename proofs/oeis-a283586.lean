import OMAStatements.S_oeis_a283586

namespace OMA.S_oeis_a283586.Proof

open OMA.S_oeis_a283586

-- Fast rule for Wolfram code 654 (binary 1010001110):
-- s = 0 -> c, s = 1 -> true, s = 2 -> false, s = 3 -> c, s = 4 -> c.
private def p (c : Bool) (s : ℕ) : Bool :=
  match s with
  | 1 => true
  | 2 => false
  | _ => c

private lemma a9 (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

private lemma f1 (c : Bool) (s : ℕ) (hs : s ≤ 4) :
    (654 : ℕ).testBit (c.toNat + 2 * s) = p c s := by
  cases c <;> interval_cases s <;> rfl

private lemma l (t : ℕ) (i j : ℤ) :
    cell 654 (t + 1) i j =
      p (cell 654 t i j)
        ((cell 654 t (i + 1) j).toNat + (cell 654 t (i - 1) j).toNat +
         (cell 654 t i (j + 1)).toNat + (cell 654 t i (j - 1)).toNat) := by
  change (654 : ℕ).testBit _ = _
  apply f1
  have b1 := a9 (cell 654 t (i + 1) j)
  have b2 := a9 (cell 654 t (i - 1) j)
  have b3 := a9 (cell 654 t i (j + 1))
  have b4 := a9 (cell 654 t i (j - 1))
  omega

private lemma g1 (c : Bool) (s : ℕ) :
    p (p c s) s = p c s := by
  rcases s with _ | _ | _ | s' <;> rfl

private lemma b6 (s : ℕ) (hs : s ≠ 1) :
    p false s = false := by
  rcases s with _ | _ | _ | s'
  · rfl
  · omega
  · rfl
  · rfl

private lemma c8 (s : ℕ) (hs : s ≠ 2) :
    p true s = true := by
  rcases s with _ | _ | _ | s'
  · rfl
  · rfl
  · omega
  · rfl

private lemma d0 (t : ℕ) : ∀ i j : ℤ, cell 654 t (-i) j = cell 654 t i j := by
  induction t with
  | zero =>
    intro i j
    simp [cell]
  | succ t ih =>
    intro i j
    simp only [l]
    have h1 : -i + 1 = -(i - 1) := by ring
    have h2 : -i - 1 = -(i + 1) := by ring
    rw [ih i j, h1, ih (i - 1) j, h2, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma d9 (t : ℕ) : ∀ i j : ℤ, cell 654 t i (-j) = cell 654 t i j := by
  induction t with
  | zero =>
    intro i j
    simp [cell]
  | succ t ih =>
    intro i j
    simp only [l]
    have h1 : -j + 1 = -(j - 1) := by ring
    have h2 : -j - 1 = -(j + 1) := by ring
    rw [ih i j, ih (i + 1) j, ih (i - 1) j, h1, ih i (j - 1), h2, ih i (j + 1)]
    congr 1
    omega

private lemma a3 (t : ℕ) :
    ∀ i j : ℤ, t < i.natAbs + j.natAbs → cell 654 t i j = false := by
  induction t with
  | zero =>
    intro i j h
    have hne : ¬ (i = 0 ∧ j = 0) := by omega
    simp [cell, hne]
  | succ t ih =>
    intro i j h
    rw [l,
      ih i j (by omega),
      ih (i + 1) j (by omega),
      ih (i - 1) j (by omega),
      ih i (j + 1) (by omega),
      ih i (j - 1) (by omega)]
    rfl

private lemma b5 (t : ℕ) :
    ∀ i j : ℤ, (i + j - (t : ℤ)) % 2 = 0 → cell 654 (t + 1) i j = cell 654 t i j := by
  induction t with
  | zero =>
    intro i j h
    have h1 : cell 654 0 (i + 1) j = false := by simp [cell]; omega
    have h2 : cell 654 0 (i - 1) j = false := by simp [cell]; omega
    have h3 : cell 654 0 i (j + 1) = false := by simp [cell]; omega
    have h4 : cell 654 0 i (j - 1) = false := by simp [cell]; omega
    rw [l, h1, h2, h3, h4]
    rfl
  | succ t ih =>
    intro i j h
    have h1 : cell 654 (t + 1) (i + 1) j = cell 654 t (i + 1) j := ih (i + 1) j (by omega)
    have h2 : cell 654 (t + 1) (i - 1) j = cell 654 t (i - 1) j := ih (i - 1) j (by omega)
    have h3 : cell 654 (t + 1) i (j + 1) = cell 654 t i (j + 1) := ih i (j + 1) (by omega)
    have h4 : cell 654 (t + 1) i (j - 1) = cell 654 t i (j - 1) := ih i (j - 1) (by omega)
    rw [l (t + 1), h1, h2, h3, h4, l t]
    exact g1 _ _

-- Global theorem: every (odd, odd) cell is always false, and its neighbor sum is never 1.
private lemma g4 : ∀ e1 e2 e3 e4 a b c d : Bool,
    e1.toNat + e2.toNat + e3.toNat + e4.toNat ≠ 1 →
    (p e1 (a.toNat + b.toNat)).toNat +
    (p e2 (b.toNat + c.toNat)).toNat +
    (p e3 (c.toNat + d.toNat)).toNat +
    (p e4 (d.toNat + a.toNat)).toNat ≠ 1 := by decide

private lemma i2 (t : ℕ) :
    ∀ i j : ℤ, i % 2 = 1 → j % 2 = 1 →
      cell 654 t i j = false ∧
      (cell 654 t (i + 1) j).toNat + (cell 654 t (i - 1) j).toNat +
      (cell 654 t i (j + 1)).toNat + (cell 654 t i (j - 1)).toNat ≠ 1 := by
  induction t with
  | zero =>
    intro i j hi hj
    have h0 : cell 654 0 i j = false := by simp [cell]; omega
    have h1 : cell 654 0 (i + 1) j = false := by simp [cell]; omega
    have h2 : cell 654 0 (i - 1) j = false := by simp [cell]; omega
    have h3 : cell 654 0 i (j + 1) = false := by simp [cell]; omega
    have h4 : cell 654 0 i (j - 1) = false := by simp [cell]; omega
    rw [h0, h1, h2, h3, h4]
    exact ⟨rfl, by decide⟩
  | succ t ih =>
    intro i j hi hj
    obtain ⟨hc, hs⟩ := ih i j hi hj
    by_cases ht : t % 2 = 0
    · refine ⟨?_, ?_⟩
      · rw [b5 t i j (by omega), hc]
      · -- Rewrite the four neighbors at t + 1 using l and odd-odd = false at t
        have h_i2j : cell 654 t (i + 1 + 1) j = false := (ih (i + 1 + 1) j (by omega) hj).1
        have h_im2j : cell 654 t (i - 1 - 1) j = false := (ih (i - 1 - 1) j (by omega) hj).1
        have h_ij2 : cell 654 t i (j + 1 + 1) = false := (ih i (j + 1 + 1) hi (by omega)).1
        have h_ijm2 : cell 654 t i (j - 1 - 1) = false := (ih i (j - 1 - 1) hi (by omega)).1
        have h_p1m1 : i + 1 - 1 = i := by ring
        have h_m1p1 : i - 1 + 1 = i := by ring
        have h_jp1m1 : j + 1 - 1 = j := by ring
        have h_jm1p1 : j - 1 + 1 = j := by ring
        have hn1 : cell 654 (t + 1) (i + 1) j =
            p (cell 654 t (i + 1) j)
              ((cell 654 t (i + 1) (j - 1)).toNat + (cell 654 t (i + 1) (j + 1)).toNat) := by
          rw [l, h_i2j, h_p1m1, hc]
          congr 1; simp; omega
        have hn2 : cell 654 (t + 1) i (j + 1) =
            p (cell 654 t i (j + 1))
              ((cell 654 t (i + 1) (j + 1)).toNat + (cell 654 t (i - 1) (j + 1)).toNat) := by
          rw [l, h_ij2, h_jp1m1, hc]
          congr 1
        have hn3 : cell 654 (t + 1) (i - 1) j =
            p (cell 654 t (i - 1) j)
              ((cell 654 t (i - 1) (j + 1)).toNat + (cell 654 t (i - 1) (j - 1)).toNat) := by
          rw [l, h_m1p1, h_im2j, hc]
          congr 1; simp
        have hn4 : cell 654 (t + 1) i (j - 1) =
            p (cell 654 t i (j - 1))
              ((cell 654 t (i - 1) (j - 1)).toNat + (cell 654 t (i + 1) (j - 1)).toNat) := by
          rw [l, h_jm1p1, h_ijm2, hc]
          congr 1; simp; omega
        rw [hn1, hn2, hn3, hn4]
        have hs' :
            (cell 654 t (i + 1) j).toNat + (cell 654 t i (j + 1)).toNat +
            (cell 654 t (i - 1) j).toNat + (cell 654 t i (j - 1)).toNat ≠ 1 := by omega
        have hstep := g4
          (cell 654 t (i + 1) j) (cell 654 t i (j + 1))
          (cell 654 t (i - 1) j) (cell 654 t i (j - 1))
          (cell 654 t (i + 1) (j - 1)) (cell 654 t (i + 1) (j + 1))
          (cell 654 t (i - 1) (j + 1)) (cell 654 t (i - 1) (j - 1)) hs'
        omega
    · refine ⟨?_, ?_⟩
      · rw [l, hc]
        exact b6 _ hs
      · rw [b5 t (i + 1) j (by omega),
            b5 t (i - 1) j (by omega),
            b5 t i (j + 1) (by omega),
            b5 t i (j - 1) (by omega)]
        exact hs

private lemma q (t : ℕ) (i j : ℤ) (hi : i % 2 = 1) (hj : j % 2 = 1) :
    cell 654 t i j = false :=
  (i2 t i j hi hj).1

-- Outer two diagonals (Pascal mod 2)
private lemma d1 (t : ℕ) :
    ∀ x y : ℕ, x + y = t → cell 654 t (x : ℤ) (y : ℤ) = decide (Nat.choose t y % 2 = 1) := by
  induction t with
  | zero =>
    intro x y h
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy; rfl
  | succ t ih =>
    intro x y h
    rw [l]
    have hc : cell 654 t (x : ℤ) (y : ℤ) = false := a3 t _ _ (by omega)
    have hr : cell 654 t ((x : ℤ) + 1) (y : ℤ) = false := a3 t _ _ (by omega)
    have hu : cell 654 t (x : ℤ) ((y : ℤ) + 1) = false := a3 t _ _ (by omega)
    rw [hc, hr, hu]
    cases x with
    | zero =>
      have hy : y = t + 1 := by omega
      subst y
      simp only [Nat.cast_zero]
      have hl : cell 654 t ((0 : ℤ) - 1) ((t + 1 : ℕ) : ℤ) = false := a3 t _ _ (by omega)
      have hd : cell 654 t (0 : ℤ) (((t + 1 : ℕ) : ℤ) - 1) = true := by
        have hsub : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
        rw [hsub]
        have h0 := ih 0 t (by omega)
        simpa [Nat.choose_self] using h0
      rw [hl, hd]
      simp [p, Nat.choose_self]
    | succ x' =>
      cases y with
      | zero =>
        have hx : x' = t := by omega
        subst x'
        simp only [Nat.cast_zero]
        have hd : cell 654 t ((t + 1 : ℕ) : ℤ) ((0 : ℤ) - 1) = false := a3 t _ _ (by omega)
        have hl : cell 654 t (((t + 1 : ℕ) : ℤ) - 1) (0 : ℤ) = true := by
          have hsub : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
          rw [hsub]
          have h0 := ih t 0 (by omega)
          simpa [Nat.choose_zero_right] using h0
        rw [hl, hd]
        simp [p, Nat.choose_zero_right]
      | succ y' =>
        have hl : cell 654 t (((x' + 1 : ℕ) : ℤ) - 1) ((y' + 1 : ℕ) : ℤ) =
            decide (Nat.choose t (y' + 1) % 2 = 1) := by
          have hsub : ((x' + 1 : ℕ) : ℤ) - 1 = (x' : ℤ) := by omega
          rw [hsub]; exact ih x' (y' + 1) (by omega)
        have hd : cell 654 t ((x' + 1 : ℕ) : ℤ) (((y' + 1 : ℕ) : ℤ) - 1) =
            decide (Nat.choose t y' % 2 = 1) := by
          have hsub : ((y' + 1 : ℕ) : ℤ) - 1 = (y' : ℤ) := by omega
          rw [hsub]; exact ih (x' + 1) y' (by omega)
        rw [hl, hd, Nat.choose_succ_succ]
        have ha : Nat.choose t y' % 2 = 0 ∨ Nat.choose t y' % 2 = 1 := by omega
        have hb : Nat.choose t (y' + 1) % 2 = 0 ∨ Nat.choose t (y' + 1) % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          simp [ha, hb, Nat.add_mod, p]

private lemma j0 (t x y : ℕ) (h : x + y + 1 = t) :
    cell 654 t (x : ℤ) (y : ℤ) = decide (Nat.choose (t - 1) y % 2 = 1) := by
  cases t with
  | zero => omega
  | succ t' =>
    rw [b5 t' (x : ℤ) (y : ℤ) (by omega)]
    exact d1 t' x y (by omega)

private lemma g5 (n : ℕ) :
    Nat.choose n 2 % 2 = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.add_mod, ih, Nat.choose_one_right]
    split_ifs <;> omega

private lemma g6 (n : ℕ) :
    Nat.choose n 3 % 2 = if n % 4 = 3 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.add_mod, ih, g5]
    split_ifs <;> omega

private lemma e0 (n : ℕ) :
    Nat.choose n 4 % 2 = if 4 ≤ n % 8 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.add_mod, ih, g6]
    split_ifs <;> omega

private lemma d4 (n : ℕ) :
    Nat.choose n 5 % 2 = if n % 8 = 5 ∨ n % 8 = 7 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.add_mod, ih, e0]
    split_ifs <;> omega

private lemma g7 (n : ℕ) :
    Nat.choose n 6 % 2 = if n % 8 = 6 ∨ n % 8 = 7 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.add_mod, ih, d4]
    split_ifs <;> omega

private lemma c6 (t x : ℕ) (h : x + 4 = t) :
    cell 654 t (x : ℤ) 4 = decide (4 ≤ t % 8) := by
  have hc := d1 t x 4 h
  simp only [Nat.cast_ofNat] at hc
  rw [hc, e0]
  by_cases hr : 4 ≤ t % 8 <;> simp [hr]

private lemma e5 (t x : ℕ) (h : x + 5 = t) :
    cell 654 t (x : ℤ) 5 = decide (t % 8 = 5 ∨ t % 8 = 7) := by
  have hc := d1 t x 5 h
  simp only [Nat.cast_ofNat] at hc
  rw [hc, d4]
  by_cases hr : t % 8 = 5 ∨ t % 8 = 7 <;> simp [hr]

private lemma e6 (t x : ℕ) (h : x + 6 = t) :
    cell 654 t (x : ℤ) 5 = decide (t % 8 = 6 ∨ t % 8 = 0) := by
  have hc := j0 t x 5 (by omega)
  simp only [Nat.cast_ofNat] at hc
  rw [hc, d4]
  have hiff : ((t - 1) % 8 = 5 ∨ (t - 1) % 8 = 7) ↔ (t % 8 = 6 ∨ t % 8 = 0) := by omega
  by_cases hr : t % 8 = 6 ∨ t % 8 = 0
  · have h1 := hiff.mpr hr; simp [hr, h1]
  · have h1 : ¬ ((t - 1) % 8 = 5 ∨ (t - 1) % 8 = 7) := fun c => hr (hiff.mp c)
    simp [hr, h1]

private lemma d5 (t x : ℕ) (h : x + 6 = t) :
    cell 654 t (x : ℤ) 6 = decide (t % 8 = 6 ∨ t % 8 = 7) := by
  have hc := d1 t x 6 h
  simp only [Nat.cast_ofNat] at hc
  rw [hc, g7]
  by_cases hr : t % 8 = 6 ∨ t % 8 = 7 <;> simp [hr]

-- Pure Nat/Bool lookup table for t = 0..8
private def a5 : ℕ → ℕ → ℕ → Bool
  | 0, 0, x => x == 0
  | 1, 0, x => x == 0 || x == 1
  | 1, 1, x => x == 0
  | 2, 0, x => x == 0 || x == 1 || x == 2
  | 2, 1, x => x == 0
  | 2, 2, x => x == 0
  | 3, 0, x => x == 0 || x == 2 || x == 3
  | 3, 1, x => x == 2
  | 3, 2, x => x == 0 || x == 1
  | 3, 3, x => x == 0
  | 4, 0, x => x == 0 || x == 2 || x == 3 || x == 4
  | 4, 1, x => x == 2
  | 4, 2, x => x == 0 || x == 1
  | 4, 3, x => x == 0
  | 4, 4, x => x == 0
  | 5, 0, x => x == 0 || x == 2 || x == 4 || x == 5
  | 5, 1, x => x == 2 || x == 4
  | 5, 2, x => x == 0 || x == 1
  | 5, 4, x => x == 0 || x == 1
  | 5, 5, x => x == 0
  | 6, 0, x => x == 0 || x == 4 || x == 5 || x == 6
  | 6, 1, x => x == 2 || x == 4
  | 6, 2, x => x == 1 || x == 4
  | 6, 4, x => x == 0 || x == 1 || x == 2
  | 6, 5, x => x == 0
  | 6, 6, x => x == 0
  | 7, 0, x => x == 0 || x == 1 || x == 3 || x == 4 || x == 6 || x == 7
  | 7, 1, x => x == 0 || x == 2 || x == 6
  | 7, 2, x => x == 1 || x == 3 || x == 4 || x == 5
  | 7, 3, x => x == 0 || x == 2 || x == 4
  | 7, 4, x => x == 0 || x == 2 || x == 3
  | 7, 5, x => x == 2
  | 7, 6, x => x == 0 || x == 1
  | 7, 7, x => x == 0
  | 8, 0, x => x == 0 || x == 1 || x == 3 || x == 4 || x == 6 || x == 7 || x == 8
  | 8, 1, x => x == 0 || x == 2 || x == 6
  | 8, 2, x => x == 1 || x == 3 || x == 4 || x == 5
  | 8, 3, x => x == 0 || x == 2 || x == 4
  | 8, 4, x => x == 0 || x == 2 || x == 3
  | 8, 5, x => x == 2
  | 8, 6, x => x == 0 || x == 1
  | 8, 7, x => x == 0
  | 8, 8, x => x == 0
  | _, _, _ => false

private def d8 (t : ℕ) (i j : ℤ) : Bool :=
  a5 t j.natAbs i.natAbs

private def c9 (n : ℕ) : ℕ :=
  if n = 0 then 1 else n - 1

private lemma g2 (n : ℕ) : ((n : ℤ) - 1).natAbs = c9 n := by
  cases n <;> simp [c9]

private lemma k6 (t y x : ℕ) (ht : t ≤ 8) (h : t < x + y) : a5 t y x = false := by
  by_cases hy : y ≤ 8
  · interval_cases t <;> interval_cases y <;> simp [a5] <;> omega
  · rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | y'
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · interval_cases t <;> rfl

private lemma c0 (t : ℕ) (ht : t ≤ 8) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    d8 t i j = false :=
  k6 t j.natAbs i.natAbs ht h

private def a8 (t x y : ℕ) : Bool :=
  p (a5 t y x)
    ((a5 t y (x + 1)).toNat + (a5 t y (c9 x)).toNat +
     (a5 t (y + 1) x).toNat + (a5 t (c9 y) x).toNat) ==
  a5 (t + 1) y x

private lemma j1 : ∀ x : Fin 2, ∀ y : Fin 2, a8 0 x.1 y.1 = true := by decide
private lemma j2 : ∀ x : Fin 3, ∀ y : Fin 3, a8 1 x.1 y.1 = true := by decide
private lemma j3 : ∀ x : Fin 4, ∀ y : Fin 4, a8 2 x.1 y.1 = true := by decide
private lemma j4 : ∀ x : Fin 5, ∀ y : Fin 5, a8 3 x.1 y.1 = true := by decide
private lemma j5 : ∀ x : Fin 6, ∀ y : Fin 6, a8 4 x.1 y.1 = true := by decide
private lemma j6 : ∀ x : Fin 7, ∀ y : Fin 7, a8 5 x.1 y.1 = true := by decide
private lemma j7 : ∀ x : Fin 8, ∀ y : Fin 8, a8 6 x.1 y.1 = true := by decide
private lemma j8 : ∀ x : Fin 9, ∀ y : Fin 9, a8 7 x.1 y.1 = true := by decide

private lemma i3 (t x y : ℕ) (ht : t < 8) (hx : x ≤ t + 1) (hy : y ≤ t + 1) :
    p (a5 t y x)
      ((a5 t y (x + 1)).toNat + (a5 t y (c9 x)).toNat +
       (a5 t (y + 1) x).toNat + (a5 t (c9 y) x).toNat) =
    a5 (t + 1) y x := by
  have hchk : a8 t x y = true := by
    interval_cases t
    · exact j1 ⟨x, by omega⟩ ⟨y, by omega⟩
    · exact j2 ⟨x, by omega⟩ ⟨y, by omega⟩
    · exact j3 ⟨x, by omega⟩ ⟨y, by omega⟩
    · exact j4 ⟨x, by omega⟩ ⟨y, by omega⟩
    · exact j5 ⟨x, by omega⟩ ⟨y, by omega⟩
    · exact j6 ⟨x, by omega⟩ ⟨y, by omega⟩
    · exact j7 ⟨x, by omega⟩ ⟨y, by omega⟩
    · exact j8 ⟨x, by omega⟩ ⟨y, by omega⟩
  simpa [a8] using hchk

private lemma f2 (t : ℕ) (i j : ℤ) : d8 t (-i) j = d8 t i j := by
  simp [d8]

private lemma f3 (t : ℕ) (i j : ℤ) : d8 t i (-j) = d8 t i j := by
  simp [d8]

private lemma w (t : ℕ) (ht : t ≤ 8) :
    ∀ i j : ℤ, cell 654 t i j = d8 t i j := by
  induction t with
  | zero =>
    intro i j
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; rfl
    · have hout : 0 < i.natAbs + j.natAbs := by omega
      rw [a3 0 i j hout, c0 0 (by omega) i j hout]
  | succ t ih =>
    intro i j
    have ih' := ih (by omega)
    by_cases hout : t + 1 < i.natAbs + j.natAbs
    · rw [a3 (t + 1) i j hout, c0 (t + 1) ht i j hout]
    · have hle : i.natAbs + j.natAbs ≤ t + 1 := by omega
      have hsub : ∀ i' j' : ℤ, 0 ≤ i' → 0 ≤ j' → i'.natAbs + j'.natAbs ≤ t + 1 →
          cell 654 (t + 1) i' j' = d8 (t + 1) i' j' := by
        intro i' j' hi hj hle'
        have hi_eq : (i'.natAbs : ℤ) = i' := Int.natAbs_of_nonneg hi
        have hj_eq : (j'.natAbs : ℤ) = j' := Int.natAbs_of_nonneg hj
        rw [← hi_eq, ← hj_eq, l, ih', ih', ih', ih', ih']
        unfold d8
        simp only [Int.natAbs_natCast, g2,
          show ((i'.natAbs : ℤ) + 1).natAbs = i'.natAbs + 1 by omega,
          show ((j'.natAbs : ℤ) + 1).natAbs = j'.natAbs + 1 by omega]
        exact i3 t i'.natAbs j'.natAbs (by omega) (by omega) (by omega)
      by_cases hi : 0 ≤ i
      · by_cases hj : 0 ≤ j
        · exact hsub i j hi hj hle
        · rw [← d9, ← f3]
          exact hsub i (-j) hi (by omega) (by simpa using hle)
      · by_cases hj : 0 ≤ j
        · rw [← d0, ← f2]
          exact hsub (-i) j (by omega) hj (by simpa using hle)
        · rw [← d0, ← d9, ← f2, ← f3]
          exact hsub (-i) (-j) (by omega) (by omega) (by simpa using hle)

-- Periodic interior and frontier patterns for y = 0..3 and y = 4
private def o (j x : ℕ) : Bool :=
  match j with
  | 0 => decide (x % 2 = 1 ∨ x % 8 = 0)
  | 1 => decide (x % 2 = 0)
  | 2 => decide (x % 2 = 1 ∨ x % 8 = 4)
  | _ => decide (x % 2 = 0)

private lemma v (j x : ℕ) : o j x = o j (x % 8) := by
  unfold o
  have h2 : x % 2 = (x % 8) % 2 := by omega
  have h8 : (x % 8) % 8 = x % 8 := by omega
  cases j with
  | zero => simp only [h2, h8]
  | succ j => cases j with
    | zero => simp only [h2]
    | succ j => cases j with
      | zero => simp only [h2, h8]
      | succ j => simp only [h2]

private def a6 : ℕ → ℕ → ℕ → Bool
  | 0, 0, rx => rx == 0 || rx == 1 || rx == 3 || rx == 4 || rx == 6 || rx == 7 || rx == 8
  | 0, 1, rx => rx == 0 || rx == 1 || rx == 3 || rx == 4 || rx == 6 || rx == 8 || rx == 9
  | 0, 2, rx => rx == 0 || rx == 1 || rx == 3 || rx == 4 || rx == 8 || rx == 9 || rx == 10
  | 0, 3, rx => rx == 0 || rx == 1 || rx == 3 || rx == 4 || rx == 5 || rx == 7 || rx == 8 || rx == 10 || rx == 11
  | 0, 4, rx => rx == 0 || rx == 1 || rx == 3 || rx == 5 || rx == 7 || rx == 8 || rx == 10 || rx == 11 || rx == 12
  | 0, 5, rx => rx == 0 || rx == 1 || rx == 3 || rx == 5 || rx == 7 || rx == 8 || rx == 10 || rx == 12 || rx == 13
  | 0, 6, rx => rx == 0 || rx == 1 || rx == 3 || rx == 5 || rx == 7 || rx == 8 || rx == 12 || rx == 13 || rx == 14
  | 0, 7, rx => rx == 0 || rx == 1 || rx == 3 || rx == 5 || rx == 7 || rx == 8 || rx == 9 || rx == 11 || rx == 12 || rx == 14 || rx == 15
  | 1, 0, rx => rx == 0 || rx == 2 || rx == 6
  | 1, 1, rx => rx == 0 || rx == 2 || rx == 6 || rx == 8
  | 1, 2, rx => rx == 0 || rx == 2 || rx == 6 || rx == 8
  | 1, 3, rx => rx == 0 || rx == 2 || rx == 6 || rx == 10
  | 1, 4, rx => rx == 0 || rx == 2 || rx == 6 || rx == 10
  | 1, 5, rx => rx == 0 || rx == 2 || rx == 4 || rx == 6 || rx == 10 || rx == 12
  | 1, 6, rx => rx == 0 || rx == 2 || rx == 4 || rx == 6 || rx == 10 || rx == 12
  | 1, 7, rx => rx == 0 || rx == 2 || rx == 4 || rx == 6 || rx == 8 || rx == 10 || rx == 14
  | 2, 0, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5
  | 2, 1, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5
  | 2, 2, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5 || rx == 8
  | 2, 3, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5 || rx == 7 || rx == 8 || rx == 9
  | 2, 4, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5 || rx == 7 || rx == 8 || rx == 9
  | 2, 5, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5 || rx == 7 || rx == 8 || rx == 9
  | 2, 6, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5 || rx == 7 || rx == 9 || rx == 12
  | 2, 7, rx => rx == 1 || rx == 3 || rx == 4 || rx == 5 || rx == 7 || rx == 9 || rx == 11 || rx == 12 || rx == 13
  | 3, 0, rx => rx == 0 || rx == 2 || rx == 4
  | 3, 1, rx => rx == 0 || rx == 2 || rx == 4
  | 3, 2, rx => rx == 0 || rx == 2 || rx == 4
  | 3, 3, rx => rx == 0 || rx == 2 || rx == 4 || rx == 8
  | 3, 4, rx => rx == 0 || rx == 2 || rx == 4 || rx == 8
  | 3, 5, rx => rx == 0 || rx == 2 || rx == 4
  | 3, 6, rx => rx == 0 || rx == 2 || rx == 4
  | 3, 7, rx => rx == 0 || rx == 2 || rx == 4 || rx == 6 || rx == 8 || rx == 10 || rx == 12
  | _, _, _ => false

private def c7 (r rx : ℕ) : Bool :=
  match r with
  | 4 => rx == 8
  | 5 => rx == 7 || rx == 8 || rx == 9
  | 6 => rx == 6 || rx == 7 || rx == 8 || rx == 9 || rx == 10
  | 7 => rx == 8 || rx == 10 || rx == 11
  | _ => false

private def e9 (r rx : ℕ) (u : Bool) : Bool :=
  if rx = 2 ∨ rx = 3 then true
  else if rx = 4 then false
  else if r ≤ 6 ∧ 4 ≤ rx then c7 r rx
  else if r = 7 ∧ 8 ≤ rx then c7 7 rx
  else u

private def f9 (r rx : ℕ) (u : Bool) : Bool :=
  if rx % 2 = 1 then false
  else if 8 + r < rx + 5 then false
  else if rx + 5 = 8 + r then decide (r = 5 ∨ r = 7)
  else if rx + 5 = 7 + r then decide (r = 0 ∨ r = 6)
  else if r = 5 ∧ rx = 6 then false
  else u

private def e (t : ℕ) : ℕ := 8 * (t / 8 - 1)

private def g (j t x : ℕ) : Bool :=
  if x < e t then o j x else a6 j (t % 8) (x - e t)

private def a7 (j r rx : ℕ) : Bool :=
  match rx with
  | 0 => o j 7
  | rx' + 1 => a6 j r rx'

private def a4 (j r rx : ℕ) : Bool :=
  if r < 7 then a6 j (r + 1) rx
  else if rx < 8 then o j rx
  else a6 j 0 (rx - 8)

private lemma i4 : ∀ j : Fin 4, ∀ r : Fin 8, a6 j.1 r.1 0 = o j.1 0 := by decide
private lemma i6 : ∀ j : Fin 4, ∀ r : Fin 8, a6 j.1 r.1 1 = o j.1 7 := by decide
private lemma e8 : ∀ j : Fin 4, o j.1 1 = o j.1 7 := by decide

private lemma d2 (j r rx : ℕ) (hj : j < 4) (hr : r < 8) (h : r + 8 < rx) :
    a6 j r rx = false := by
  by_cases h16 : rx < 16
  · have h' : ∀ a : Fin 4, ∀ b : Fin 8, ∀ c : Fin 16, b.1 + 8 < c.1 → a6 a.1 b.1 c.1 = false := by decide
    exact h' ⟨j, hj⟩ ⟨r, hr⟩ ⟨rx, h16⟩ h
  · interval_cases j <;> interval_cases r <;> simp [a6] <;> omega

private lemma k7 (r rx : ℕ) (hr : r < 8) (h : r + 4 < rx) :
    c7 r rx = false := by
  interval_cases r <;> simp [c7] <;> omega

-- Finite transition checks proved by decide
private lemma g8 : ∀ j : Fin 4, ∀ m : Fin 8, ∀ u : Bool,
    p (o j.1 m.1)
      ((o j.1 ((m.1 + 1) % 8)).toNat +
       (o j.1 ((m.1 + 7) % 8)).toNat +
       (if j.1 < 3 then o (j.1 + 1) m.1 else if m.1 = 4 then false else u).toNat +
       (if j.1 = 0 then o 1 m.1 else o (j.1 - 1) m.1).toNat) =
    o j.1 m.1 := by decide

private lemma g9 : ∀ j : Fin 4, ∀ r : Fin 8, ∀ rx : Fin 17, ∀ u : Bool,
    p (a7 j.1 r.1 (rx.1 + 1))
      ((a7 j.1 r.1 (rx.1 + 2)).toNat +
       (a7 j.1 r.1 rx.1).toNat +
       (if j.1 < 3 then a7 (j.1 + 1) r.1 (rx.1 + 1) else e9 r.1 rx.1 u).toNat +
       (if j.1 = 0 then a7 1 r.1 (rx.1 + 1) else a7 (j.1 - 1) r.1 (rx.1 + 1)).toNat) =
    a4 j.1 r.1 rx.1 := by decide

private lemma i7 : ∀ r : Fin 7, ∀ rx : Fin 13, ∀ u : Bool,
    (r.1 ≤ 5 → 4 ≤ rx.1) →
    (r.1 = 6 → 8 ≤ rx.1) →
    rx.1 ≤ r.1 + 5 →
    p (c7 r.1 rx.1)
      ((c7 r.1 (rx.1 + 1)).toNat +
       (if rx.1 = 4 then true else c7 r.1 (rx.1 - 1)).toNat +
       (f9 r.1 rx.1 u).toNat +
       (a6 3 r.1 rx.1).toNat) =
    c7 (r.1 + 1) rx.1 := by decide

private lemma h5 : ∀ r : Fin 8, ∀ rx : Fin 16,
    rx.1 % 8 = 2 → rx.1 + 5 ≤ 8 + r.1 → a6 3 r.1 rx.1 = true := by decide

private lemma i0 : ∀ r : Fin 8, ∀ rx : Fin 16,
    rx.1 % 8 = 4 → rx.1 + 4 ≤ 8 + r.1 → a6 3 r.1 rx.1 = true := by decide

private structure e7 (t : ℕ) : Prop where
  y0 : ∀ x : ℕ, cell 654 t (x : ℤ) 0 = g 0 t x
  y1 : ∀ x : ℕ, cell 654 t (x : ℤ) 1 = g 1 t x
  y2 : ∀ x : ℕ, cell 654 t (x : ℤ) 2 = g 2 t x
  y3 : ∀ x : ℕ, cell 654 t (x : ℤ) 3 = g 3 t x
  b61 : ∀ x : ℕ, x % 8 = 1 → x + 6 ≤ t → cell 654 t (x : ℤ) 6 = true
  b62 : ∀ x : ℕ, x % 8 = 2 → cell 654 t (x : ℤ) 6 = false
  b52 : ∀ x : ℕ, x % 8 = 2 → x + 5 ≤ t → cell 654 t (x : ℤ) 5 = true
  b42 : ∀ x : ℕ, x % 8 = 2 → x + 4 ≤ t → cell 654 t (x : ℤ) 4 = true
  b43 : ∀ x : ℕ, x % 8 = 3 → x + 4 ≤ t → cell 654 t (x : ℤ) 4 = true
  b44 : ∀ x : ℕ, x % 8 = 4 → cell 654 t (x : ℤ) 4 = false
  f4 : ∀ rx : ℕ, (t % 8 ≤ 6 → 4 ≤ rx) → (t % 8 = 7 → 8 ≤ rx) →
        cell 654 t ((e t + rx : ℕ) : ℤ) 4 = c7 (t % 8) rx
  f5 : t % 8 = 5 → cell 654 t ((e t + 6 : ℕ) : ℤ) 5 = false

private lemma k8 : e7 8 where
  y0 x := by
    rw [w 8 (by omega)]
    by_cases hx : x < 9
    · interval_cases x <;> rfl
    · rw [c0 8 (by omega) _ _ (by omega)]
      simp only [g, e]
      exact (d2 0 0 x (by omega) (by omega) (by omega)).symm
  y1 x := by
    rw [w 8 (by omega)]
    by_cases hx : x < 9
    · interval_cases x <;> rfl
    · rw [c0 8 (by omega) _ _ (by omega)]
      simp only [g, e]
      exact (d2 1 0 x (by omega) (by omega) (by omega)).symm
  y2 x := by
    rw [w 8 (by omega)]
    by_cases hx : x < 9
    · interval_cases x <;> rfl
    · rw [c0 8 (by omega) _ _ (by omega)]
      simp only [g, e]
      exact (d2 2 0 x (by omega) (by omega) (by omega)).symm
  y3 x := by
    rw [w 8 (by omega)]
    by_cases hx : x < 9
    · interval_cases x <;> rfl
    · rw [c0 8 (by omega) _ _ (by omega)]
      simp only [g, e]
      exact (d2 3 0 x (by omega) (by omega) (by omega)).symm
  b61 x hm hle := by
    have hx : x = 1 := by omega
    subst hx; rw [w 8 (by omega)]; rfl
  b62 x hm := by
    rw [w 8 (by omega)]
    by_cases hx : x ≤ 2
    · have hx2 : x = 2 := by omega
      subst hx2; rfl
    · exact c0 8 (by omega) _ _ (by omega)
  b52 x hm hle := by
    have hx : x = 2 := by omega
    subst hx; rw [w 8 (by omega)]; rfl
  b42 x hm hle := by
    have hx : x = 2 := by omega
    subst hx; rw [w 8 (by omega)]; rfl
  b43 x hm hle := by
    have hx : x = 3 := by omega
    subst hx; rw [w 8 (by omega)]; rfl
  b44 x hm := by
    rw [w 8 (by omega)]
    by_cases hx : x ≤ 4
    · have hx4 : x = 4 := by omega
      subst hx4; rfl
    · exact c0 8 (by omega) _ _ (by omega)
  f4 rx h1 _ := by
    have h4 : 4 ≤ rx := h1 (by omega)
    have hbase : e 8 = 0 := rfl
    rw [hbase, Nat.zero_add, w 8 (by omega)]
    by_cases hrx : rx = 4
    · subst hrx; rfl
    · rw [c0 8 (by omega) _ _ (by omega)]; rfl
  f5 h := by omega

private lemma b7 (x : ℕ) : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
private lemma b8 (x : ℕ) (hx : 1 ≤ x) : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega

private lemma f6 (t x : ℕ) :
    cell 654 t (x : ℤ) ((0 : ℤ) - 1) = cell 654 t (x : ℤ) 1 := by
  have : (0 : ℤ) - 1 = -(1 : ℤ) := by norm_num
  rw [this, d9]

private lemma b9 (t : ℕ) (h : e7 t) (j : ℕ) (hj : j < 4) (x : ℕ) :
    cell 654 t (x : ℤ) (j : ℤ) = g j t x := by
  interval_cases j
  · exact h.y0 x
  · exact h.y1 x
  · exact h.y2 x
  · exact h.y3 x

private lemma f0 (j t x : ℕ) (hj : j < 4) (hx : x < e t) :
    g j t (x + 1) = o j ((x % 8 + 1) % 8) := by
  unfold g
  by_cases h1 : x + 1 < e t
  · rw [if_pos h1, v]
    have hm : (x + 1) % 8 = (x % 8 + 1) % 8 := by omega
    rw [hm]
  · rw [if_neg h1]
    have heq : x + 1 = e t := by omega
    have hsub : x + 1 - e t = 0 := by omega
    have hm : (x % 8 + 1) % 8 = 0 := by
      unfold e at heq; omega
    rw [hsub, hm]
    exact i4 ⟨j, hj⟩ ⟨t % 8, Nat.mod_lt _ (by omega)⟩

private lemma f7 (t : ℕ) (h : e7 t) (j x : ℕ) (hj : j < 4) (hx : x < e t) :
    cell 654 t ((x : ℤ) - 1) (j : ℤ) = o j ((x % 8 + 7) % 8) := by
  cases x with
  | zero =>
    have hneg : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
    rw [hneg, d0, b9 t h j hj 1]
    unfold g
    have h1 : 1 < e t := by unfold e at *; omega
    rw [if_pos h1]
    exact e8 ⟨j, hj⟩
  | succ x' =>
    have hsub : ((x' + 1 : ℕ) : ℤ) - 1 = (x' : ℤ) := by omega
    rw [hsub, b9 t h j hj x']
    unfold g
    rw [if_pos (by omega), v]
    have hm : x' % 8 = ((x' + 1) % 8 + 7) % 8 := by omega
    rw [hm]

private lemma f8 (t : ℕ) (h : e7 t) (j rx : ℕ) (hj : j < 4) :
    cell 654 t (((e t + rx : ℕ) : ℤ) - 1) (j : ℤ) = a7 j (t % 8) rx := by
  cases rx with
  | zero =>
    rw [Nat.add_zero]
    by_cases hb : e t = 0
    · rw [hb]
      have hneg : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      rw [hneg, d0, b9 t h j hj 1]
      unfold g
      rw [if_neg (by omega), hb, Nat.sub_zero]
      exact i6 ⟨j, hj⟩ ⟨t % 8, Nat.mod_lt _ (by omega)⟩
    · rw [b8 (e t) (by omega), b9 t h j hj (e t - 1)]
      unfold g
      rw [if_pos (by omega), v]
      have hm : (e t - 1) % 8 = 7 := by unfold e at *; omega
      rw [hm]; rfl
  | succ rx' =>
    rw [b8 (e t + (rx' + 1)) (by omega)]
    have hsub : e t + (rx' + 1) - 1 = e t + rx' := by omega
    rw [hsub, b9 t h j hj (e t + rx')]
    unfold g
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rfl

private lemma d6 (j t rx : ℕ) (ht : 8 ≤ t) :
    g j (t + 1) (e t + rx) = a4 j (t % 8) rx := by
  unfold g a4 e
  by_cases h7 : t % 8 < 7
  · have hdiv : (t + 1) / 8 = t / 8 := by omega
    have hmod : (t + 1) % 8 = t % 8 + 1 := by omega
    rw [if_pos h7, hdiv, hmod, if_neg (by omega), Nat.add_sub_cancel_left]
  · have hr7 : t % 8 = 7 := by omega
    have hdiv : (t + 1) / 8 = t / 8 + 1 := by omega
    have hmod : (t + 1) % 8 = 0 := by omega
    have hb : 8 * ((t + 1) / 8 - 1) = 8 * (t / 8 - 1) + 8 := by omega
    rw [if_neg h7, hb, hmod]
    by_cases hrx : rx < 8
    · rw [if_pos hrx, if_pos (by omega), v, v j rx]
      have hm : (8 * (t / 8 - 1) + rx) % 8 = rx % 8 := by omega
      rw [hm]
    · rw [if_neg hrx, if_neg (by omega)]
      have hsub : 8 * (t / 8 - 1) + rx - (8 * (t / 8 - 1) + 8) = rx - 8 := by omega
      rw [hsub]

private lemma d3 (t : ℕ) (ht : 8 ≤ t) (h : e7 t) (j : ℕ) (hj : j < 4) (x : ℕ) :
    cell 654 (t + 1) (x : ℤ) (j : ℤ) = g j (t + 1) x := by
  by_cases hgt : t + 1 < x
  · rw [a3 (t + 1) _ _ (by omega)]
    unfold g
    have hge : e (t + 1) ≤ x := by unfold e; omega
    rw [if_neg (by omega)]
    have hrx : (t + 1) % 8 + 8 < x - e (t + 1) := by unfold e; omega
    exact (d2 j ((t + 1) % 8) (x - e (t + 1)) hj (Nat.mod_lt _ (by omega)) hrx).symm
  · by_cases hx : x < e t
    · have hx' : x < e (t + 1) := by unfold e at *; omega
      rw [l, b7]
      have hc : cell 654 t (x : ℤ) (j : ℤ) = o j (x % 8) := by
        rw [b9 t h j hj x]; unfold g; rw [if_pos hx, v]
      have hr : cell 654 t ((x + 1 : ℕ) : ℤ) (j : ℤ) = o j ((x % 8 + 1) % 8) := by
        rw [b9 t h j hj (x + 1)]; exact f0 j t x hj hx
      have hl : cell 654 t ((x : ℤ) - 1) (j : ℤ) = o j ((x % 8 + 7) % 8) :=
        f7 t h j x hj hx
      have hd : cell 654 t (x : ℤ) ((j : ℤ) - 1) =
          if j = 0 then o 1 (x % 8) else o (j - 1) (x % 8) := by
        cases j with
        | zero =>
          simp only [Nat.cast_zero, ↓reduceIte]
          rw [f6, h.y1 x]; unfold g; rw [if_pos hx, v]
        | succ j' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hsub : ((j' + 1 : ℕ) : ℤ) - 1 = (j' : ℤ) := by omega
          rw [hsub, b9 t h j' (by omega) x]; unfold g; rw [if_pos hx, v]
      have hu : cell 654 t (x : ℤ) ((j : ℤ) + 1) =
          if j < 3 then o (j + 1) (x % 8)
          else if x % 8 = 4 then false else cell 654 t (x : ℤ) 4 := by
        by_cases hj3 : j < 3
        · simp only [hj3, ↓reduceIte]
          have hadd : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
          rw [hadd, b9 t h (j + 1) (by omega) x]; unfold g; rw [if_pos hx, v]
        · have hj_eq : j = 3 := by omega
          subst hj_eq
          simp only [show ¬ (3 < 3) by omega, ↓reduceIte]
          have h34 : ((3 : ℕ) : ℤ) + 1 = 4 := by norm_num
          rw [h34]
          by_cases hm4 : x % 8 = 4
          · simp only [hm4, ↓reduceIte]; exact h.b44 x hm4
          · simp only [hm4, ↓reduceIte]
      rw [hc, hr, hl, hd, hu]
      have hres := g8 ⟨j, hj⟩ ⟨x % 8, Nat.mod_lt _ (by omega)⟩ (cell 654 t (x : ℤ) 4)
      have hspec : g j (t + 1) x = o j (x % 8) := by
        unfold g; rw [if_pos hx', v]
      rw [hspec]
      exact hres
    · set rx := x - e t with hrx_def
      have hx_eq : x = e t + rx := by omega
      have hrx_lt : rx < 17 := by unfold e at *; omega
      rw [hx_eq, l, b7, d6 j t rx ht]
      have hc : cell 654 t ((e t + rx : ℕ) : ℤ) (j : ℤ) = a7 j (t % 8) (rx + 1) := by
        rw [b9 t h j hj (e t + rx)]; unfold g
        rw [if_neg (by omega), Nat.add_sub_cancel_left]; rfl
      have hr : cell 654 t ((e t + rx + 1 : ℕ) : ℤ) (j : ℤ) = a7 j (t % 8) (rx + 2) := by
        have hadd : e t + rx + 1 = e t + (rx + 1) := by omega
        rw [hadd, b9 t h j hj (e t + (rx + 1))]; unfold g
        rw [if_neg (by omega), Nat.add_sub_cancel_left]; rfl
      have hl : cell 654 t (((e t + rx : ℕ) : ℤ) - 1) (j : ℤ) = a7 j (t % 8) rx :=
        f8 t h j rx hj
      have hd : cell 654 t ((e t + rx : ℕ) : ℤ) ((j : ℤ) - 1) =
          if j = 0 then a7 1 (t % 8) (rx + 1) else a7 (j - 1) (t % 8) (rx + 1) := by
        cases j with
        | zero =>
          simp only [Nat.cast_zero, ↓reduceIte]
          rw [f6, h.y1 (e t + rx)]; unfold g
          rw [if_neg (by omega), Nat.add_sub_cancel_left]; rfl
        | succ j' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hsub : ((j' + 1 : ℕ) : ℤ) - 1 = (j' : ℤ) := by omega
          rw [hsub, b9 t h j' (by omega) (e t + rx)]; unfold g
          rw [if_neg (by omega), Nat.add_sub_cancel_left]; rfl
      have hu : cell 654 t ((e t + rx : ℕ) : ℤ) ((j : ℤ) + 1) =
          if j < 3 then a7 (j + 1) (t % 8) (rx + 1)
          else e9 (t % 8) rx (cell 654 t ((e t + rx : ℕ) : ℤ) 4) := by
        by_cases hj3 : j < 3
        · simp only [hj3, ↓reduceIte]
          have hadd : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
          rw [hadd, b9 t h (j + 1) (by omega) (e t + rx)]; unfold g
          rw [if_neg (by omega), Nat.add_sub_cancel_left]; rfl
        · have hj_eq : j = 3 := by omega
          subst hj_eq
          simp only [show ¬ (3 < 3) by omega, ↓reduceIte]
          have h34 : ((3 : ℕ) : ℤ) + 1 = 4 := by norm_num
          rw [h34]
          unfold e9
          split_ifs with c1 c2 c3 c4
          · rcases c1 with hrx2 | hrx3
            · rw [hrx2]
              exact h.b42 (e t + 2) (by unfold e; omega) (by unfold e; omega)
            · rw [hrx3]
              exact h.b43 (e t + 3) (by unfold e; omega) (by unfold e; omega)
          · rw [c2]
            exact h.b44 (e t + 4) (by unfold e; omega)
          · exact h.f4 rx (fun _ => c3.2) (fun h7 => by omega)
          · rw [← c4.1]
            exact h.f4 rx (fun h6 => by omega) (fun _ => c4.2)
          · rfl
      rw [hc, hr, hl, hd, hu]
      exact g9 ⟨j, hj⟩ ⟨t % 8, Nat.mod_lt _ (by omega)⟩ ⟨rx, hrx_lt⟩
        (cell 654 t ((e t + rx : ℕ) : ℤ) 4)

private lemma j9 (t x : ℕ) (ht : 8 ≤ t) (hm : x % 8 = 2) (hle : x + 5 ≤ t) :
    g 3 t x = true := by
  unfold g
  by_cases hx : x < e t
  · rw [if_pos hx]; unfold o; simp; omega
  · rw [if_neg hx]
    have hrx_lt : x - e t < 16 := by unfold e at *; omega
    have h1 : (x - e t) % 8 = 2 := by unfold e at *; omega
    have h2 : (x - e t) + 5 ≤ 8 + t % 8 := by unfold e at *; omega
    exact h5 ⟨t % 8, Nat.mod_lt _ (by omega)⟩ ⟨x - e t, hrx_lt⟩ h1 h2

private lemma k0 (t x : ℕ) (ht : 8 ≤ t) (hm : x % 8 = 4) (hle : x + 4 ≤ t) :
    g 3 t x = true := by
  unfold g
  by_cases hx : x < e t
  · rw [if_pos hx]; unfold o; simp; omega
  · rw [if_neg hx]
    have hrx_lt : x - e t < 16 := by unfold e at *; omega
    have h1 : (x - e t) % 8 = 4 := by unfold e at *; omega
    have h2 : (x - e t) + 4 ≤ 8 + t % 8 := by unfold e at *; omega
    exact i0 ⟨t % 8, Nat.mod_lt _ (by omega)⟩ ⟨x - e t, hrx_lt⟩ h1 h2

private lemma k9 (t : ℕ) (ht : 8 ≤ t) (h : e7 t) : e7 (t + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact d3 t ht h 0 (by omega)
  · exact d3 t ht h 1 (by omega)
  · exact d3 t ht h 2 (by omega)
  · exact d3 t ht h 3 (by omega)
  · -- b61
    intro x hm hle
    by_cases heq : x + 6 = t + 1
    · rw [d5 (t + 1) x heq]
      have hmod : (t + 1) % 8 = 7 := by omega
      simp [hmod]
    · rw [l, b7]
      have h67 : (6 : ℤ) + 1 = 7 := by norm_num
      have h65 : (6 : ℤ) - 1 = 5 := by norm_num
      rw [h67, h65,
          h.b61 x hm (by omega),
          h.b62 (x + 1) (by omega),
          q t (x : ℤ) 7 (by omega) (by omega),
          q t (x : ℤ) 5 (by omega) (by omega)]
      apply c8
      have b := a9 (cell 654 t ((x : ℤ) - 1) 6)
      simp; omega
  · -- b62
    intro x hm
    by_cases hout : t + 1 < x + 6
    · exact a3 (t + 1) _ _ (by omega)
    · by_cases heq : x + 6 = t + 1
      · rw [d5 (t + 1) x heq]
        have hmod : (t + 1) % 8 = 0 := by omega
        simp [hmod]
      · rw [l, b8 x (by omega)]
        have h65 : (6 : ℤ) - 1 = 5 := by norm_num
        rw [h65, h.b62 x hm, h.b61 (x - 1) (by omega) (by omega), h.b52 x hm (by omega)]
        apply b6
        simp
  · -- b52
    intro x hm hle
    by_cases heq : x + 5 = t + 1
    · rw [e5 (t + 1) x heq]
      have hmod : (t + 1) % 8 = 7 := by omega
      simp [hmod]
    · rw [l]
      have h56 : (5 : ℤ) + 1 = 6 := by norm_num
      have h54 : (5 : ℤ) - 1 = 4 := by norm_num
      rw [h56, h54,
          q t ((x : ℤ) + 1) 5 (by omega) (by omega),
          q t ((x : ℤ) - 1) 5 (by omega) (by omega),
          h.b62 x hm,
          h.b42 x hm (by omega)]
      rfl
  · -- b42
    intro x hm hle
    by_cases heq1 : x + 4 = t + 1
    · rw [c6 (t + 1) x heq1]
      have hmod : (t + 1) % 8 = 6 := by omega
      simp [hmod]
    · by_cases heq2 : x + 4 = t
      · rw [b5 t (x : ℤ) 4 (by omega), h.b42 x hm (by omega)]
      · rw [l, b7]
        have h45 : (4 : ℤ) + 1 = 5 := by norm_num
        have h43 : (4 : ℤ) - 1 = 3 := by norm_num
        rw [h45, h43,
            h.b42 x hm (by omega),
            h.b43 (x + 1) (by omega) (by omega),
            h.b52 x hm (by omega),
            h.y3 x, j9 t x ht hm (by omega)]
        apply c8
        simp
  · -- b43
    intro x hm hle
    by_cases heq : x + 4 = t + 1
    · rw [c6 (t + 1) x heq]
      have hmod : (t + 1) % 8 = 7 := by omega
      simp [hmod]
    · rw [l, b7, b8 x (by omega)]
      have h45 : (4 : ℤ) + 1 = 5 := by norm_num
      have h43 : (4 : ℤ) - 1 = 3 := by norm_num
      rw [h45, h43,
          h.b44 (x + 1) (by omega),
          h.b42 (x - 1) (by omega) (by omega),
          q t (x : ℤ) 5 (by omega) (by omega),
          q t (x : ℤ) 3 (by omega) (by omega)]
      rfl
  · -- b44
    intro x hm
    by_cases hout : t + 1 < x + 4
    · exact a3 (t + 1) _ _ (by omega)
    · by_cases heq : x + 4 = t + 1
      · rw [c6 (t + 1) x heq]
        have hmod : (t + 1) % 8 = 0 := by omega
        simp [hmod]
      · rw [l, b8 x (by omega)]
        have h43 : (4 : ℤ) - 1 = 3 := by norm_num
        rw [h43, h.b44 x hm, h.b43 (x - 1) (by omega) (by omega),
            h.y3 x, k0 t x ht hm (by omega)]
        apply b6
        simp
  · -- f4
    intro rx hle6 h7
    by_cases hr7 : t % 8 = 7
    · have hmod : (t + 1) % 8 = 0 := by omega
      have h4 : 4 ≤ rx := hle6 (by omega)
      rw [hmod]
      change cell 654 (t + 1) ((e (t + 1) + rx : ℕ) : ℤ) 4 = false
      by_cases hrx4 : rx = 4
      · rw [c6 (t + 1) (e (t + 1) + rx) (by unfold e; omega)]
        simp [hmod]
      · exact a3 (t + 1) _ _ (by unfold e; omega)
    · have hr_lt : t % 8 < 7 := by omega
      have hbase_eq : e (t + 1) = e t := by unfold e; omega
      have hmod : (t + 1) % 8 = t % 8 + 1 := by omega
      rw [hbase_eq, hmod]
      by_cases hout : t % 8 + 5 < rx
      · rw [a3 (t + 1) _ _ (by unfold e; omega)]
        exact (k7 (t % 8 + 1) rx (by omega) (by omega)).symm
      · have hrx_le : rx ≤ t % 8 + 5 := by omega
        have hrx_lt : rx < 13 := by omega
        have hrx4 : 4 ≤ rx := by
          by_cases hr5 : t % 8 ≤ 5
          · exact hle6 (by omega)
          · have hr6 : t % 8 = 6 := by omega
            have h8 := h7 (by omega)
            omega
        rw [l, b7, b8 (e t + rx) (by omega)]
        have h45 : (4 : ℤ) + 1 = 5 := by norm_num
        have h43 : (4 : ℤ) - 1 = 3 := by norm_num
        rw [h45, h43]
        have hc : cell 654 t ((e t + rx : ℕ) : ℤ) 4 = c7 (t % 8) rx :=
          h.f4 rx (fun _ => hrx4) (fun hc7 => by omega)
        have hright : cell 654 t ((e t + rx + 1 : ℕ) : ℤ) 4 = c7 (t % 8) (rx + 1) := by
          have ha : e t + rx + 1 = e t + (rx + 1) := by omega
          rw [ha]
          exact h.f4 (rx + 1) (fun _ => by omega) (fun hc7 => by omega)
        have hleft : cell 654 t ((e t + rx - 1 : ℕ) : ℤ) 4 =
            if rx = 4 then true else c7 (t % 8) (rx - 1) := by
          by_cases hx4 : rx = 4
          · simp only [hx4, ↓reduceIte]
            exact h.b43 (e t + 4 - 1) (by unfold e; omega) (by unfold e; omega)
          · simp only [hx4, ↓reduceIte]
            have ha : e t + rx - 1 = e t + (rx - 1) := by omega
            rw [ha]
            exact h.f4 (rx - 1) (fun _ => by omega) (fun hc7 => by omega)
        have hdown : cell 654 t ((e t + rx : ℕ) : ℤ) 3 = a6 3 (t % 8) rx := by
          rw [h.y3 (e t + rx)]; unfold g
          rw [if_neg (by omega), Nat.add_sub_cancel_left]
        have hup : cell 654 t ((e t + rx : ℕ) : ℤ) 5 =
            f9 (t % 8) rx (cell 654 t ((e t + rx : ℕ) : ℤ) 5) := by
          unfold f9
          split_ifs with c1 c2 c3 c4 c5
          · exact q t _ 5 (by unfold e; omega) (by omega)
          · exact a3 t _ _ (by unfold e; omega)
          · exact e5 t (e t + rx) (by unfold e; omega)
          · have hd1 := e6 t (e t + rx) (by unfold e; omega)
            rw [hd1]
            have hiff : (t % 8 = 6 ∨ t % 8 = 0) ↔ (t % 8 = 0 ∨ t % 8 = 6) := by tauto
            exact decide_eq_decide.mpr hiff
          · rw [c5.2]
            exact h.f5 c5.1
          · rfl
        rw [hc, hright, hleft, hdown, hup]
        have h5' : t % 8 ≤ 5 → 4 ≤ rx := fun hr5 => hle6 (by omega)
        have h6' : t % 8 = 6 → 8 ≤ rx := fun hr6 => h7 (by omega)
        exact i7 ⟨t % 8, hr_lt⟩ ⟨rx, hrx_lt⟩
          (cell 654 t ((e t + rx : ℕ) : ℤ) 5) h5' h6' hrx_le
  · -- f5
    intro hmod5
    have hr4 : t % 8 = 4 := by omega
    have hbase_eq : e (t + 1) = e t := by unfold e; omega
    rw [hbase_eq, l]
    have h56 : (5 : ℤ) + 1 = 6 := by norm_num
    have h54 : (5 : ℤ) - 1 = 4 := by norm_num
    rw [h56, h54]
    have hc : cell 654 t ((e t + 6 : ℕ) : ℤ) 5 = false := by
      rw [e6 t (e t + 6) (by unfold e; omega)]
      simp [hr4]
    have hl : cell 654 t (((e t + 6 : ℕ) : ℤ) - 1) 5 = false :=
      q t _ 5 (by unfold e; omega) (by omega)
    have hr : cell 654 t (((e t + 6 : ℕ) : ℤ) + 1) 5 = false :=
      q t _ 5 (by unfold e; omega) (by omega)
    have hd : cell 654 t ((e t + 6 : ℕ) : ℤ) 4 = false := by
      rw [h.f4 6 (fun _ => by omega) (fun hc7 => by omega), hr4]; rfl
    have hu : cell 654 t ((e t + 6 : ℕ) : ℤ) 6 = false := by
      rw [d5 t (e t + 6) (by unfold e; omega)]
      simp [hr4]
    rw [hc, hl, hr, hd, hu]
    rfl

private lemma g3 (t : ℕ) (ht : 8 ≤ t) : e7 t := by
  induction t, ht using Nat.le_induction with
  | base => exact k8
  | succ k hk ih => exact k9 k hk ih

-- Period-8 first difference a(n) - 10 * a(n - 1) = a2 n for n >= 9
private def a2 (n : ℕ) : ℤ :=
  match n % 8 with
  | 0 => 1
  | 1 => -99
  | 2 => -9999
  | 3 => 1009901
  | 4 => -99999999
  | 5 => -99
  | 6 => -9999
  | _ => 1009901

private lemma g0 : ∀ r : Fin 8, a6 0 r.1 (8 + r.1) = true := by decide

private def b0 (r rx : ℕ) : Bool :=
  match r with
  | 0 => rx == 7
  | 1 => rx == 6
  | 2 => rx == 5 || rx == 7 || rx == 9
  | 3 => rx == 4
  | 4 => rx == 11
  | 5 => rx == 10
  | 6 => rx == 9 || rx == 11 || rx == 13
  | _ => false

private lemma i1 : ∀ r : Fin 8, ∀ rx : Fin 16,
    rx.1 ≤ r.1 + 8 → b0 r.1 rx.1 = false →
    a4 0 r.1 rx.1 = a6 0 r.1 rx.1 := by decide

private lemma i8 (n : ℕ) (hn : 8 ≤ n) : g 0 n n = true := by
  unfold g
  rw [if_neg (by unfold e; omega)]
  have hsub : n - e n = 8 + n % 8 := by unfold e; omega
  rw [hsub]
  exact g0 ⟨n % 8, Nat.mod_lt _ (by omega)⟩

private lemma z (m rx : ℕ) (hm : 8 ≤ m) :
    g 0 (m + 1) (e m + rx) = a4 0 (m % 8) rx ∧
    g 0 m (e m + rx) = a6 0 (m % 8) rx := by
  refine ⟨d6 0 m rx hm, ?_⟩
  unfold g
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

private lemma a0 (m k : ℕ) (hm : 8 ≤ m) (hk : k < m + 1)
    (hnot : e m ≤ k → b0 (m % 8) (k - e m) = false) :
    ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
     (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = 0 := by
  by_cases hlt : k < e m
  · have hk' : k < e (m + 1) := by unfold e at *; omega
    have heq : g 0 (m + 1) k = g 0 m k := by
      unfold g; rw [if_pos hk', if_pos hlt]
    rw [heq]; ring
  · have hge : e m ≤ k := by omega
    have hrx_lt : k - e m < 16 := by unfold e at *; omega
    have hrx_le : k - e m ≤ m % 8 + 8 := by unfold e at *; omega
    have h1 : g 0 (m + 1) k = a4 0 (m % 8) (k - e m) := by
      have hk_eq : k = e m + (k - e m) := by omega
      conv_lhs => rw [hk_eq]
      exact d6 0 m (k - e m) hm
    have h2 : g 0 m k = a6 0 (m % 8) (k - e m) := by
      unfold g; rw [if_neg hlt]
    rw [h1, h2, i1 ⟨m % 8, Nat.mod_lt _ (by omega)⟩ ⟨k - e m, hrx_lt⟩
      hrx_le (hnot hge)]
    ring

private lemma i9 (m : ℕ) (hm : 8 ≤ m) :
    a (m + 1) - 10 * a m = a2 (m + 1) := by
  have hm0 := (g3 m hm).y0
  have hm1 := (g3 (m + 1) (by omega)).y0
  have hterm :
      a (m + 1) - 10 * a m =
        (if g 0 (m + 1) (m + 1) then (1 : ℤ) else 0) +
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) := by
    unfold a
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Finset.mul_sum]
    have hmul :
        ∑ k ∈ Finset.range (m + 1),
          (10 : ℤ) * (if cell 654 m (k : ℤ) 0 then (10 : ℤ) ^ (m - k) else 0) =
        ∑ k ∈ Finset.range (m + 1),
          if g 0 m k then (10 : ℤ) ^ (m + 1 - k) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hm0 k]
      have hexp : m + 1 - k = (m - k) + 1 := by omega
      rw [hexp, pow_succ]
      split_ifs <;> ring
    have h1 :
        ∑ k ∈ Finset.range (m + 1),
          (if cell 654 (m + 1) (k : ℤ) 0 then (10 : ℤ) ^ (m + 1 - k) else 0) =
        ∑ k ∈ Finset.range (m + 1),
          if g 0 (m + 1) k then (10 : ℤ) ^ (m + 1 - k) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hm1 k]
    rw [hmul, h1, hm1 (m + 1)]
    have hsub :
        (∑ k ∈ Finset.range (m + 1), if g 0 (m + 1) k then (10 : ℤ) ^ (m + 1 - k) else 0) -
        (∑ k ∈ Finset.range (m + 1), if g 0 m k then (10 : ℤ) ^ (m + 1 - k) else 0) =
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    linarith
  rw [hterm, i8 (m + 1) (by omega), if_pos rfl]
  have hmod : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
              m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  rcases hmod with hr | hr | hr | hr | hr | hr | hr | hr
  · -- m % 8 = 0, (m + 1) % 8 = 1 -> -99
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = -100 := by
      rw [Finset.sum_eq_single (e m + 7)]
      · obtain ⟨h1, h2⟩ := z m 7 hm
        rw [h1, h2, hr, show m + 1 - (e m + 7) = 2 by unfold e; omega]
        norm_num [a4, a6]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        refine a0 m k hm hk fun hge => ?_
        rw [hr]; simp only [b0, beq_eq_false_iff_ne]; omega
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; unfold e; omega
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 1 by omega]; norm_num
  · -- m % 8 = 1, (m + 1) % 8 = 2 -> -9999
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = -10000 := by
      rw [Finset.sum_eq_single (e m + 6)]
      · obtain ⟨h1, h2⟩ := z m 6 hm
        rw [h1, h2, hr, show m + 1 - (e m + 6) = 4 by unfold e; omega]
        norm_num [a4, a6]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        refine a0 m k hm hk fun hge => ?_
        rw [hr]; simp only [b0, beq_eq_false_iff_ne]; omega
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; unfold e; omega
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 2 by omega]; norm_num
  · -- m % 8 = 2, (m + 1) % 8 = 3 -> 1009901
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = 1009900 := by
      have hsub : ({e m + 5, e m + 7, e m + 9} : Finset ℕ) ⊆ Finset.range (m + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]; unfold e at *; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
        obtain ⟨h1a, h2a⟩ := z m 5 hm
        obtain ⟨h1b, h2b⟩ := z m 7 hm
        obtain ⟨h1c, h2c⟩ := z m 9 hm
        rw [h1a, h2a, h1b, h2b, h1c, h2c, hr,
            show m + 1 - (e m + 5) = 6 by unfold e; omega,
            show m + 1 - (e m + 7) = 4 by unfold e; omega,
            show m + 1 - (e m + 9) = 2 by unfold e; omega]
        norm_num [a4, a6]
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        refine a0 m k hm hk fun hge => ?_
        rw [hr]; simp only [b0, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 3 by omega]; norm_num
  · -- m % 8 = 3, (m + 1) % 8 = 4 -> -99999999
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = -100000000 := by
      rw [Finset.sum_eq_single (e m + 4)]
      · obtain ⟨h1, h2⟩ := z m 4 hm
        rw [h1, h2, hr, show m + 1 - (e m + 4) = 8 by unfold e; omega]
        norm_num [a4, a6]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        refine a0 m k hm hk fun hge => ?_
        rw [hr]; simp only [b0, beq_eq_false_iff_ne]; omega
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; unfold e; omega
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 4 by omega]; norm_num
  · -- m % 8 = 4, (m + 1) % 8 = 5 -> -99
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = -100 := by
      rw [Finset.sum_eq_single (e m + 11)]
      · obtain ⟨h1, h2⟩ := z m 11 hm
        rw [h1, h2, hr, show m + 1 - (e m + 11) = 2 by unfold e; omega]
        norm_num [a4, a6]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        refine a0 m k hm hk fun hge => ?_
        rw [hr]; simp only [b0, beq_eq_false_iff_ne]; omega
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; unfold e; omega
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 5 by omega]; norm_num
  · -- m % 8 = 5, (m + 1) % 8 = 6 -> -9999
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = -10000 := by
      rw [Finset.sum_eq_single (e m + 10)]
      · obtain ⟨h1, h2⟩ := z m 10 hm
        rw [h1, h2, hr, show m + 1 - (e m + 10) = 4 by unfold e; omega]
        norm_num [a4, a6]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        refine a0 m k hm hk fun hge => ?_
        rw [hr]; simp only [b0, beq_eq_false_iff_ne]; omega
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; unfold e; omega
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 6 by omega]; norm_num
  · -- m % 8 = 6, (m + 1) % 8 = 7 -> 1009901
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = 1009900 := by
      have hsub : ({e m + 9, e m + 11, e m + 13} : Finset ℕ) ⊆ Finset.range (m + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]; unfold e at *; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
        obtain ⟨h1a, h2a⟩ := z m 9 hm
        obtain ⟨h1b, h2b⟩ := z m 11 hm
        obtain ⟨h1c, h2c⟩ := z m 13 hm
        rw [h1a, h2a, h1b, h2b, h1c, h2c, hr,
            show m + 1 - (e m + 9) = 6 by unfold e; omega,
            show m + 1 - (e m + 11) = 4 by unfold e; omega,
            show m + 1 - (e m + 13) = 2 by unfold e; omega]
        norm_num [a4, a6]
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        refine a0 m k hm hk fun hge => ?_
        rw [hr]; simp only [b0, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 7 by omega]; norm_num
  · -- m % 8 = 7, (m + 1) % 8 = 0 -> 1
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          ((if g 0 (m + 1) k then (1 : ℤ) else 0) -
           (if g 0 m k then (1 : ℤ) else 0)) * (10 : ℤ) ^ (m + 1 - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      refine a0 m k hm hk fun _ => ?_
      rw [hr]; rfl
    rw [hsum]; unfold a2; rw [show (m + 1) % 8 = 0 by omega]; norm_num

private lemma d7 (n : ℕ) (hn : 9 ≤ n) : a n - 10 * a (n - 1) = a2 n := by
  have h := i9 (n - 1) (by omega)
  rwa [show n - 1 + 1 = n by omega] at h

-- Concrete values a(0)..a(12)
private lemma a1 (n : ℕ) (hn : n ≤ 8) :
    a n = ∑ k ∈ Finset.range (n + 1), if a5 n 0 k then (10 : ℤ) ^ (n - k) else 0 := by
  unfold a
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w n hn (k : ℤ) 0]
  simp only [d8, Int.natAbs_zero, Int.natAbs_natCast]
  rfl

private lemma l5 : a 0 = 1 := by
  rw [a1 0 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma l6 : a 1 = 11 := by
  rw [a1 1 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma l7 : a 2 = 111 := by
  rw [a1 2 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma l8 : a 3 = 1011 := by
  rw [a1 3 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma l2 : a 4 = 10111 := by
  rw [a1 4 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma k1 : a 5 = 101011 := by
  rw [a1 5 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma k2 : a 6 = 1000111 := by
  rw [a1 6 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma k3 : a 7 = 11011011 := by
  rw [a1 7 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma k4 : a 8 = 110110111 := by
  rw [a1 8 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a5]; norm_num

private lemma l3 : a 9 = 1101101011 := by
  have h := d7 9 (by omega); norm_num [a2, k4] at h; linarith

private lemma l0 : a 10 = 11011000111 := by
  have h := d7 10 (by omega); norm_num [a2, l3] at h; linarith

private lemma l1 : a 11 = 110111011011 := by
  have h := d7 11 (by omega); norm_num [a2, l0] at h; linarith

private lemma l4 : a 12 = 1101010110111 := by
  have h := d7 12 (by omega); norm_num [a2, l1] at h; linarith

private lemma k5 (n : ℕ) (hn : 13 ≤ n) :
    a n = 10 * a (n - 1) + a (n - 8) - 10 * a (n - 9) := by
  have h1 := d7 n (by omega)
  by_cases h17 : 17 ≤ n
  · have h2 := d7 (n - 8) (by omega)
    have hsub : n - 8 - 1 = n - 9 := by omega
    rw [hsub] at h2
    have hD : a2 n = a2 (n - 8) := by
      unfold a2
      rw [show n % 8 = (n - 8) % 8 by omega]
    linarith
  · interval_cases n
    · norm_num [a2] at h1; linarith [l2, k1]
    · norm_num [a2] at h1; linarith [k1, k2]
    · norm_num [a2] at h1; linarith [k2, k3]
    · norm_num [a2] at h1; linarith [k3, k4]

private lemma a_rec_rat (n : ℕ) (hn : 13 ≤ n) :
    (a n : ℚ) = 10 * a (n - 1) + a (n - 8) - 10 * a (n - 9) := by
  exact_mod_cast k5 n hn

-- PowerSeries generating function proof
private lemma i5 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X) =
      if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0 := by
  have h := PowerSeries.coeff_mul_X_pow' f 1 n
  simpa [pow_one] using h

open PowerSeries in
private lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2) * (1 + X ^ 4) : PowerSeries ℚ) =
    1 + X + X ^ 2 - 99 * X ^ 3 + X ^ 4 - 99 * X ^ 5 - 9999 * X ^ 6 + 1009901 * X ^ 7 -
      100 * X ^ 9 - 10000 * X ^ 10 + 1010000 * X ^ 11 - 100000000 * X ^ 12 := by
  have hpoly :
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2) * (1 + X ^ 4) : PowerSeries ℚ) =
        1 - PowerSeries.C 10 * X - X ^ 8 + PowerSeries.C 10 * X ^ 9 := by
    have h10 : (PowerSeries.C (10 : ℚ) : PowerSeries ℚ) = 10 :=
      map_ofNat (PowerSeries.C (R := ℚ)) 10
    rw [h10]
    ring
  rw [hpoly]
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hmul :
      F * (1 - PowerSeries.C 10 * X - X ^ 8 + PowerSeries.C 10 * X ^ 9) =
        F - PowerSeries.C 10 * (F * X) - F * X ^ 8 + PowerSeries.C 10 * (F * X ^ 9) := by
    ring
  rw [hmul]
  have h99 : (99 : PowerSeries ℚ) = PowerSeries.C 99 :=
    (map_ofNat (PowerSeries.C (R := ℚ)) 99).symm
  have h9999 : (9999 : PowerSeries ℚ) = PowerSeries.C 9999 :=
    (map_ofNat (PowerSeries.C (R := ℚ)) 9999).symm
  have h1009901 : (1009901 : PowerSeries ℚ) = PowerSeries.C 1009901 :=
    (map_ofNat (PowerSeries.C (R := ℚ)) 1009901).symm
  have h100 : (100 : PowerSeries ℚ) = PowerSeries.C 100 :=
    (map_ofNat (PowerSeries.C (R := ℚ)) 100).symm
  have h10000 : (10000 : PowerSeries ℚ) = PowerSeries.C 10000 :=
    (map_ofNat (PowerSeries.C (R := ℚ)) 10000).symm
  have h1010000 : (1010000 : PowerSeries ℚ) = PowerSeries.C 1010000 :=
    (map_ofNat (PowerSeries.C (R := ℚ)) 1010000).symm
  have h100000000 : (100000000 : PowerSeries ℚ) = PowerSeries.C 100000000 :=
    (map_ofNat (PowerSeries.C (R := ℚ)) 100000000).symm
  rw [h99, h9999, h1009901, h100, h10000, h1010000, h100000000]
  ext n
  have hcoeff_F : ∀ m, PowerSeries.coeff m F = (a m : ℚ) := fun m => PowerSeries.coeff_mk m _
  simp only [map_add, map_sub, coeff_C_mul]
  simp only [coeff_one, coeff_X, coeff_X_pow,
    i5, PowerSeries.coeff_mul_X_pow', hcoeff_F]
  by_cases hn : 13 ≤ n
  · have h1 : 1 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h9 : 9 ≤ n := by omega
    have h0' : n ≠ 0 := by omega
    have h1' : n ≠ 1 := by omega
    have h2' : n ≠ 2 := by omega
    have h3' : n ≠ 3 := by omega
    have h4' : n ≠ 4 := by omega
    have h5' : n ≠ 5 := by omega
    have h6' : n ≠ 6 := by omega
    have h7' : n ≠ 7 := by omega
    have h9' : n ≠ 9 := by omega
    have h10' : n ≠ 10 := by omega
    have h11' : n ≠ 11 := by omega
    have h12' : n ≠ 12 := by omega
    simp only [if_pos h1, if_pos h8, if_pos h9,
      if_neg h0', if_neg h1', if_neg h2', if_neg h3', if_neg h4', if_neg h5',
      if_neg h6', if_neg h7', if_neg h9', if_neg h10', if_neg h11', if_neg h12']
    have hrec := a_rec_rat n hn
    linarith
  · interval_cases n <;>
      norm_num [l5, l6, l7, l8, l2, k1, k2, k3, k4, l3, l0, l1, l4]

end OMA.S_oeis_a283586.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a283586.main := by
  exact ⟨OMA.S_oeis_a283586.Proof.gf_eq, OMA.S_oeis_a283586.Proof.a_rec_rat⟩

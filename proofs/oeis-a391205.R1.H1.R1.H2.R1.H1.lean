import OMAReductions.R_oeis_a391205_R1_H1_R1_H2_R1
namespace SevenWindow

private def clean (z : ℤ) : Bool :=
  decide (z % 100 % 10 ≠ 7 ∧ z % 100 / 10 ≠ 7)

private def sign (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1
private def first (k : ℕ) (t : ℤ) : ℤ :=
  -sign k * k * t - (if k % 2 = 0 then 0 else 1)
private def second (k : ℕ) (t : ℤ) : ℤ :=
  sign k * (k.choose 2 : ℤ) * t^2 - (if k % 2 = 0 then 1 else 0)

private lemma digit_ne {N : ℕ} (h : 7 ∉ Nat.digits 10 N) (i : ℕ) :
    N / 10^i % 10 ≠ 7 := by
  induction i generalizing N with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    by_cases hn : N = 0
    · simp [hn]
    · intro he
      apply h
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, he]
      exact List.mem_cons_self
  | succ i ih =>
    by_cases hn : N = 0
    · simp [hn]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      apply ih
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn] at h
      exact fun he => h (List.mem_cons_of_mem _ he)

private lemma clearAt {N : ℕ} (h : 7 ∉ Nat.digits 10 N) (i : ℕ) :
    clean ((N : ℤ) / (10:ℤ)^i) = true := by
  have a := digit_ne h i
  have b := digit_ne h (i+1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at b
  have eqn : (N : ℤ) / (10:ℤ)^i = ((N / 10^i : ℕ) : ℤ) := by push_cast; rfl
  rw [eqn]
  simp only [clean, decide_eq_true_eq]
  omega

private lemma readBlock {N B z q r : ℤ}
    (hb : 0 < B) (hr : 0 ≤ r) (hs : r < B)
    (eqn : N = r + (z + q * 100) * B) (h : clean (N / B) = true) :
    clean z = true := by
  rw [eqn, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hr hs] at h
  simpa [clean] using h

private lemma firstTable : ∀ r : Fin 100, r.val % 10 ≠ 0 →
    r.val ∈ ([1,17,47,49,51,85,99] : List ℕ) ∨
      ∃ k : Fin 15, 0 < k.val ∧ clean (first k.val r.val) = false := by decide

private lemma secondTable : ∀ r : Fin 100, r.val ∈ ([1,17,47,49,51,85,99] : List ℕ) →
    ∃ k : Fin 13, 2 ≤ k.val ∧ clean (second k.val r.val) = false := by decide

private lemma modClean {x y : ℤ} (h : x ≡ y [ZMOD 100]) : clean x = clean y := by
  unfold clean
  rw [show x % 100 = y % 100 from h]

-- Constant, linear, and quadratic coefficients of (x - 1)^k.
private def coeff : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | k + 1 =>
    let c := coeff k
    (-c.1, c.1 - c.2.1, c.2.1 - c.2.2)

private lemma expandAux (x : ℤ) (k : ℕ) : ∃ q : ℤ,
    (x-1)^k = q*x^3 + (coeff k).2.2*x^2 + (coeff k).2.1*x + (coeff k).1 := by
  induction k with
  | zero => exact ⟨0, by simp [coeff]⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q*(x-1) + (coeff k).2.2, ?_⟩
    rw [pow_succ, hq]
    simp only [coeff]
    ring

private lemma expand (x : ℤ) (k : ℕ) (hk : k ≤ 14) : ∃ q : ℤ,
    (x-1)^k = q*x^3 + sign k * (k.choose 2 : ℤ)*x^2 - sign k*k*x + sign k := by
  have table : ∀ n : Fin 15, coeff n.val =
      (sign n.val, -sign n.val * n.val, sign n.val * (n.val.choose 2 : ℤ)) := by decide
  obtain ⟨q, hq⟩ := expandAux x k
  refine ⟨q, ?_⟩
  rw [hq, table ⟨k, by omega⟩]
  simp only
  ring

private lemma firstBlock (k : ℕ) (b t w : ℤ) (hb : b = 100*w) (hl : 2 ≤ b)
    (q : ℤ) (h : clean ((q*(b*t)^3 + sign k*(k.choose 2 : ℤ)*(b*t)^2
      - sign k*k*(b*t) + sign k) / b) = true) :
    clean (first k t) = true := by
  let z := w*(q*b*t^3 + sign k*(k.choose 2 : ℤ)*t^2)
  by_cases he : k%2 = 0
  · apply readBlock (B := b) (q := z) (r := 1) (by omega) (by decide) (by omega) _ h
    simp [first, sign, he, z]
    rw [hb]
    ring
  · apply readBlock (B := b) (q := z) (r := b-1) (by omega) (by omega) (by omega) _ h
    simp [first, sign, he, z]
    rw [hb]
    ring

private lemma secondBlock (k : ℕ) (b t w : ℤ) (hb : b = 100*w) (hl : 2 ≤ b)
    (hk : 1 ≤ (k : ℤ)*t) (hkt : (k : ℤ)*t ≤ b)
    (q : ℤ) (h : clean ((q*(b*t)^3 + sign k*(k.choose 2 : ℤ)*(b*t)^2
      - sign k*k*(b*t) + sign k) / b^2) = true) :
    clean (second k t) = true := by
  by_cases he : k%2 = 0
  · apply readBlock (B := b^2) (q := w*q*t^3) (r := (b-(k:ℤ)*t)*b+1)
      (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hkt) (by linarith : 0 ≤ b)])
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (by linarith : 0 ≤ b)]) _ h
    simp [second, sign, he]
    rw [hb]
    ring
  · apply readBlock (B := b^2) (q := w*q*t^3) (r := ((k:ℤ)*t)*b-1)
      (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (by linarith : 0 ≤ b)])
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hkt) (by linarith : 0 ≤ b)]) _ h
    simp [second, sign, he]
    rw [hb]
    ring

private theorem obstruction (t j : ℕ) (hj : 2 ≤ j) (ht : t%10 ≠ 0)
    (avoid : ∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((10^j*t-1)^k)) :
    t%100 ∈ ({1,17,47,49,51,85,99} : Finset ℕ) ∧ 10^j < 12*t := by
  let b : ℤ := 10^j
  let r : Fin 100 := ⟨t%100, Nat.mod_lt _ (by decide)⟩
  have hpos : 0 < t := by omega
  have bn : 1 ≤ 10^j*t := Nat.mul_pos (by positivity) hpos
  have bz : b = 100*(10:ℤ)^(j-2) := by
    dsimp [b]
    conv_lhs => rw [show j = 2 + (j-2) by omega, pow_add]
    ring
  have bl : 2 ≤ b := by
    have hp : 0 < (10:ℤ)^(j-2) := by positivity
    omega
  have hcast (k : ℕ) : (((10^j*t-1)^k : ℕ) : ℤ) = (b*t-1)^k := by
    push_cast [Nat.cast_sub bn]
    rfl
  have hr : (t : ℤ) ≡ (r.val : ℤ) [ZMOD 100] := by
    change (t : ℤ) % 100 = ((t%100 : ℕ) : ℤ) % 100
    simp
  have base := firstTable r (by dsimp [r]; omega)
  have ends : r.val ∈ ([1,17,47,49,51,85,99] : List ℕ) := by
    rcases base with good | ⟨k, _, bad⟩
    · exact good
    · have cleanN := clearAt (avoid k.val (by omega)) j
      rw [hcast] at cleanN
      obtain ⟨q, eqn⟩ := expand (b*t) k.val (by omega)
      rw [eqn] at cleanN
      have ok := firstBlock k.val b t _ bz bl q cleanN
      have same : clean (first k.val t) = clean (first k.val r.val) :=
        modClean ((hr.mul_left _).sub_right _)
      rw [same, bad] at ok
      contradiction
  constructor
  · simpa [r] using ends
  · by_contra! hgap
    obtain ⟨k, hk, bad⟩ := secondTable r ends
    have cleanN := clearAt (avoid k.val (by omega)) (j*2)
    rw [hcast, pow_mul] at cleanN
    obtain ⟨q, eqn⟩ := expand (b*t) k.val (by omega)
    rw [eqn] at cleanN
    have upper : k.val*t ≤ 10^j := (Nat.mul_le_mul_right t (by omega : k.val ≤ 12)).trans hgap
    have lower : 1 ≤ k.val*t := Nat.mul_pos (by omega) hpos
    have ok := secondBlock k.val b t _ bz bl (by exact_mod_cast lower) (by dsimp [b]; exact_mod_cast upper) q cleanN
    have same : clean (second k.val t) = clean (second k.val r.val) :=
      modClean (((hr.pow 2).mul_left _).sub_right _)
    rw [same, bad] at ok
    contradiction

end SevenWindow

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R1_H2_R1.H1 := SevenWindow.obstruction

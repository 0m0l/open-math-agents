import OMAReductions.R_oeis_a338119_R1_H2_R1

open OMA.S_oeis_a338119

private def checkOddPair (p z x : ℕ) : Bool :=
  let y := p - 2 * z - x
  if x ≤ 104 ∧ y ≤ 104 then
    let s := x * x + y * y + z * z
    if s ≤ 10839 then
      let r := 10839 - s
      let m := r % 8
      if m == 0 || m == 1 || m == 4 then
        let w := Nat.sqrt r
        w * w != r
      else true
    else true
  else true

private def checkForP (p : ℕ) : Bool :=
  (List.range (min 105 (p / 2 + 1))).all fun z =>
    let s := p - 2 * z
    (List.range (min 53 (s / 4 + 1))).all fun t =>
      let x := 2 * t + 1
      if 2 * x ≤ s then checkOddPair p z x else true

private lemma checkForP_all :
    checkForP 4 = true ∧ checkForP 16 = true ∧ checkForP 64 = true ∧ checkForP 256 = true := by
  decide +kernel

private lemma sq_mod_eight (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h : a % 8 < 8 := Nat.mod_lt a (by decide)
  have hsq : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  rw [hsq]
  interval_cases (a % 8) <;> decide

private lemma even_sq_mod_eight {a : ℕ} (ha : a % 2 = 0) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4 := by
  have h : a % 8 < 8 := Nat.mod_lt a (by decide)
  have h2 : (a % 8) % 2 = 0 := by omega
  have hsq : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  rw [hsq]
  interval_cases (a % 8) <;> simp_all

private lemma not_sq_of_checkOddPair {p z x y w : ℕ}
    (hx : x ≤ 104) (hy : y ≤ 104) (hxy : x + y + 2 * z = p)
    (hchk : checkOddPair p z x = true) :
    10839 ≠ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  intro heq
  have hy_eq : y = p - 2 * z - x := by omega
  have hs : x * x + y * y + z * z ≤ 10839 := by
    have h1 : x ^ 2 = x * x := sq x
    have h2 : y ^ 2 = y * y := sq y
    have h3 : z ^ 2 = z * z := sq z
    omega
  have hr : 10839 - (x * x + y * y + z * z) = w * w := by
    have h1 : x ^ 2 = x * x := sq x
    have h2 : y ^ 2 = y * y := sq y
    have h3 : z ^ 2 = z * z := sq z
    have h4 : w ^ 2 = w * w := sq w
    omega
  unfold checkOddPair at hchk
  simp only [← hy_eq, hx, hy, and_self, ↓reduceIte, hs, hr] at hchk
  have hmod : w * w % 8 = 0 ∨ w * w % 8 = 1 ∨ w * w % 8 = 4 := by
    simpa [sq] using sq_mod_eight w
  have hcond : ((w * w % 8 == 0) || (w * w % 8 == 1) || (w * w % 8 == 4)) = true := by
    rcases hmod with h | h | h <;> simp [h]
  simp only [hcond, ↓reduceIte, Nat.sqrt_eq, bne_self_eq_false] at hchk
  exact Bool.false_ne_true hchk

private lemma no_rep_ordered {p x y z w : ℕ}
    (hp : p % 2 = 0)
    (hchk : checkForP p = true)
    (hxy_le : x ≤ y)
    (hsum : x + y + 2 * z = p)
    (heq : 10839 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : False := by
  have hx104 : x ≤ 104 := by nlinarith
  have hy104 : y ≤ 104 := by nlinarith
  have hz104 : z ≤ 104 := by nlinarith
  have hxodd : x % 2 = 1 := by
    by_contra hxe
    have hx0 : x % 2 = 0 := by omega
    have hy0 : y % 2 = 0 := by omega
    have h1 := even_sq_mod_eight hx0
    have h2 := even_sq_mod_eight hy0
    have h3 := sq_mod_eight z
    have h4 := sq_mod_eight w
    have hmod : 10839 % 8 = (x ^ 2 % 8 + y ^ 2 % 8 + z ^ 2 % 8 + w ^ 2 % 8) % 8 := by
      have := congrArg (· % 8) heq
      omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> omega
  have hz_mem : z ∈ List.range (min 105 (p / 2 + 1)) := by
    rw [List.mem_range]
    omega
  have hchk_z := List.all_eq_true.mp hchk z hz_mem
  have ht_mem : (x / 2) ∈ List.range (min 53 ((p - 2 * z) / 4 + 1)) := by
    rw [List.mem_range]
    omega
  have hchk_t := List.all_eq_true.mp hchk_z (x / 2) ht_mem
  have hx_eq : 2 * (x / 2) + 1 = x := by omega
  have h2x : 2 * x ≤ p - 2 * z := by omega
  simp only [hx_eq, h2x, ↓reduceIte] at hchk_t
  exact not_sq_of_checkOddPair hx104 hy104 hsum hchk_t heq

private lemma no_rep_for_p {p x y z w : ℕ}
    (hp : p % 2 = 0)
    (hchk : checkForP p = true)
    (hsum : x + y + 2 * z = p)
    (heq : 10839 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : False := by
  rcases le_total x y with hle | hle
  · exact no_rep_ordered hp hchk hle hsum heq
  · exact no_rep_ordered (p := p) (x := y) (y := x) (z := z) (w := w) hp hchk hle (by omega) (by linarith)

theorem OMA.solution : OMA.R_oeis_a338119_R1_H2_R1.H1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨x, y, z, w, k, hk, hsum, heq⟩
  have hx104 : x ≤ 104 := by nlinarith
  have hy104 : y ≤ 104 := by nlinarith
  have hz104 : z ≤ 104 := by nlinarith
  have h4k : 4 ^ k ≤ 416 := by omega
  have hk4 : k ≤ 4 := by
    by_contra hk5
    have hge : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨c4, c16, c64, c256⟩ := checkForP_all
  interval_cases k
  · exact no_rep_for_p (by decide) c4 hsum heq
  · exact no_rep_for_p (by decide) c16 hsum heq
  · exact no_rep_for_p (by decide) c64 hsum heq
  · exact no_rep_for_p (by decide) c256 hsum heq

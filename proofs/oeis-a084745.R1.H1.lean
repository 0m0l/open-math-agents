import OMAReductions.R_oeis_a084745_R1

-- Step oeis-a084745.R1.H1: hypothesis H1 of reduction oeis-a084745.R1
-- Credit: @koolkao
-- H1 := ∀ n : ℕ, n ≤ 21 → 2 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n ^ k - k).Prime
-- Witnesses k (least): 2:2 3:1 4:1 5:2 6:1 7:2 8:1 9:2 10:3 11:18 12:1 13:2 14:1 15:2 16:3 17:6 18:1 19:2
-- 20:1 21:2. The 19-digit value 11^18 - 18 is certified by the Lucas test with primitive root 5.

namespace A084745H1

/-- `sqm m c x = x * x % m * c % m` (the `match` makes the kernel evaluate `x` once). -/
def sqm (m c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (k + 1) % m * c % m

lemma sqm_eq (m c x : ℕ) : sqm m c x = x * x % m * c % m := by
  cases x <;> simp [sqm]

/-- `a ^ e % m` by repeated squaring, for `e < 2 ^ f`. -/
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else sqm m (if e % 2 = 0 then 1 else a) (pm a m f (e / 2))

lemma pm_eq (a m : ℕ) : ∀ (f e : ℕ), e < 2 ^ f → pm a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | succ f ih =>
    intro e he
    unfold pm
    split_ifs with h0 hpar
    · subst h0; simp
    · rw [sqm_eq, ih (e / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he))]
      have h1 : a ^ (e / 2) % m * (a ^ (e / 2) % m) ≡ a ^ (e / 2) * a ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * 1 ≡ a ^ (e / 2) * a ^ (e / 2) * 1 [MOD m] :=
        ((Nat.mod_modEq _ _).trans h1).mul_right 1
      have h3 : a ^ e = a ^ (e / 2) * a ^ (e / 2) * 1 := by
        rw [mul_one, ← pow_add]
        congr 1
        omega
      rw [h3]
      exact h2
    · rw [sqm_eq, ih (e / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he))]
      have h1 : a ^ (e / 2) % m * (a ^ (e / 2) % m) ≡ a ^ (e / 2) * a ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * a ≡ a ^ (e / 2) * a ^ (e / 2) * a [MOD m] :=
        ((Nat.mod_modEq _ _).trans h1).mul_right a
      have h3 : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      rw [h3]
      exact h2

/-- Lucas test from a primitive root `g` and the prime factors `qs` of `p - 1` (with multiplicity). -/
lemma lucas (p g f : ℕ) (qs : List ℕ) (hp2 : 2 ≤ p) (hf : p < 2 ^ f) (h1 : pm g p f (p - 1) = 1)
    (hprod : qs.prod = p - 1) (hqs : ∀ q ∈ qs, q.Prime ∧ pm g p f ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rw [pm_eq g p f (p - 1) (by omega)] at h1
    have h : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [h1, Nat.mod_eq_of_lt (by omega)])
    simpa using h
  · intro q hq hdvd hpow
    rw [← hprod] at hdvd
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq (hqs a ha).1).mp hqa
    subst hqa'
    apply (hqs q ha).2
    rw [pm_eq g p f ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have h : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hpow
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [h', Nat.mod_eq_of_lt (by omega)]

lemma big : (11 ^ 18 - 18 : ℕ).Prime := by
  have e : (11 ^ 18 - 18 : ℕ) = 5559917313492231463 := by norm_num
  rw [e]
  refine lucas 5559917313492231463 5 64 [2, 3, 3, 17, 107, 1289653, 131671037] (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide +kernel⟩

end A084745H1

theorem OMA.solution : OMA.R_oeis_a084745_R1.H1 := by
  intro n h21 h2
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, A084745H1.big⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩

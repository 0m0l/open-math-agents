import OMAReductions.R_oeis_a401609_R1

namespace P31A401

theorem nthv (k q : ℕ) (hq : q.Prime := by norm_num) (hc : Nat.count Nat.Prime q = k := by decide +kernel) : Nat.nth Nat.Prime k = q :=
  hc ▸ Nat.nth_count hq

def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e % 2 = 0 then pm a m f (e / 2) * pm a m f (e / 2) % m
      else pm a m f (e / 2) * pm a m f (e / 2) % m * a % m

theorem pm_eq (a m : ℕ) : ∀ f e, e < 2 ^ f → pm a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst he; simp [pm]
  | succ f ih =>
    intro e he
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hrec := ih (e / 2) h2
    have hsq : pm a m f (e / 2) * pm a m f (e / 2) % m = a ^ (2 * (e / 2)) % m := by
      rw [hrec, ← Nat.mul_mod, ← pow_add, two_mul]
    simp only [pm]
    split_ifs with hp
    · rw [hsq]; congr 2; omega
    · rw [hsq, Nat.mod_mul_mod, ← pow_succ]; congr 2; omega

def notP (r : ℕ) : Bool := r < 2 || (2 < r && r < 2 ^ 200 && pm 2 r 200 (r - 1) != 1)

theorem notP_sound (r : ℕ) (h : notP r = true) : ¬ r.Prime := by
  intro hr
  simp only [notP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd hr.two_le (by omega)
  · rw [pm_eq 2 r 200 (r - 1) (lt_of_le_of_lt (Nat.sub_le r 1) h2)] at h3
    have hc : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
    have hf := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hr] at hf
    apply h3
    rw [show 2 ^ (r - 1) % r = 1 % r from hf]
    exact Nat.mod_eq_of_lt (by omega)

def L : ℕ := 525896479052627740771371797072411912900610967452630

def chk (d : ℕ) : Bool := L % d != 0 || (d ≤ L / d && notP (L / d - d))

theorem chk_all : ∀ d, d < 131 → chk d = true := by decide +kernel

theorem P32 : OMA.S_oeis_a401609.P 32 = L := by
  unfold OMA.S_oeis_a401609.P
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  rw [nthv 0 2]
  rw [nthv 1 3]
  rw [nthv 2 5]
  rw [nthv 3 7]
  rw [nthv 4 11]
  rw [nthv 5 13]
  rw [nthv 6 17]
  rw [nthv 7 19]
  rw [nthv 8 23]
  rw [nthv 9 29]
  rw [nthv 10 31]
  rw [nthv 11 37]
  rw [nthv 12 41]
  rw [nthv 13 43]
  rw [nthv 14 47]
  rw [nthv 15 53]
  rw [nthv 16 59]
  rw [nthv 17 61]
  rw [nthv 18 67]
  rw [nthv 19 71]
  rw [nthv 20 73]
  rw [nthv 21 79]
  rw [nthv 22 83]
  rw [nthv 23 89]
  rw [nthv 24 97]
  rw [nthv 25 101]
  rw [nthv 26 103]
  rw [nthv 27 107]
  rw [nthv 28 109]
  rw [nthv 29 113]
  rw [nthv 30 127]
  rw [nthv 31 131]
  rfl

theorem p32 : OMA.S_oeis_a401609.prime 32 = 131 := nthv 31 131

theorem a32 : OMA.S_oeis_a401609.a 32 = 0 := by
  unfold OMA.S_oeis_a401609.a
  rw [P32, p32]
  convert Set.ncard_empty ℕ
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hr d hd hdl heq
  have hc := chk_all d hdl
  simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
  rcases hc with hc | ⟨hle, hnp⟩
  · exact hc (Nat.mod_eq_zero_of_dvd hd)
  · apply notP_sound _ hnp
    generalize L / d = q at *
    have : r = q - d := by omega
    rw [← this]; exact hr

theorem a1 : OMA.S_oeis_a401609.a 1 = 0 := by
  unfold OMA.S_oeis_a401609.a
  have hP : OMA.S_oeis_a401609.P 1 = 2 := by
    simp [OMA.S_oeis_a401609.P, Nat.nth_prime_zero_eq_two]
  have hp : OMA.S_oeis_a401609.prime 1 = 2 := by
    simp [OMA.S_oeis_a401609.prime, Nat.nth_prime_zero_eq_two]
  rw [hP, hp]
  convert Set.ncard_empty ℕ
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hr d hd hdl heq
  have : d = 1 := by
    rcases d with _ | _ | d
    · simp at hd
    · rfl
    · omega
  subst this
  have : r = 1 := by simp at heq; omega
  subst this
  exact Nat.not_prime_one hr

end P31A401

theorem OMA.solution : OMA.R_oeis_a401609_R1.H1 := by
  intro n _ hpos
  constructor
  · rintro rfl; rw [P31A401.a1] at hpos; exact absurd hpos (lt_irrefl 0)
  · rintro rfl; rw [P31A401.a32] at hpos; exact absurd hpos (lt_irrefl 0)

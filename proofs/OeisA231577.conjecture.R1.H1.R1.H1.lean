import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1

/-! Every listed `n` has a witness `x` with `2 ^ x + (n - x) (n - x + 1) / 2` prime; a kernel
search over `x` finds it. `ok C v` accepts `v` if it is prime by trial division below
`10 ^ 6`, or if `v = L.prod + 1` for a list `L` in `C` (the prime factors of `v - 1` with
multiplicity) that passes Lucas's test for a searched witness `a < 20`, its factors being `ok`
further down the list. -/

namespace OMA.A231577H1

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m => a ^ (e % 2) * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    rw [pmf, ih, ← Nat.pow_mod, Nat.mul_mod_mod, ← sq, ← pow_mul, ← pow_add, Nat.mod_add_div]

def ok : List (List ℕ) → ℕ → Bool
  | [], q => 1 < q && q < 1000000 && (List.range 1000).all fun d => d < 2 || q < d * d || q % d != 0
  | L :: C, v => L.prod + 1 == v && (List.range 20).any (fun a => pmf 64 a (v - 1) v == 1 &&
      L.all fun q => pmf 64 a ((v - 1) / q) v != 1 % v) && L.all (ok C) || ok C v

theorem ok_prime : ∀ C v, ok C v = true → v.Prime
  | [], q, h => by
    simp [ok] at h
    refine Nat.prime_def_le_sqrt.2 ⟨h.1.1, fun m hm hs hd => ?_⟩
    have := Nat.le_sqrt.1 hs
    have := Nat.mod_eq_zero_of_dvd hd
    have := h.2 m (by nlinarith [h.1.2])
    omega
  | L :: C, v, h => by
    simp [ok, pmf_eq] at h
    rcases h with ⟨⟨rfl, a, -, hpow, hall⟩, hL⟩ | h
    · refine lucas_primality _ a ?_ fun q hq hd h => ?_
      · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (L := L) hq.prime).mp hd
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (ok_prime C r (hL r hr))).mp hqr
        exact hall _ hr ((ZMod.natCast_eq_natCast_iff' _ _ _).1 (by simpa using h))
    · exact ok_prime C v h

def CL : List (List ℕ) := [
  [2, 2, 2, 3, 71, 19319, 243647, 574969],
  [2, 2, 2, 3, 54344881, 220988597],
  [2, 3, 5, 47, 233, 757, 5087, 56957],
  [2, 2, 2, 2, 562949953426681],
  [2, 2, 7, 619, 154681, 209983],
  [2, 2, 2, 3, 5, 137, 34242697897],
  [2, 11, 99955602961],
  [2, 461, 1741, 85621],
  [2, 2, 2, 2, 3, 5, 2503, 166393],
  [2, 2, 2, 3, 11, 23, 277, 20359],
  [2, 8589984209],
  [2, 3, 7, 18947, 21589],
  [2, 53, 113, 821, 1747],
  [2, 2, 2, 2, 13, 19, 29, 241, 311],
  [2, 22739, 94441],
  [2, 3, 5, 47, 3046079],
  [2, 2, 2, 5, 5, 73, 147089],
  [2, 2, 2, 2, 2, 2, 7, 11, 217901],
  [2, 2, 3, 7, 149, 85793],
  [2, 2, 3, 3, 137, 54443],
  [2, 2, 2, 7, 383, 12517],
  [2, 2, 79, 641, 1091],
  [2, 2, 2, 8395601],
  [2, 2, 2, 2, 3, 3, 5, 75479],
  [2, 7, 19, 37, 3413],
  [2, 2, 2, 29, 36319],
  [2, 2, 2, 2, 5, 5, 139, 151],
  [2, 3, 3, 3, 78889],
  [2, 3, 3, 137, 1723],
  [2, 2, 3, 3, 23, 5077],
  [2, 7, 217577],
  [2, 2, 7, 7, 11197],
  [2, 401, 2683],
  [2, 2, 7, 7, 67, 163],
  [2, 7, 7, 137, 157],
  [2, 3, 3, 62297]]

end OMA.A231577H1

open OMA.A231577H1 in
theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H1_R1.H1 := by
  intro n hn
  have hk := (List.all_eq_true (p := fun n => (List.range n).any fun x =>
    0 < x && ok CL (2 ^ x + (n - x) * (n - x + 1) / 2))).1 (by decide +kernel) n hn
  simp at hk
  obtain ⟨x, h1, h2, h3⟩ := hk
  exact OMA.R_OeisA231577_conjecture_R1.pos_of n x h2 h1 (ok_prime CL _ h3)

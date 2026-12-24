import OMAReductions.R_oeis_a085044_R1_H1_R1

/-!
Reduction oeis-a085044.R1.H1.R1.H4.R1 of step H4 of oeis-a085044.R1.H1.R1
(A085044, n ≡ 2 (mod 4) divisible by 37^2, by 3 or 5^2, and by 7 or 13^2).

Splits H4 into four branches (3 ∣ n vs 5^2 ∣ n) x (7 ∣ n vs 13^2 ∣ n), upgrades
7 ∣ n to 343 ∣ n via exact-power witnesses (14, 98, 112) and (98, 14, 112), eliminates
the exact-power corner 3 ∥ n, 13^2 ∥ n, 37^2 ∥ n via (1388166, 320346, 1708512), and
applies 10 disjoint Cunningham pairs plus 11 d = 2 divisor-count seeds.
-/

namespace OMA.R_oeis_a085044_R1_H1_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → 37 ^ 2 ∣ n → 3 ∣ n → 343 ∣ n →
    (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) → (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) → (331 ∣ n ∨ 661 ^ 2 ∣ n) →
    (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (11 ∣ n ∨ 29 ∣ n ∨ 317 ∣ n) → (17 ∣ n ∨ 23 ∣ n ∨ 389 ∣ n) → (11 ∣ n ∨ 41 ∣ n ∨ 449 ∣ n) → (17 ∣ n ∨ 29 ∣ n ∨ 491 ∣ n) → (19 ∣ n ∨ 31 ∣ n ∨ 587 ∣ n) → (17 ∣ n ∨ 71 ∣ n ∨ 151 ∣ n) → (41 ∣ n ∨ 47 ∣ n ∨ 241 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 37 ^ 2 ∣ n → 3 ∣ n → 13 ^ 2 ∣ n →
    (9 ∣ n ∨ 13 ^ 3 ∣ n ∨ 37 ^ 3 ∣ n) →
    (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) → (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) → (331 ∣ n ∨ 661 ^ 2 ∣ n) →
    (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (11 ∣ n ∨ 29 ∣ n ∨ 317 ∣ n) → (17 ∣ n ∨ 23 ∣ n ∨ 389 ∣ n) → (11 ∣ n ∨ 41 ∣ n ∨ 449 ∣ n) → (17 ∣ n ∨ 29 ∣ n ∨ 491 ∣ n) → (19 ∣ n ∨ 31 ∣ n ∨ 587 ∣ n) → (17 ∣ n ∨ 71 ∣ n ∨ 151 ∣ n) → (41 ∣ n ∨ 47 ∣ n ∨ 241 ∣ n) →
    (17 ∣ n ∨ 59 ∣ n) → (29 ∣ n ∨ 101 ∣ n) → (89 ∣ n ∨ 311 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H3 : Prop := ∀ n : ℕ, n % 4 = 2 → 37 ^ 2 ∣ n → 5 ^ 2 ∣ n → 343 ∣ n →
    (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) → (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) → (331 ∣ n ∨ 661 ^ 2 ∣ n) →
    (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (11 ∣ n ∨ 29 ∣ n ∨ 317 ∣ n) → (17 ∣ n ∨ 23 ∣ n ∨ 389 ∣ n) → (11 ∣ n ∨ 41 ∣ n ∨ 449 ∣ n) → (17 ∣ n ∨ 29 ∣ n ∨ 491 ∣ n) → (19 ∣ n ∨ 31 ∣ n ∨ 587 ∣ n) → (17 ∣ n ∨ 71 ∣ n ∨ 151 ∣ n) → (41 ∣ n ∨ 47 ∣ n ∨ 241 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H4 : Prop := ∀ n : ℕ, n % 4 = 2 → 37 ^ 2 ∣ n → 5 ^ 2 ∣ n → 13 ^ 2 ∣ n →
    (31 ∣ n ∨ 61 ^ 2 ∣ n) → (79 ∣ n ∨ 157 ^ 2 ∣ n) → (97 ∣ n ∨ 193 ^ 2 ∣ n) → (139 ∣ n ∨ 277 ^ 2 ∣ n) → (199 ∣ n ∨ 397 ^ 2 ∣ n) → (211 ∣ n ∨ 421 ^ 2 ∣ n) → (229 ∣ n ∨ 457 ^ 2 ∣ n) → (271 ∣ n ∨ 541 ^ 2 ∣ n) → (307 ∣ n ∨ 613 ^ 2 ∣ n) → (331 ∣ n ∨ 661 ^ 2 ∣ n) →
    (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n) → (11 ∣ n ∨ 29 ∣ n ∨ 317 ∣ n) → (17 ∣ n ∨ 23 ∣ n ∨ 389 ∣ n) → (11 ∣ n ∨ 41 ∣ n ∨ 449 ∣ n) → (17 ∣ n ∨ 29 ∣ n ∨ 491 ∣ n) → (19 ∣ n ∨ 31 ∣ n ∨ 587 ∣ n) → (17 ∣ n ∨ 71 ∣ n ∨ 151 ∣ n) → (41 ∣ n ∨ 47 ∣ n ∨ 241 ∣ n) →
    (17 ∣ n ∨ 59 ∣ n) → (29 ∣ n ∨ 101 ∣ n) → (89 ∣ n ∨ 311 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

section Helpers

private lemma p2 : Nat.Prime 2 := by norm_num1
private lemma p3 : Nat.Prime 3 := by norm_num1
private lemma p7 : Nat.Prime 7 := by norm_num1
private lemma p11 : Nat.Prime 11 := by norm_num1
private lemma p13 : Nat.Prime 13 := by norm_num1
private lemma p17 : Nat.Prime 17 := by norm_num1
private lemma p19 : Nat.Prime 19 := by norm_num1
private lemma p23 : Nat.Prime 23 := by norm_num1
private lemma p29 : Nat.Prime 29 := by norm_num1
private lemma p31 : Nat.Prime 31 := by norm_num1
private lemma p37 : Nat.Prime 37 := by norm_num1
private lemma p41 : Nat.Prime 41 := by norm_num1
private lemma p47 : Nat.Prime 47 := by norm_num1
private lemma p59 : Nat.Prime 59 := by norm_num1
private lemma p61 : Nat.Prime 61 := by norm_num1
private lemma p71 : Nat.Prime 71 := by norm_num1
private lemma p79 : Nat.Prime 79 := by norm_num1
private lemma p89 : Nat.Prime 89 := by norm_num1
private lemma p97 : Nat.Prime 97 := by norm_num1
private lemma p101 : Nat.Prime 101 := by norm_num1
private lemma p139 : Nat.Prime 139 := by norm_num1
private lemma p151 : Nat.Prime 151 := by norm_num1
private lemma p157 : Nat.Prime 157 := by norm_num1
private lemma p193 : Nat.Prime 193 := by norm_num1
private lemma p199 : Nat.Prime 199 := by norm_num1
private lemma p211 : Nat.Prime 211 := by norm_num1
private lemma p229 : Nat.Prime 229 := by norm_num1
private lemma p241 : Nat.Prime 241 := by norm_num1
private lemma p251 : Nat.Prime 251 := by norm_num1
private lemma p271 : Nat.Prime 271 := by norm_num1
private lemma p277 : Nat.Prime 277 := by norm_num1
private lemma p307 : Nat.Prime 307 := by norm_num1
private lemma p311 : Nat.Prime 311 := by norm_num1
private lemma p317 : Nat.Prime 317 := by norm_num1
private lemma p331 : Nat.Prime 331 := by norm_num1
private lemma p389 : Nat.Prime 389 := by norm_num1
private lemma p397 : Nat.Prime 397 := by norm_num1
private lemma p421 : Nat.Prime 421 := by norm_num1
private lemma p449 : Nat.Prime 449 := by norm_num1
private lemma p457 : Nat.Prime 457 := by norm_num1
private lemma p491 : Nat.Prime 491 := by norm_num1
private lemma p541 : Nat.Prime 541 := by norm_num1
private lemma p587 : Nat.Prime 587 := by norm_num1
private lemma p613 : Nat.Prime 613 := by norm_num1
private lemma p661 : Nat.Prime 661 := by norm_num1

private lemma tpp (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_of_factors (L : List (ℕ × ℕ))
    (primes : ∀ x ∈ L, x.1.Prime)
    (cop : L.Pairwise (fun x y => Nat.Coprime x.1 y.1)) :
    ((L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod).divisors.card =
      (L.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hp := primes a (by simp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp cop
    have hcop : Nat.Coprime (a.1 ^ a.2) (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      exact ((head b hb).pow_left _).pow_right _
    simp only [List.map_cons, List.prod_cons]
    rw [hcop.card_divisors_mul, tpp a.1 a.2 hp,
      ih (fun b hb => primes b (by simp [hb])) tail]

private lemma cop2_of_not_dvd {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * m) :
    Nat.Coprime p m :=
  hp.coprime_iff_not_dvd.mpr fun hm => hnd (Dvd.dvd.mul_left hm 2)

private lemma cop_of_not_pow_dvd {p e q d m : ℕ} (hp : p.Prime) (hq : p ^ (e + 1) = q)
    (hd : p ^ e ∣ d) (hnd : ¬ q ∣ d * m) : Nat.Coprime p m :=
  hp.coprime_iff_not_dvd.mpr fun hm => hnd (hq ▸ by rw [pow_succ]; exact mul_dvd_mul hd hm)

private lemma seven_exact {n : ℕ} (hn : n % 4 = 2) (h7 : 7 ∣ n) :
    343 ∣ n ∨ ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have h2m : ¬ 2 ∣ m := by omega
  have c2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2m
  have h7m : 7 ∣ m := (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left h7
  obtain ⟨r, rfl⟩ := h7m
  have hr2 : ¬ 2 ∣ r := fun h => h2m (Dvd.dvd.mul_left h 7)
  have c2r : Nat.Coprime 2 r := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hr2
  by_cases hr7 : 7 ∣ r
  · obtain ⟨s, rfl⟩ := hr7
    have hs2 : ¬ 2 ∣ s := fun h => hr2 (Dvd.dvd.mul_left h 7)
    have c2s : Nat.Coprime 2 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hs2
    by_cases hs7 : 7 ∣ s
    · left
      obtain ⟨t, rfl⟩ := hs7
      exact ⟨2 * t, by ring⟩
    · right
      have c7s : Nat.Coprime 7 s := (Nat.Prime.coprime_iff_not_dvd p7).2 hs7
      have c98 : Nat.Coprime 98 s := by
        simpa [show (98 : ℕ) = 2 * 7 ^ 2 by norm_num] using c2s.mul_left (c7s.pow_left 2)
      have c14 : Nat.Coprime 14 s := c2s.mul_left c7s
      have c112 : Nat.Coprime (98 + 14) s := by
        simpa [show (98 + 14 : ℕ) = 2 ^ 4 * 7 by norm_num] using (c2s.pow_left 4).mul_left c7s
      have hs0 : 0 < s := by
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · exfalso; simp at hn
        · exact hpos
      refine ⟨14 * s, by omega, ?_⟩
      have heq : 2 * (7 * (7 * s)) = 98 * s := by ring
      rw [heq]
      exact OMA.R_oeis_a085044_R1.lift 98 14 s c98 c14 c112 (by decide)
  · right
    have c7r : Nat.Coprime 7 r := (Nat.Prime.coprime_iff_not_dvd p7).2 hr7
    have c14 : Nat.Coprime 14 r := c2r.mul_left c7r
    have c98 : Nat.Coprime 98 r := by
      simpa [show (98 : ℕ) = 2 * 7 ^ 2 by norm_num] using c2r.mul_left (c7r.pow_left 2)
    have c112 : Nat.Coprime (14 + 98) r := by
      simpa [show (14 + 98 : ℕ) = 2 ^ 4 * 7 by norm_num] using (c2r.pow_left 4).mul_left c7r
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exfalso; simp at hn
      · exact hpos
    refine ⟨98 * r, by omega, ?_⟩
    have heq : 2 * (7 * r) = 14 * r := by ring
    rw [heq]
    exact OMA.R_oeis_a085044_R1.lift 14 98 r c14 c98 c112 (by decide)

private lemma witness_1388166 (n : ℕ) (hn : n % 4 = 2) (h3 : 3 ∣ n) (h13 : 13 ^ 2 ∣ n)
    (h37 : 37 ^ 2 ∣ n) (hneg : ¬ (9 ∣ n ∨ 13 ^ 3 ∣ n ∨ 37 ^ 3 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  have c2_3 : Nat.Coprime 2 3 := by norm_num
  have c6_169 : Nat.Coprime (2 * 3) (13 ^ 2) := by norm_num
  have c1014_1369 : Nat.Coprime (2 * 3 * 13 ^ 2) (37 ^ 2) := by norm_num
  have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4), hn])
  have h6 : 2 * 3 ∣ n := c2_3.mul_dvd_of_dvd_of_dvd h2 h3
  have h1014 : 2 * 3 * 13 ^ 2 ∣ n := c6_169.mul_dvd_of_dvd_of_dvd h6 h13
  have h1388166 : 1388166 ∣ n := by
    simpa [show (2 * 3 * 13 ^ 2 * 37 ^ 2 : ℕ) = 1388166 by norm_num] using
      c1014_1369.mul_dvd_of_dvd_of_dvd h1014 h37
  obtain ⟨m, rfl⟩ := h1388166
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have c2 : Nat.Coprime 2 m := p2.coprime_iff_not_dvd.mpr fun hm => by
    have h4 : 4 ∣ 1388166 * m := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num]
      exact mul_dvd_mul (by norm_num) hm
    obtain ⟨t, ht⟩ := h4
    rw [ht, Nat.mul_mod_right] at hn
    cases hn
  have c3 := cop_of_not_pow_dvd p3 (by norm_num) (by norm_num : 3 ^ 1 ∣ 1388166) hneg.1
  have c13 := cop_of_not_pow_dvd p13 rfl (by norm_num : 13 ^ 2 ∣ 1388166) hneg.2.1
  have c37 := cop_of_not_pow_dvd p37 rfl (by norm_num : 37 ^ 2 ∣ 1388166) hneg.2.2
  have hd : Nat.Coprime 1388166 m := by
    rw [show (1388166 : ℕ) = 2 * (3 * (13 ^ 2 * 37 ^ 2)) by norm_num]
    exact c2.mul_left (c3.mul_left ((c13.pow_left 2).mul_left (c37.pow_left 2)))
  have hc : Nat.Coprime 320346 m := by
    rw [show (320346 : ℕ) = 2 * (3 ^ 2 * (13 * 37 ^ 2)) by norm_num]
    exact c2.mul_left ((c3.pow_left 2).mul_left (c13.mul_left (c37.pow_left 2)))
  have hs : Nat.Coprime (1388166 + 320346) m := by
    rw [show (1388166 + 320346 : ℕ) = 2 ^ 5 * (3 * (13 * 37 ^ 2)) by norm_num]
    exact (c2.pow_left 5).mul_left (c3.mul_left (c13.mul_left (c37.pow_left 2)))
  refine ⟨320346 * m, Nat.mul_pos (by norm_num) hm0, OMA.R_oeis_a085044_R1.lift 1388166 320346 m hd hc hs ?_⟩
  have h1 := card_of_factors [(2, 1), (3, 1), (13, 2), (37, 2)] (by simp [p2, p3, p13, p37]) (by decide)
  have h2 := card_of_factors [(2, 1), (3, 2), (13, 1), (37, 2)] (by simp [p2, p3, p13, p37]) (by decide)
  have h3' := card_of_factors [(2, 5), (3, 1), (13, 1), (37, 2)] (by simp [p2, p3, p13, p37]) (by decide)
  norm_num at h1 h2 h3'
  rw [h1, h2, show (1388166 + 320346 : ℕ) = 1708512 by norm_num, h3']

private lemma elim_251 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c11 := cop2_of_not_dvd p11 hneg.1
  have c23 := cop2_of_not_dvd p23 hneg.2.1
  have c251 := cop2_of_not_dvd p251 hneg.2.2
  have hc : Nat.Coprime 251 m := by
    rw [show (251 : ℕ) = 251 by norm_num]
    exact c251
  have hs : Nat.Coprime (2 + 251) m := by
    rw [show (2 + 251 : ℕ) = 11 * 23 by norm_num]
    exact c11.mul_left c23
  refine ⟨251 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 251 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(251, 1)] (by simp [p251]) (by decide)
  have h3 := card_of_factors [(11, 1), (23, 1)] (by simp [p11, p23]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 251 : ℕ) = 253 by norm_num, h3]
private lemma elim_317 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (11 ∣ n ∨ 29 ∣ n ∨ 317 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c11 := cop2_of_not_dvd p11 hneg.1
  have c29 := cop2_of_not_dvd p29 hneg.2.1
  have c317 := cop2_of_not_dvd p317 hneg.2.2
  have hc : Nat.Coprime 317 m := by
    rw [show (317 : ℕ) = 317 by norm_num]
    exact c317
  have hs : Nat.Coprime (2 + 317) m := by
    rw [show (2 + 317 : ℕ) = 11 * 29 by norm_num]
    exact c11.mul_left c29
  refine ⟨317 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 317 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(317, 1)] (by simp [p317]) (by decide)
  have h3 := card_of_factors [(11, 1), (29, 1)] (by simp [p11, p29]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 317 : ℕ) = 319 by norm_num, h3]
private lemma elim_389 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (17 ∣ n ∨ 23 ∣ n ∨ 389 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c17 := cop2_of_not_dvd p17 hneg.1
  have c23 := cop2_of_not_dvd p23 hneg.2.1
  have c389 := cop2_of_not_dvd p389 hneg.2.2
  have hc : Nat.Coprime 389 m := by
    rw [show (389 : ℕ) = 389 by norm_num]
    exact c389
  have hs : Nat.Coprime (2 + 389) m := by
    rw [show (2 + 389 : ℕ) = 17 * 23 by norm_num]
    exact c17.mul_left c23
  refine ⟨389 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 389 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(389, 1)] (by simp [p389]) (by decide)
  have h3 := card_of_factors [(17, 1), (23, 1)] (by simp [p17, p23]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 389 : ℕ) = 391 by norm_num, h3]
private lemma elim_449 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (11 ∣ n ∨ 41 ∣ n ∨ 449 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c11 := cop2_of_not_dvd p11 hneg.1
  have c41 := cop2_of_not_dvd p41 hneg.2.1
  have c449 := cop2_of_not_dvd p449 hneg.2.2
  have hc : Nat.Coprime 449 m := by
    rw [show (449 : ℕ) = 449 by norm_num]
    exact c449
  have hs : Nat.Coprime (2 + 449) m := by
    rw [show (2 + 449 : ℕ) = 11 * 41 by norm_num]
    exact c11.mul_left c41
  refine ⟨449 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 449 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(449, 1)] (by simp [p449]) (by decide)
  have h3 := card_of_factors [(11, 1), (41, 1)] (by simp [p11, p41]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 449 : ℕ) = 451 by norm_num, h3]
private lemma elim_491 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (17 ∣ n ∨ 29 ∣ n ∨ 491 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c17 := cop2_of_not_dvd p17 hneg.1
  have c29 := cop2_of_not_dvd p29 hneg.2.1
  have c491 := cop2_of_not_dvd p491 hneg.2.2
  have hc : Nat.Coprime 491 m := by
    rw [show (491 : ℕ) = 491 by norm_num]
    exact c491
  have hs : Nat.Coprime (2 + 491) m := by
    rw [show (2 + 491 : ℕ) = 17 * 29 by norm_num]
    exact c17.mul_left c29
  refine ⟨491 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 491 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(491, 1)] (by simp [p491]) (by decide)
  have h3 := card_of_factors [(17, 1), (29, 1)] (by simp [p17, p29]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 491 : ℕ) = 493 by norm_num, h3]
private lemma elim_587 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (19 ∣ n ∨ 31 ∣ n ∨ 587 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c19 := cop2_of_not_dvd p19 hneg.1
  have c31 := cop2_of_not_dvd p31 hneg.2.1
  have c587 := cop2_of_not_dvd p587 hneg.2.2
  have hc : Nat.Coprime 587 m := by
    rw [show (587 : ℕ) = 587 by norm_num]
    exact c587
  have hs : Nat.Coprime (2 + 587) m := by
    rw [show (2 + 587 : ℕ) = 19 * 31 by norm_num]
    exact c19.mul_left c31
  refine ⟨587 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 587 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(587, 1)] (by simp [p587]) (by decide)
  have h3 := card_of_factors [(19, 1), (31, 1)] (by simp [p19, p31]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 587 : ℕ) = 589 by norm_num, h3]
private lemma elim_2414 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (17 ∣ n ∨ 71 ∣ n ∨ 151 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c17 := cop2_of_not_dvd p17 hneg.1
  have c71 := cop2_of_not_dvd p71 hneg.2.1
  have c151 := cop2_of_not_dvd p151 hneg.2.2
  have hc : Nat.Coprime 2414 m := by
    rw [show (2414 : ℕ) = 2 * (17 * 71) by norm_num]
    exact c2.mul_left (c17.mul_left c71)
  have hs : Nat.Coprime (2 + 2414) m := by
    rw [show (2 + 2414 : ℕ) = 2 ^ 4 * 151 by norm_num]
    exact (c2.pow_left 4).mul_left c151
  refine ⟨2414 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 2414 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(2, 1), (17, 1), (71, 1)] (by simp [p2, p17, p71]) (by decide)
  have h3 := card_of_factors [(2, 4), (151, 1)] (by simp [p2, p151]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 2414 : ℕ) = 2416 by norm_num, h3]
private lemma elim_3854 (n : ℕ) (hn : n % 4 = 2) (hneg : ¬ (41 ∣ n ∨ 47 ∣ n ∨ 241 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or, not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c41 := cop2_of_not_dvd p41 hneg.1
  have c47 := cop2_of_not_dvd p47 hneg.2.1
  have c241 := cop2_of_not_dvd p241 hneg.2.2
  have hc : Nat.Coprime 3854 m := by
    rw [show (3854 : ℕ) = 2 * (41 * 47) by norm_num]
    exact c2.mul_left (c41.mul_left c47)
  have hs : Nat.Coprime (2 + 3854) m := by
    rw [show (2 + 3854 : ℕ) = 2 ^ 4 * 241 by norm_num]
    exact (c2.pow_left 4).mul_left c241
  refine ⟨3854 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 3854 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(2, 1), (41, 1), (47, 1)] (by simp [p2, p41, p47]) (by decide)
  have h3 := card_of_factors [(2, 4), (241, 1)] (by simp [p2, p241]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 3854 : ℕ) = 3856 by norm_num, h3]

private lemma elim_236 (n : ℕ) (hn : n % 4 = 2) (hd7 : ¬ 7 ∣ n) (hneg : ¬ (17 ∣ n ∨ 59 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c7 := cop2_of_not_dvd p7 hd7
  have c17 := cop2_of_not_dvd p17 hneg.1
  have c59 := cop2_of_not_dvd p59 hneg.2
  have hc : Nat.Coprime 236 m := by
    rw [show (236 : ℕ) = 2 ^ 2 * 59 by norm_num]
    exact (c2.pow_left 2).mul_left c59
  have hs : Nat.Coprime (2 + 236) m := by
    rw [show (2 + 236 : ℕ) = 2 * (7 * 17) by norm_num]
    exact c2.mul_left (c7.mul_left c17)
  refine ⟨236 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 236 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(2, 2), (59, 1)] (by simp [p2, p59]) (by decide)
  have h3 := card_of_factors [(2, 1), (7, 1), (17, 1)] (by simp [p2, p7, p17]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 236 : ℕ) = 238 by norm_num, h3]
private lemma elim_404 (n : ℕ) (hn : n % 4 = 2) (hd7 : ¬ 7 ∣ n) (hneg : ¬ (29 ∣ n ∨ 101 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c7 := cop2_of_not_dvd p7 hd7
  have c29 := cop2_of_not_dvd p29 hneg.1
  have c101 := cop2_of_not_dvd p101 hneg.2
  have hc : Nat.Coprime 404 m := by
    rw [show (404 : ℕ) = 2 ^ 2 * 101 by norm_num]
    exact (c2.pow_left 2).mul_left c101
  have hs : Nat.Coprime (2 + 404) m := by
    rw [show (2 + 404 : ℕ) = 2 * (7 * 29) by norm_num]
    exact c2.mul_left (c7.mul_left c29)
  refine ⟨404 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 404 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(2, 2), (101, 1)] (by simp [p2, p101]) (by decide)
  have h3 := card_of_factors [(2, 1), (7, 1), (29, 1)] (by simp [p2, p7, p29]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 404 : ℕ) = 406 by norm_num, h3]
private lemma elim_1244 (n : ℕ) (hn : n % 4 = 2) (hd7 : ¬ 7 ∣ n) (hneg : ¬ (89 ∣ n ∨ 311 ∣ n)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  rw [not_or] at hneg
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have c7 := cop2_of_not_dvd p7 hd7
  have c89 := cop2_of_not_dvd p89 hneg.1
  have c311 := cop2_of_not_dvd p311 hneg.2
  have hc : Nat.Coprime 1244 m := by
    rw [show (1244 : ℕ) = 2 ^ 2 * 311 by norm_num]
    exact (c2.pow_left 2).mul_left c311
  have hs : Nat.Coprime (2 + 1244) m := by
    rw [show (2 + 1244 : ℕ) = 2 * (7 * 89) by norm_num]
    exact c2.mul_left (c7.mul_left c89)
  refine ⟨1244 * m, by omega, OMA.R_oeis_a085044_R1.lift 2 1244 m c2 hc hs ?_⟩
  have h1 := card_of_factors [(2, 1)] (by simp [p2]) (by decide)
  have h2 := card_of_factors [(2, 2), (311, 1)] (by simp [p2, p311]) (by decide)
  have h3 := card_of_factors [(2, 1), (7, 1), (89, 1)] (by simp [p2, p7, p89]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (2 + 1244 : ℕ) = 1246 by norm_num, h3]

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hn h37 h35 h713
  by_cases g1 : 31 ∣ n ∨ 61 ^ 2 ∣ n
  swap; · rw [not_or] at g1; exact OMA.R_oeis_a085044_R1_H1_R1.pair 61 31 n p61 p31 (by norm_num) (by norm_num) hn g1.1 g1.2
  by_cases g2 : 79 ∣ n ∨ 157 ^ 2 ∣ n
  swap; · rw [not_or] at g2; exact OMA.R_oeis_a085044_R1_H1_R1.pair 157 79 n p157 p79 (by norm_num) (by norm_num) hn g2.1 g2.2
  by_cases g3 : 97 ∣ n ∨ 193 ^ 2 ∣ n
  swap; · rw [not_or] at g3; exact OMA.R_oeis_a085044_R1_H1_R1.pair 193 97 n p193 p97 (by norm_num) (by norm_num) hn g3.1 g3.2
  by_cases g4 : 139 ∣ n ∨ 277 ^ 2 ∣ n
  swap; · rw [not_or] at g4; exact OMA.R_oeis_a085044_R1_H1_R1.pair 277 139 n p277 p139 (by norm_num) (by norm_num) hn g4.1 g4.2
  by_cases g5 : 199 ∣ n ∨ 397 ^ 2 ∣ n
  swap; · rw [not_or] at g5; exact OMA.R_oeis_a085044_R1_H1_R1.pair 397 199 n p397 p199 (by norm_num) (by norm_num) hn g5.1 g5.2
  by_cases g6 : 211 ∣ n ∨ 421 ^ 2 ∣ n
  swap; · rw [not_or] at g6; exact OMA.R_oeis_a085044_R1_H1_R1.pair 421 211 n p421 p211 (by norm_num) (by norm_num) hn g6.1 g6.2
  by_cases g7 : 229 ∣ n ∨ 457 ^ 2 ∣ n
  swap; · rw [not_or] at g7; exact OMA.R_oeis_a085044_R1_H1_R1.pair 457 229 n p457 p229 (by norm_num) (by norm_num) hn g7.1 g7.2
  by_cases g8 : 271 ∣ n ∨ 541 ^ 2 ∣ n
  swap; · rw [not_or] at g8; exact OMA.R_oeis_a085044_R1_H1_R1.pair 541 271 n p541 p271 (by norm_num) (by norm_num) hn g8.1 g8.2
  by_cases g9 : 307 ∣ n ∨ 613 ^ 2 ∣ n
  swap; · rw [not_or] at g9; exact OMA.R_oeis_a085044_R1_H1_R1.pair 613 307 n p613 p307 (by norm_num) (by norm_num) hn g9.1 g9.2
  by_cases g10 : 331 ∣ n ∨ 661 ^ 2 ∣ n
  swap; · rw [not_or] at g10; exact OMA.R_oeis_a085044_R1_H1_R1.pair 661 331 n p661 p331 (by norm_num) (by norm_num) hn g10.1 g10.2
  by_cases s251 : 11 ∣ n ∨ 23 ∣ n ∨ 251 ∣ n
  swap; · exact elim_251 n hn s251
  by_cases s317 : 11 ∣ n ∨ 29 ∣ n ∨ 317 ∣ n
  swap; · exact elim_317 n hn s317
  by_cases s389 : 17 ∣ n ∨ 23 ∣ n ∨ 389 ∣ n
  swap; · exact elim_389 n hn s389
  by_cases s449 : 11 ∣ n ∨ 41 ∣ n ∨ 449 ∣ n
  swap; · exact elim_449 n hn s449
  by_cases s491 : 17 ∣ n ∨ 29 ∣ n ∨ 491 ∣ n
  swap; · exact elim_491 n hn s491
  by_cases s587 : 19 ∣ n ∨ 31 ∣ n ∨ 587 ∣ n
  swap; · exact elim_587 n hn s587
  by_cases s2414 : 17 ∣ n ∨ 71 ∣ n ∨ 151 ∣ n
  swap; · exact elim_2414 n hn s2414
  by_cases s3854 : 41 ∣ n ∨ 47 ∣ n ∨ 241 ∣ n
  swap; · exact elim_3854 n hn s3854
  by_cases d7 : 7 ∣ n
  · rcases seven_exact hn d7 with h343 | hdone
    swap; exact hdone
    by_cases s5 : 5 ^ 2 ∣ n
    · exact h3 n hn h37 s5 h343 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 s251 s317 s389 s449 s491 s587 s2414 s3854
    · exact h1 n hn h37 (h35.resolve_right s5) h343 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 s251 s317 s389 s449 s491 s587 s2414 s3854
  · have s13 : 13 ^ 2 ∣ n := h713.resolve_left d7
    by_cases s236 : 17 ∣ n ∨ 59 ∣ n
    swap; · exact elim_236 n hn d7 s236
    by_cases s404 : 29 ∣ n ∨ 101 ∣ n
    swap; · exact elim_404 n hn d7 s404
    by_cases s1244 : 89 ∣ n ∨ 311 ∣ n
    swap; · exact elim_1244 n hn d7 s1244
    by_cases s5 : 5 ^ 2 ∣ n
    · exact h4 n hn h37 s5 s13 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 s251 s317 s389 s449 s491 s587 s2414 s3854 s236 s404 s1244
    · have d3 : 3 ∣ n := h35.resolve_right s5
      by_cases c37 : 9 ∣ n ∨ 13 ^ 3 ∣ n ∨ 37 ^ 3 ∣ n
      swap; · exact witness_1388166 n hn d3 s13 h37 c37
      exact h2 n hn h37 d3 s13 c37 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 s251 s317 s389 s449 s491 s587 s2414 s3854 s236 s404 s1244

end OMA.R_oeis_a085044_R1_H1_R1_H4_R1

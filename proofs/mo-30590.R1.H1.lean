import OMAReductions.R_mo_30590_R1

/-!
# Proof of `H1` for the second Hardy–Littlewood conjecture (mo-30590)

Credit: @bigdegenenergy

We prove `OMA.R_mo_30590_R1.H1`:
for all `m n : ℕ` with `2 ≤ m`, `m ≤ 68`, and `m ≤ n`,
`Nat.primeCounting (m + n) ≤ Nat.primeCounting m + Nat.primeCounting n`.

Method (Schinzel 1961 / Segal 1962 mod-`30` primorial sieve):
* For `2 ≤ m ≤ n ≤ 4`, we verify the six cases directly from exact values of `π(k)` for `k ≤ 8`.
* For `n ≥ 5`, every prime `p > n` satisfies `p > 5` and is therefore coprime to `30 = 2 · 3 · 5`.
  Counting integers coprime to `30` in `[n + 1, n + m]` via exact mod-`30` periodicity gives
  `π(n + m) - π(n) ≤ 8 * (m / 30) + mr (m % 30)`, where `mr d` is the maximum count of
  integers coprime to `30` in any interval of length `d < 30`.
* Comparing `8 * (m / 30) + mr (m % 30)` against the explicit list of the `19` primes `≤ 68`
  establishes `8 * (m / 30) + mr (m % 30) ≤ π(m)` for every `2 ≤ m ≤ 68`.
-/

namespace OMA.PA

/-- Boolean test for coprimality to `30 = 2 · 3 · 5`. -/
def c30 (x : ℕ) : Bool :=
  (x % 2 != 0) && (x % 3 != 0) && (x % 5 != 0)

/-- Number of natural numbers `< n` coprime to `30`. -/
def cc : ℕ → ℕ
  | 0 => 0
  | n + 1 => cc n + if c30 n then 1 else 0

/-- Lookup table for `cc r` for `0 ≤ r < 30`. -/
def ct : ℕ → ℕ
  | 0 => 0  | 1 => 0  | 2 => 1  | 3 => 1  | 4 => 1
  | 5 => 1  | 6 => 1  | 7 => 1  | 8 => 2  | 9 => 2
  | 10 => 2 | 11 => 2 | 12 => 3 | 13 => 3 | 14 => 4
  | 15 => 4 | 16 => 4 | 17 => 4 | 18 => 5 | 19 => 5
  | 20 => 6 | 21 => 6 | 22 => 6 | 23 => 6 | 24 => 7
  | 25 => 7 | 26 => 7 | 27 => 7 | 28 => 7 | 29 => 7
  | _ => 8

/-- Closed-form formula for `cc n` using mod-`30` periodicity. -/
def cf (n : ℕ) : ℕ :=
  8 * (n / 30) + ct (n % 30)

/-- Maximum number of integers coprime to `30` in any interval of length `d < 30`. -/
def mr : ℕ → ℕ
  | 0 => 0  | 1 => 1  | 2 => 1  | 3 => 2  | 4 => 2
  | 5 => 2  | 6 => 2  | 7 => 3  | 8 => 3  | 9 => 4
  | 10 => 4 | 11 => 4 | 12 => 4 | 13 => 5 | 14 => 5
  | 15 => 5 | 16 => 5 | 17 => 6 | 18 => 6 | 19 => 6
  | 20 => 6 | 21 => 7 | 22 => 7 | 23 => 7 | 24 => 7
  | 25 => 8 | 26 => 8 | 27 => 8 | 28 => 8 | 29 => 8
  | _ => 8

/-- Explicit list of all `19` primes `≤ 68`. -/
def p68 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

lemma c30a (x : ℕ) : c30 (x + 30) = c30 x := by
  unfold c30
  have h2 : (x + 30) % 2 = x % 2 := by omega
  have h3 : (x + 30) % 3 = x % 3 := by omega
  have h5 : (x + 30) % 5 = x % 5 := by omega
  rw [h2, h3, h5]

lemma cs (n : ℕ) : cc (n + 1) = cc n + if c30 n then 1 else 0 := rfl

lemma c30Count_30 : cc 30 = 8 := by decide

lemma ca30 (a : ℕ) : cc (a + 30) = cc a + 8 := by
  induction a with
  | zero =>
    rw [Nat.zero_add, c30Count_30]
    rfl
  | succ n ih =>
    have h1 : n + 1 + 30 = (n + 30) + 1 := by omega
    rw [h1, cs (n + 30), cs n, c30a, ih]
    omega

lemma cam (a k : ℕ) : cc (a + 30 * k) = cc a + 8 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a + 30 * (k + 1) = (a + 30 * k) + 30 := by omega
    rw [h1, ca30, ih]
    omega

lemma cet {r : ℕ} (hr : r < 30) : cc r = ct r := by
  have h : ∀ i : Fin 30, cc i.1 = ct i.1 := by decide
  exact h ⟨r, hr⟩

lemma cef (n : ℕ) : cc n = cf n := by
  have hdecomp : n = n % 30 + 30 * (n / 30) := by omega
  conv_lhs => rw [hdecomp]
  rw [cam, cet (Nat.mod_lt n (by omega))]
  unfold cf
  omega

lemma crb {r d : ℕ} (hr : r < 30) (hd : d < 30) :
    cf (r + d) ≤ cf r + mr d := by
  have h : ∀ i : Fin 30, ∀ j : Fin 30, cf (i.1 + j.1) ≤ cf i.1 + mr j.1 := by
    decide
  exact h ⟨r, hr⟩ ⟨d, hd⟩

lemma cal (a m : ℕ) :
    cc (a + m) ≤ cc a + (8 * (m / 30) + mr (m % 30)) := by
  have h1 : a + m = (a % 30 + m % 30) + 30 * (a / 30 + m / 30) := by omega
  have h2 : a = a % 30 + 30 * (a / 30) := by omega
  have hrem := crb (Nat.mod_lt a (by omega)) (Nat.mod_lt m (by omega))
  rw [← cef, ← cef] at hrem
  conv_lhs => rw [h1]
  rw [cam]
  conv_rhs => rw [h2]
  rw [cam]
  omega

lemma cp5 {p : ℕ} (hp : Nat.Prime p) (h5 : 5 < p) : c30 p = true := by
  have hnotdvd : ∀ d, 1 < d → d ≤ 5 → p % d ≠ 0 := by
    intro d hd1 hd5 hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  have h2 : p % 2 ≠ 0 := hnotdvd 2 (by omega) (by omega)
  have h3 : p % 3 ≠ 0 := hnotdvd 3 (by omega) (by omega)
  have h5' : p % 5 ≠ 0 := hnotdvd 5 (by omega) (by omega)
  unfold c30
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨h2, h3⟩, h5'⟩

lemma cac {p : ℕ → Prop} [DecidablePred p] {a : ℕ}
    (h : ∀ x, a ≤ x → p x → c30 x = true) :
    ∀ m, Nat.count p (a + m) + cc a ≤ Nat.count p a + cc (a + m)
  | 0 => by simp
  | m + 1 => by
    have ih := cac h m
    have hassoc : a + (m + 1) = (a + m) + 1 := by omega
    rw [hassoc, Nat.count_succ, cc]
    by_cases hp : p (a + m)
    · have hc : c30 (a + m) = true := h (a + m) (by omega) hp
      simp only [hp, hc, ↓reduceIte]
      omega
    · simp only [hp, ↓reduceIte]
      omega

lemma pac {n : ℕ} (hn : 5 ≤ n) (m : ℕ) :
    Nat.primeCounting (n + m) ≤ Nat.primeCounting n + (8 * (m / 30) + mr (m % 30)) := by
  have hcmp := cac (p := Nat.Prime) (a := n + 1)
    (fun x hx hp => cp5 hp (by omega)) m
  have hbound := cal (n + 1) m
  have h1 : Nat.primeCounting (n + m) = Nat.count Nat.Prime (n + 1 + m) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
    congr 1
    omega
  have h2 : Nat.primeCounting n = Nat.count Nat.Prime (n + 1) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  rw [h1, h2]
  omega

lemma p68n : p68.Nodup := by decide

lemma p68p : ∀ p ∈ p68, Nat.Prime p := by
  intro p hp
  simp only [p68, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma pfl (m : ℕ) :
    (p68.filter (· ≤ m)).length ≤ Nat.primeCounting m := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_eq_card_filter_range]
  have hnodup : (p68.filter (· ≤ m)).Nodup := p68n.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset, List.mem_filter] at hp
  rcases hp with ⟨hmem, hle⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by simpa using Nat.lt_succ_of_le (by simpa using hle), p68p p hmem⟩

lemma sbp {m : ℕ} (hm2 : 2 ≤ m) (hm68 : m ≤ 68) :
    8 * (m / 30) + mr (m % 30) ≤ (p68.filter (· ≤ m)).length := by
  have h : ∀ i : Fin 69, 2 ≤ i.1 →
      8 * (i.1 / 30) + mr (i.1 % 30) ≤ (p68.filter (· ≤ i.1)).length := by
    decide
  exact h ⟨m, by omega⟩ hm2

lemma psv :
    Nat.primeCounting 2 = 1 ∧
    Nat.primeCounting 3 = 2 ∧
    Nat.primeCounting 4 = 2 ∧
    Nat.primeCounting 5 = 3 ∧
    Nat.primeCounting 6 = 3 ∧
    Nat.primeCounting 7 = 4 ∧
    Nat.primeCounting 8 = 4 := by
  have h0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have h1 : Nat.count Nat.Prime 1 = 0 := by
    rw [Nat.count_succ, h0]; norm_num
  have h2 : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_succ, h1]; norm_num
  have h3 : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_succ, h2]; norm_num
  have h4 : Nat.count Nat.Prime 4 = 2 := by
    rw [Nat.count_succ, h3]; norm_num
  have h5 : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_succ, h4]; norm_num
  have h6 : Nat.count Nat.Prime 6 = 3 := by
    rw [Nat.count_succ, h5]; norm_num
  have h7 : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_succ, h6]; norm_num
  have h8 : Nat.count Nat.Prime 8 = 4 := by
    rw [Nat.count_succ, h7]; norm_num
  have h9 : Nat.count Nat.Prime 9 = 4 := by
    rw [Nat.count_succ, h8]; norm_num
  simp only [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  exact ⟨h3, h4, h5, h6, h7, h8, h9⟩

end OMA.PA

theorem OMA.solution : OMA.R_mo_30590_R1.H1 := by
  intro m n hm2 hm68 hmn
  by_cases hn5 : 5 ≤ n
  · have h1 := OMA.PA.pac hn5 m
    have h2 := OMA.PA.sbp hm2 hm68
    have h3 := OMA.PA.pfl m
    rw [Nat.add_comm m n]
    omega
  · obtain ⟨hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := OMA.PA.psv
    interval_cases m <;> interval_cases n <;> simp_all

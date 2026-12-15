import OMAReductions.R_oeis_a051179_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
Indices 8 to 13 of the adjacent Fermat factor comparison, from the known factorizations.
For n = 8 and n = 9 the large cofactor of F_n is certified prime by a Lucas (Pratt)
certificate checked in the kernel, and it exceeds F_(n-1), hence every divisor p of F_(n-1).
For n = 10 three known factors and a cofactor above 1 already give four prime factors, so the
length bound forces the cofactor to be prime, and it exceeds F_9. For n = 11, 12, 13 at least
five known nontrivial factors contradict the length bound.
-/

namespace A051179Early

def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f+1, b, e, m => if e = 0 then 1 % m else
      if e % 2 = 1 then pm f (b * b % m) (e / 2) m * b % m else pm f (b * b % m) (e / 2) m

theorem pm_eq (f : ℕ) : ∀ b e m : ℕ, e < 2 ^ f → pm f b e m = b ^ e % m := by
  induction f with
  | zero =>
    intro b e m h
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | succ f ih =>
    intro b e m h
    have hf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    rw [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ _ hf, ← Nat.pow_mod, Nat.mod_mul_mod]
      obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      rw [show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul, sq]
    · rw [ih _ _ _ hf, ← Nat.pow_mod]
      obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      rw [show (2 * k) / 2 = k by omega, pow_mul, sq]

def step (known : List ℕ) (c : ℕ × ℕ × List ℕ) : Bool :=
  decide (2 ≤ c.1) && decide (c.1 < 2 ^ 400) && (c.2.2.prod == c.1 - 1) &&
    c.2.2.all (fun q => known.contains q) && (pm 400 c.2.1 (c.1 - 1) c.1 == 1) &&
    c.2.2.all (fun q => pm 400 c.2.1 ((c.1 - 1) / q) c.1 != 1)

def allOk : List (ℕ × ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | c :: cs, k => step k c && allOk cs (c.1 :: k)

theorem step_sound (k : List ℕ) (c : ℕ × ℕ × List ℕ) (hk : ∀ q ∈ k, q.Prime)
    (h : step k c = true) : c.1.Prime := by
  obtain ⟨p, g, fs⟩ := c
  simp only [step, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h2, hlt⟩, hprod⟩, hknown⟩, hfull⟩, htest⟩ := h
  have hfs : ∀ q ∈ fs, q.Prime := fun q hq => hk q (hknown q hq)
  have key : ∀ e, e < 2 ^ 400 → ((g : ZMod p) ^ e = 1 ↔ pm 400 g e p = 1) := by
    intro e he
    rw [pm_eq _ _ _ _ he, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
      ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < p by omega)]
  apply lucas_primality p (g : ZMod p)
  · rw [key _ (by omega)]; exact hfull
  · intro q hq hqd
    have hmem : q ∈ fs := by
      rw [← hprod] at hqd
      obtain ⟨a, ha, hqa⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hqd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hfs a ha)).mp hqa]
    rw [Ne, key _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact htest q hmem

theorem allOk_sound : ∀ (cs : List (ℕ × ℕ × List ℕ)) (k : List ℕ), (∀ q ∈ k, q.Prime) →
    allOk cs k = true → ∀ c ∈ cs, c.1.Prime := by
  intro cs
  induction cs with
  | nil => intro k _ _ c hc; simp at hc
  | cons c cs ih =>
    intro k hk h d hd
    simp only [allOk, Bool.and_eq_true] at h
    have hc := step_sound k c hk h.1
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · refine ih (c.1 :: k) ?_ h.2 d hd
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc
      · exact hk q hq


def cert : List (ℕ × ℕ × List ℕ) := [
  (3, 2, [2]),
  (5, 2, [2, 2]),
  (7, 3, [2, 3]),
  (13, 2, [2, 2, 3]),
  (37, 2, [2, 2, 3, 3]),
  (149, 2, [2, 2, 37]),
  (1789, 6, [2, 2, 3, 149]),
  (11, 2, [2, 5]),
  (19, 2, [2, 3, 3]),
  (229, 6, [2, 2, 3, 19]),
  (5039, 11, [2, 11, 229]),
  (10079, 11, [2, 5039]),
  (761, 6, [2, 2, 2, 5, 19]),
  (9133, 6, [2, 2, 3, 761]),
  (876769, 7, [2, 2, 2, 2, 2, 3, 9133]),
  (31618624099079, 17, [2, 1789, 10079, 876769]),
  (17, 3, [2, 2, 2, 2]),
  (443, 2, [2, 13, 17]),
  (8861, 2, [2, 2, 5, 443]),
  (223, 3, [2, 3, 37]),
  (23, 5, [2, 11]),
  (47, 5, [2, 23]),
  (283, 3, [2, 3, 47]),
  (1699, 3, [2, 3, 283]),
  (10608557, 2, [2, 2, 7, 223, 1699]),
  (29, 2, [2, 2, 7]),
  (97, 5, [2, 2, 2, 2, 2, 3]),
  (16879, 3, [2, 3, 29, 97]),
  (199, 3, [2, 3, 3, 11]),
  (100297, 13, [2, 2, 2, 3, 3, 7, 199]),
  (1604753, 3, [2, 2, 2, 2, 100297]),
  (41723579, 2, [2, 13, 1604753]),
  (83447159, 11, [2, 41723579]),
  (25353082741699, 2, [2, 3, 3, 16879, 83447159]),
  (20939, 2, [2, 19, 19, 29]),
  (10948139, 2, [2, 23, 29, 29, 283]),
  (6130957841, 3, [2, 2, 2, 2, 5, 7, 10948139]),
  (220714482277, 5, [2, 2, 3, 3, 6130957841]),
  (9243081088796207, 5, [2, 20939, 220714482277]),
  (1057372046781162536274034354686893329625329, 11, [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207]),
  (93461639715357977769163558199606896584051237541638188580280321, 43, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329]),
  (1129, 11, [2, 2, 2, 3, 47]),
  (31, 3, [2, 3, 5]),
  (1117, 2, [2, 2, 3, 3, 31]),
  (6703, 5, [2, 3, 1117]),
  (26813, 2, [2, 2, 6703]),
  (71, 7, [2, 5, 7]),
  (163, 2, [2, 3, 3, 3, 3]),
  (73, 5, [2, 2, 2, 3, 3]),
  (439, 15, [2, 3, 73]),
  (40644377, 3, [2, 2, 2, 71, 163, 439]),
  (1217, 3, [2, 2, 2, 2, 2, 2, 19]),
  (41, 6, [2, 2, 2, 5]),
  (5741, 2, [2, 2, 5, 7, 41]),
  (8094811, 3, [2, 3, 5, 47, 5741]),
  (17338437577121, 3, [2, 2, 2, 2, 2, 5, 11, 1217, 8094811]),
  (1531, 2, [2, 3, 3, 5, 17]),
  (21737, 6, [2, 2, 2, 11, 13, 19]),
  (173897, 3, [2, 2, 2, 21737]),
  (137, 3, [2, 2, 2, 17]),
  (1746751, 3, [2, 3, 5, 5, 5, 17, 137]),
  (673, 5, [2, 2, 2, 2, 2, 3, 7]),
  (2693, 2, [2, 2, 673]),
  (5387, 2, [2, 2693]),
  (204707, 2, [2, 19, 5387]),
  (2865899, 2, [2, 7, 204707]),
  (12088361983, 6, [2, 3, 19, 37, 2865899]),
  (26041, 13, [2, 2, 2, 3, 5, 7, 31]),
  (101, 2, [2, 2, 5, 5]),
  (433, 5, [2, 2, 2, 2, 3, 3, 3]),
  (9446329, 17, [2, 2, 2, 3, 3, 3, 101, 433]),
  (37785317, 2, [2, 2, 9446329]),
  (7871739519977, 3, [2, 2, 2, 26041, 37785317]),
  (1392542208042011209, 11, [2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 7871739519977]),
  (59, 2, [2, 29]),
  (191, 19, [2, 5, 19]),
  (487, 3, [2, 3, 3, 3, 3, 3]),
  (15661, 2, [2, 2, 3, 3, 3, 5, 29]),
  (41856465617, 3, [2, 2, 2, 2, 7, 7, 7, 487, 15661]),
  (47967509597083, 2, [2, 3, 191, 41856465617]),
  (53531740710344629, 2, [2, 2, 3, 3, 31, 47967509597083]),
  (3088888502468305782559, 3, [2, 3, 59, 163, 53531740710344629]),
  (16975143302271505426897585653131126520182328037821729720833840187223, 3, [2, 3, 3, 3, 13, 1531, 173897, 1746751, 12088361983, 1392542208042011209, 3088888502468305782559]),
  (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1129, 26813, 40644377, 17338437577121, 16975143302271505426897585653131126520182328037821729720833840187223])]

theorem cert_ok : allOk cert [2] = true := by decide +kernel

theorem cert_prime (p : ℕ) (h : (cert.map Prod.fst).contains p = true) : p.Prime := by
  rw [List.contains_iff_mem, List.mem_map] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact allOk_sound cert [2] (by simp [Nat.prime_two]) cert_ok c hc

theorem c8_prime : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := cert_prime _ (by decide +kernel)

theorem c9_prime : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := cert_prime _ (by decide +kernel)

theorem len_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

theorem len_pos {a : ℕ} (h : 2 ≤ a) : 1 ≤ a.primeFactorsList.length := by
  rcases h' : a.primeFactorsList with _ | ⟨x, l⟩
  · rw [Nat.primeFactorsList_eq_nil] at h'; omega
  · simp

theorem len_ge_of_prod : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → l.length ≤ l.prod.primeFactorsList.length
  | [], _ => by simp
  | x :: l, h => by
    have hx : 2 ≤ x := h x (by simp)
    have hl : ∀ y ∈ l, 2 ≤ y := fun y hy => h y (by simp [hy])
    have hp : l.prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]; intro h0; have := hl 0 h0; omega
    rw [List.prod_cons, len_mul (by omega) hp, List.length_cons]
    have := len_pos hx
    have := len_ge_of_prod l hl
    omega

theorem prime_of_len {a : ℕ} (h : 2 ≤ a) (hl : a.primeFactorsList.length ≤ 1) : a.Prime := by
  have hprod := Nat.prod_primeFactorsList (show a ≠ 0 by omega)
  match h' : a.primeFactorsList with
  | [] => rw [Nat.primeFactorsList_eq_nil] at h'; omega
  | [x] =>
    rw [h'] at hprod
    have hx : x.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h']; simp)
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    rw [← hprod]; exact hx
  | x :: y :: l => rw [h'] at hl; simp at hl

/-- A prime cofactor larger than the previous Fermat number settles an index. -/
theorem big_prime_factor {n p q : ℕ} (hq : q.Prime) (hqd : q ∣ Nat.fermatNumber n)
    (hp : p ∣ Nat.fermatNumber (n - 1)) (hbig : Nat.fermatNumber (n - 1) < q) :
    ∃ r ∈ (Nat.fermatNumber n).primeFactorsList, p < r := by
  refine ⟨q, (Nat.mem_primeFactorsList (by have := Nat.three_le_fermatNumber n; omega)).mpr ⟨hq, hqd⟩, ?_⟩
  have := Nat.le_of_dvd (by have := Nat.three_le_fermatNumber (n - 1); omega) hp
  omega

/-- Five or more nontrivial factors contradict the length bound. -/
theorem too_many {n : ℕ} (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) (h5 : 5 ≤ l.length)
    (hF : l.prod = Nat.fermatNumber n) (hlen : (Nat.fermatNumber n).primeFactorsList.length ≤ 4) :
    False := by
  have := len_ge_of_prod l hl
  rw [hF] at this
  omega

end A051179Early

open A051179Early

theorem OMA.solution : OMA.R_oeis_a051179_R1_H1_R1.H1 := by
  intro n p h8 h13 hp hlen
  interval_cases n
  · -- F_8 = 1238926361552897 * 93461639715357977769163558199606896584051237541638188580280321
    exact big_prime_factor c8_prime (Nat.dvd_of_mod_eq_zero (by decide +kernel)) hp
      (by decide +kernel)
  · -- F_9 = 2424833 * 7455602825647884208337395736200454918783366342657 * 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
    exact big_prime_factor c9_prime (Nat.dvd_of_mod_eq_zero (by decide +kernel)) hp
      (by decide +kernel)
  · -- F_10 = 45592577 * 6487031809 * 4659775785220018543264560743076778192897 * C
    obtain ⟨C, hC⟩ : ∃ C, C = Nat.fermatNumber 10 /
        (45592577 * 6487031809 * 4659775785220018543264560743076778192897) := ⟨_, rfl⟩
    have hF : Nat.fermatNumber 10 =
        [45592577, 6487031809, 4659775785220018543264560743076778192897].prod * C := by
      rw [hC]; decide +kernel
    have hC2 : 2 ≤ C := by rw [hC]; decide +kernel
    have hlenA := len_ge_of_prod [45592577, 6487031809, 4659775785220018543264560743076778192897]
      (by decide)
    rw [hF, len_mul (by decide) (by omega)] at hlen
    have hCp : C.Prime := prime_of_len hC2 (by simp only [List.length_cons, List.length_nil] at hlenA; omega)
    exact big_prime_factor hCp (Dvd.intro_left _ hF.symm) hp (by rw [hC]; decide +kernel)
  · -- F_11 has five known nontrivial factors
    exact (too_many [319489, 974849, 167988556341760475137, 3560841906445833920513,
      Nat.fermatNumber 11 / (319489 * 974849 * 167988556341760475137 * 3560841906445833920513)]
      (by decide +kernel) (by simp) (by decide +kernel) hlen).elim
  · -- F_12: five known prime factors and a cofactor
    exact (too_many [114689, 26017793, 63766529, 190274191361, 1256132134125569,
      Nat.fermatNumber 12 / (114689 * 26017793 * 63766529 * 190274191361 * 1256132134125569)]
      (by decide +kernel) (by simp) (by decide +kernel) hlen).elim
  · -- F_13: four known prime factors and a cofactor
    exact (too_many [2710954639361, 2663848877152141313, 3603109844542291969,
      319546020820551643220672513, Nat.fermatNumber 13 / (2710954639361 * 2663848877152141313 *
        3603109844542291969 * 319546020820551643220672513)]
      (by decide +kernel) (by simp) (by decide +kernel) hlen).elim

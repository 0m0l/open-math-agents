import OMAReductions.R_Erdos675_erdos_675_parts_i_R1

/-!
# Translation of finite patterns of sums of two squares

Credit: @William7743
The factorial-square protection of negative offsets also appears in @ordinarybob's PR #144094.
Here unrestricted positive returns imply returns in every modulus by a pigeonhole argument.
Two positive offsets have arbitrarily large common returns by translating two lattice points.
It remains to handle three distinct positive offsets and to pass from recurrent triples to a
finite family. Both conditions are necessary as well as sufficient.
-/
namespace OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R2

theorem modular (A : Set ℕ)
    (h : ∀ n : ℕ, ∃ r : ℕ, 0 < r ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a + r ∈ A)
    (n M : ℕ) (hM : 0 < M) :
    ∃ t : ℕ, 0 < t ∧ M ∣ t ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a + t ∈ A := by
  choose r hr hret using h
  let s : ℕ → ℕ := Nat.rec 0 (fun _ v => v + r (n + v))
  have hs (j : ℕ) : s (j + 1) = s j + r (n + s j) := rfl
  have hmono : StrictMono s := strictMono_nat_of_lt_succ (fun j => by rw [hs]; exact Nat.lt_add_of_pos_right (hr _))
  have hdiff (j : ℕ) : ∀ i ≤ j, ∀ a ∈ A, 1 ≤ a → a ≤ n → a + (s j - s i) ∈ A := by
    induction j with
    | zero =>
      intro i hi a ha _ _
      have hi0 : i = 0 := by omega
      simpa [hi0] using ha
    | succ j ih =>
      intro i hi a ha h1 hn
      rcases eq_or_lt_of_le hi with he | hl
      · subst i; simpa using ha
      · have hij : i ≤ j := by omega
        have hsi := hmono.monotone hij
        have hp := ih i hij a ha h1 hn
        have hmove := hret (n + s j) (a + (s j - s i)) hp (by omega) (by omega)
        rw [hs]
        convert hmove using 1; omega
  let res : Fin (M + 1) → Fin M := fun i => ⟨s i % M, Nat.mod_lt _ hM⟩
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt res (by simp)
  have lift (i j : Fin (M + 1)) (hlt : i < j) (he : res i = res j) :
      ∃ t : ℕ, 0 < t ∧ M ∣ t ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a + t ∈ A := by
    have hlt' := hmono (show i.val < j.val from hlt)
    exact ⟨s j - s i, by omega, (Nat.modEq_iff_dvd' hlt'.le).1 (congrArg Fin.val he), hdiff j i hlt.le⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact lift i j hl he
  · exact lift j i hl he.symm

private theorem parity_dvd (n a t : ℕ) (h1 : 1 ≤ a) (hn : a ≤ n) (ht : n.factorial ^ 2 ∣ t)
    (hb : ¬ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) :
    ¬ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even ((a + t).factorization q) := by
  push Not at hb
  obtain ⟨q, hq, hm, ho⟩ := hb
  have hqa : q ∣ a := by
    by_contra hd
    exact ho (by simp [Nat.factorization_eq_zero_of_not_dvd hd])
  have hqt : a * q ∣ t := dvd_trans (by
    rw [pow_two]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial h1 hn) (Nat.dvd_factorial hq.pos ((Nat.le_of_dvd h1 hqa).trans hn))) ht
  obtain ⟨k, rfl⟩ := hqt
  intro hall
  have he := hall q hq hm
  have hnd : ¬ q ∣ 1 + q * k := by
    intro hd
    have : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_right q k)).mpr hd
    exact hq.not_dvd_one this
  rw [show a + a * q * k = a * (1 + q * k) by ring,
    Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero] at he
  exact ho he

theorem normalized :
    let A := {a : ℕ | ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)}
    Erdos675.HasTranslationProperty A ↔
      ∀ n : ℕ, ∃ r : ℕ, 0 < r ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a + r ∈ A := by
  dsimp only
  constructor
  · intro h n
    obtain ⟨t, ht, hall⟩ := h n
    exact ⟨t, ht, fun a ha h1 hn => (hall a h1 hn).1 ha⟩
  · intro h n
    obtain ⟨t, ht, hd, hret⟩ := modular _ h n (n.factorial ^ 2) (pow_pos (Nat.factorial_pos _) _)
    exact ⟨t, ht, fun a h1 hn => ⟨fun ha => hret a ha h1 hn, fun ha => by
      by_contra hbad
      exact parity_dvd n a t h1 hn hd hbad ha⟩⟩

private lemma rep_iff (n : ℕ) :
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (n.factorization q) := by
  rw [Nat.eq_sq_add_sq_iff]
  constructor
  · intro h q hq hm
    by_cases hd : q ∈ n.primeFactors
    · rw [Nat.factorization_def _ hq]; exact h q hd hm
    · by_cases hn : n = 0
      · simp [hn]
      · have hnd : ¬q ∣ n := fun hdiv => hd (Nat.mem_primeFactors.mpr ⟨hq, hdiv, hn⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  · intro h q hq hm
    have hp := (Nat.mem_primeFactors.mp hq).1
    rw [← Nat.factorization_def _ hp]
    exact h q hp hm

/-- Translate two chosen lattice points in the direction perpendicular to their
difference. The cross terms agree, so both squared norms gain the same amount. -/
theorem pair_return (a b : ℕ) (ha : 0 < a)
    (hA : ∃ x y : ℕ, a = x ^ 2 + y ^ 2) (hB : ∃ x y : ℕ, b = x ^ 2 + y ^ 2)
    (m L : ℕ) (hm : 0 < m) : ∃ t : ℕ, L < t ∧ m ∣ t ∧
      (∃ x y : ℕ, a + t = x ^ 2 + y ^ 2) ∧ (∃ x y : ℕ, b + t = x ^ 2 + y ^ 2) := by
  obtain ⟨x, y, rfl⟩ := hA
  obtain ⟨z, u, rfl⟩ := hB
  let d : ℤ := y+ (u : ℤ)
  let e : ℤ := x+ (z : ℤ)
  let c : ℤ := (x : ℤ) * d - (y : ℤ) * e
  let k : ℤ := (m : ℤ) * (L + 2 * c.natAbs + 2 : ℕ)
  let v : ℤ := k * (k * (d ^ 2 + e ^ 2) + 2 * c)
  have hnorm : 1 ≤ d ^ 2 + e ^ 2 := by
    dsimp [d, e]
    rcases Nat.eq_zero_or_pos x with h|h
    · have hy : 0 < y := by
        by_contra! hz
        have : y = 0 := by omega
        simp [h, this] at ha
      have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy
      have hsum : 1 ≤ (y : ℤ) + u := by omega
      nlinarith [sq_nonneg ((x : ℤ) + z), sq_nonneg ((y : ℤ) + u - 1)]
    · have hx' : (1 : ℤ) ≤ x := by exact_mod_cast h
      have hsum : 1 ≤ (x : ℤ) + z := by omega
      nlinarith [sq_nonneg ((y : ℤ) + u), sq_nonneg ((x : ℤ) + z - 1)]
  have hk : (L : ℤ) + 2 * (c.natAbs : ℤ) + 2 ≤ k := by
    have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
    dsimp [k]; push_cast
    exact le_mul_of_one_le_left (by positivity) hm'
  have hc : -(c.natAbs : ℤ) ≤ c := by rw [Int.natCast_natAbs]; exact neg_abs_le _
  have hkpos : 0 < k := by omega
  have hinner : 1 ≤ k * (d ^ 2 + e ^ 2) + 2 * c := by
    nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr hnorm)]
  have hv : (L : ℤ) < v := by
    dsimp [v]
    nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr hinner)]
  have hvn : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hdiv : (m : ℤ) ∣ (v.toNat : ℤ) := by
    rw [hvn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨v.toNat, by exact_mod_cast (hvn.symm ▸ hv : (L : ℤ) < (v.toNat : ℤ)), by exact_mod_cast hdiv, ?_, ?_⟩
  · refine ⟨((x : ℤ) + k * d).natAbs, ((y : ℤ) - k * e).natAbs, ?_⟩
    have heq : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (v.toNat : ℤ) =
        (((x : ℤ) + k * d).natAbs : ℤ) ^ 2 + (((y : ℤ) - k * e).natAbs : ℤ) ^ 2 := by
      rw [hvn]; simp only [Int.natCast_natAbs, sq_abs]; dsimp [v, c]; ring
    exact_mod_cast heq
  · refine ⟨(-(z : ℤ) + k * d).natAbs, (-(u : ℤ) - k * e).natAbs, ?_⟩
    have heq : (z : ℤ) ^ 2 + (u : ℤ) ^ 2 + (v.toNat : ℤ) =
        ((-(z : ℤ) + k * d).natAbs : ℤ) ^ 2 + ((-(u : ℤ) - k * e).natAbs : ℤ) ^ 2 := by
      rw [hvn]; simp only [Int.natCast_natAbs, sq_abs]; dsimp [v, c, d, e]; ring
    exact_mod_cast heq


private theorem triples (h :
  let S := {a : ℕ | ∃ x y : ℕ, a = x ^ 2 + y ^ 2}
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 < a → 0 < b → 0 < c →
    a ≠ b → a ≠ c → b ≠ c →
    ∃ t : ℕ, 0 < t ∧ a + t ∈ S ∧ b + t ∈ S ∧ c + t ∈ S) :
    let S := {a : ℕ | ∃ x y : ℕ, a = x ^ 2 + y ^ 2}
    ∀ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 < a → 0 < b → 0 < c →
      ∃ t : ℕ, L < t ∧ a + t ∈ S ∧ b + t ∈ S ∧ c + t ∈ S := by
  dsimp only
  intro L
  induction L with
  | zero =>
    intro a ha b hb c hc ha0 hb0 hc0
    by_cases hab : a = b
    · subst b
      obtain ⟨t, ht, _, ha', hc'⟩ := pair_return a c ha0 ha hc 1 0 (by decide)
      exact ⟨t, ht, ha', ha', hc'⟩
    by_cases hac : a = c
    · subst c
      obtain ⟨t, ht, _, ha', hb'⟩ := pair_return a b ha0 ha hb 1 0 (by decide)
      exact ⟨t, ht, ha', hb', ha'⟩
    by_cases hbc : b = c
    · subst c
      obtain ⟨t, ht, _, ha', hb'⟩ := pair_return a b ha0 ha hb 1 0 (by decide)
      exact ⟨t, ht, ha', hb', hb'⟩
    exact h a ha b hb c hc ha0 hb0 hc0 hab hac hbc
  | succ L ih =>
    intro a ha b hb c hc ha0 hb0 hc0
    obtain ⟨r, hr, har, hbr, hcr⟩ := ih a ha b hb c hc ha0 hb0 hc0
    obtain ⟨t, ht, hat, hbt, hct⟩ := ih (a + r) har (b + r) hbr (c + r) hcr (by omega) (by omega) (by omega)
    exact ⟨r + t, by omega, by simpa only [Nat.add_assoc] using hat,
      by simpa only [Nat.add_assoc] using hbt, by simpa only [Nat.add_assoc] using hct⟩

/-- A single common return for three distinct positive sums of two squares. -/
def H1 : Prop :=
  let S := {a : ℕ | ∃ x y : ℕ, a = x ^ 2 + y ^ 2}
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 < a → 0 < b → 0 < c →
    a ≠ b → a ≠ c → b ≠ c →
    ∃ t : ℕ, 0 < t ∧ a + t ∈ S ∧ b + t ∈ S ∧ c + t ∈ S

/-- Local-to-global question: if every triple in a finite pattern returns at arbitrarily
large shifts, is there a single positive shift for the whole pattern? -/
def H2 : Prop :=
  let S := {a : ℕ | ∃ x y : ℕ, a = x ^ 2 + y ^ 2}
  ∀ F : Finset ℕ, (∀ a ∈ F, 0 < a ∧ a ∈ S) →
    (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ L : ℕ,
      ∃ t : ℕ, L < t ∧ a + t ∈ S ∧ b + t ∈ S ∧ c + t ∈ S) →
    ∃ t : ℕ, 0 < t ∧ ∀ a ∈ F, a + t ∈ S

theorem main : H1 → H2 → OMA.R_Erdos675_erdos_675_parts_i_R1.H2 := by
  classical
  intro hthree hlocal
  apply normalized.mpr
  intro n
  let F := (Finset.Icc 1 n).filter fun a => ∃ x y : ℕ, a = x ^ 2 + y ^ 2
  have hF : ∀ a ∈ F, 0 < a ∧ (∃ x y : ℕ, a = x ^ 2 + y ^ 2) := by
    intro a ha
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_Icc.mp hi).1, hs⟩
  obtain ⟨t, ht, hr⟩ := hlocal F hF (fun a ha b hb c hc L =>
    triples hthree L a (hF a ha).2 b (hF b hb).2 c (hF c hc).2
      (hF a ha).1 (hF b hb).1 (hF c hc).1)
  exact ⟨t, ht, fun a ha h1 hn => (rep_iff _).mp
    (hr a (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hn⟩, (rep_iff _).mpr ha⟩))⟩

theorem necessary (h : OMA.R_Erdos675_erdos_675_parts_i_R1.H2) : H1 ∧ H2 := by
  have hret := normalized.mp h
  constructor
  · intro a ha b hb c hc ha0 hb0 hc0 _ _ _
    obtain ⟨t, ht, hr⟩ := hret (a + b + c)
    exact ⟨t, ht, (rep_iff _).mpr (hr a ((rep_iff _).mp ha) ha0 (by omega)),
      (rep_iff _).mpr (hr b ((rep_iff _).mp hb) hb0 (by omega)),
      (rep_iff _).mpr (hr c ((rep_iff _).mp hc) hc0 (by omega))⟩
  · intro F hF _
    obtain ⟨t, ht, hr⟩ := hret (F.sup id)
    exact ⟨t, ht, fun a ha => (rep_iff _).mpr
      (hr a ((rep_iff _).mp (hF a ha).2) (hF a ha).1 (Finset.le_sup (f := id) ha))⟩

end OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R2

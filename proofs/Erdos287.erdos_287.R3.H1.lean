import OMAReductions.R_Erdos287_erdos_287_R3

-- Step Erdos287.erdos_287.R3.H1: hypothesis H1 of reduction Erdos287.erdos_287.R3
-- Credit: @Cameron-Lyons
-- H1 := ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),     StrictMono s → 1 < s ⟨0, by omega⟩ →     ∑ i : Fin k, 1 / (s i : ℝ) = 1 →     s ⟨k - 1, by omega⟩ ≤ 37 → 3 ≤ max_gap k s

namespace OMAErdos287Aux

/-- Clearing denominators. If every term divides `L`, the unit fraction identity
becomes `∑ L / s i = L` in the natural numbers. -/
lemma natsum {k : ℕ} (s : Fin k → ℕ) (L : ℕ) (hdiv : ∀ i, s i ∣ L) (hpos : ∀ i, 1 ≤ s i)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1) : ∑ i : Fin k, L / s i = L := by
  have hterm : ∀ i : Fin k, ((L / s i : ℕ) : ℝ) = (L : ℝ) * (1 / (s i : ℝ)) := by
    intro i
    have h1 := hpos i
    have hne : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_div (hdiv i) hne]
    ring
  have h : ((∑ i : Fin k, L / s i : ℕ) : ℝ) = (L : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ i : Fin k, ((L / s i : ℕ) : ℝ)
        = ∑ i : Fin k, (L : ℝ) * (1 / (s i : ℝ)) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (L : ℝ) * ∑ i : Fin k, 1 / (s i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (L : ℝ) := by rw [hsum, mul_one]
  exact_mod_cast h

/-- Exclusion of one value. Suppose `m` divides `L` and divides the cleared term `L / n`
for every admissible `n` other than `q`, but does not divide `L / q`. Then `q` is not a term,
since otherwise `L / q` would be `L` minus a sum of multiples of `m`. -/
lemma excl {k : ℕ} (s : Fin k → ℕ) (hinj : Function.Injective s) (L B q m : ℕ)
    (hnat : ∑ i : Fin k, L / s i = L) (hpos : ∀ i, 1 ≤ s i) (hB : ∀ i, s i ≤ B)
    (hmL : m ∣ L) (hm : ∀ n, 1 ≤ n → n ≤ B → n ≠ q → m ∣ L / n) (hq : ¬ m ∣ L / q)
    (i : Fin k) : s i ≠ q := by
  intro hi
  apply hq
  have hsplit : L / s i + ∑ j ∈ Finset.univ.erase i, L / s j = ∑ j : Fin k, L / s j :=
    Finset.add_sum_erase Finset.univ (fun j : Fin k => L / s j) (Finset.mem_univ i)
  have hrest : m ∣ ∑ j ∈ Finset.univ.erase i, L / s j := by
    apply Finset.dvd_sum
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    apply hm (s j) (hpos j) (hB j)
    intro hjq
    exact hne (hinj (hjq.trans hi.symm))
  have htot : m ∣ L / s i + ∑ j ∈ Finset.univ.erase i, L / s j := by
    rw [hsplit, hnat]
    exact hmL
  rw [hi] at htot
  exact (Nat.dvd_add_iff_left hrest).mpr htot

/-- Every number from 1 to 37 divides lcm(1, ..., 37) = 5342931457063200. -/
lemma dvd_big (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 37) : n ∣ 5342931457063200 := by
  interval_cases n <;> norm_num

end OMAErdos287Aux

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3.H1 := by
  intro k hk s hs h0 hsum hb
  by_contra hgap
  have hlast : ∀ i : Fin k, s i ≤ s ⟨k - 1, by omega⟩ := by
    intro i
    apply hs.monotone
    rw [Fin.le_def]
    have hi := i.isLt
    change i.val ≤ k - 1
    omega
  have hfirst : ∀ i : Fin k, s ⟨0, by omega⟩ ≤ s i := by
    intro i
    apply hs.monotone
    rw [Fin.le_def]
    exact Nat.zero_le _
  have hpos : ∀ i : Fin k, 1 ≤ s i := by
    intro i
    have hi := hfirst i
    omega
  have hinj := hs.injective
  have hw := OMA.R_Erdos287_erdos_287_R3.harmonic_window k hk s hs h0 hsum
  have hnat := OMAErdos287Aux.natsum s 5342931457063200
    (fun i => OMAErdos287Aux.dvd_big (s i) (hpos i) ((hlast i).trans hb)) hpos hsum
  -- Largest term at most 37: the values 32 and 31 do not occur, so the largest is at most 30.
  have e32 : ∀ i : Fin k, s i ≠ 32 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 37 32 2 hnat hpos (fun i => (hlast i).trans hb)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e31 : ∀ i : Fin k, s i ≠ 31 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 37 31 31 hnat hpos (fun i => (hlast i).trans hb)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b30 : s ⟨k - 1, by omega⟩ ≤ 30 := by
    by_contra hcon
    have hl := e31 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R3.cross_pair k hk s 31 (by omega) (by omega)
      (fun i hi => by have ha := e31 i; have hc := e32 i; omega))
  -- Largest term at most 30: the values 16 and 17 do not occur, so the largest is at most 15.
  have e16 : ∀ i : Fin k, s i ≠ 16 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 30 16 4 hnat hpos (fun i => (hlast i).trans b30)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e17 : ∀ i : Fin k, s i ≠ 17 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 30 17 17 hnat hpos (fun i => (hlast i).trans b30)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b15 : s ⟨k - 1, by omega⟩ ≤ 15 := by
    by_contra hcon
    have hl := e16 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R3.cross_pair k hk s 16 (by omega) (by omega)
      (fun i hi => by have ha := e16 i; have hc := e17 i; omega))
  -- Largest term at most 15: the values 8 and 9 do not occur, so the largest is at most 7.
  have e8 : ∀ i : Fin k, s i ≠ 8 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 15 8 8 hnat hpos (fun i => (hlast i).trans b15)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e9 : ∀ i : Fin k, s i ≠ 9 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 15 9 9 hnat hpos (fun i => (hlast i).trans b15)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b7 : s ⟨k - 1, by omega⟩ ≤ 7 := by
    by_contra hcon
    have hl := e8 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R3.cross_pair k hk s 8 (by omega) (by omega)
      (fun i hi => by have ha := e8 i; have hc := e9 i; omega))
  -- Largest term at most 7: the values 4 and 5 do not occur, so the largest is at most 3.
  have e4 : ∀ i : Fin k, s i ≠ 4 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 7 4 16 hnat hpos (fun i => (hlast i).trans b7)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e5 : ∀ i : Fin k, s i ≠ 5 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 7 5 25 hnat hpos (fun i => (hlast i).trans b7)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have b3 : s ⟨k - 1, by omega⟩ ≤ 3 := by
    by_contra hcon
    have hl := e4 ⟨k - 1, by omega⟩
    exact hgap (OMA.R_Erdos287_erdos_287_R3.cross_pair k hk s 4 (by omega) (by omega)
      (fun i hi => by have ha := e4 i; have hc := e5 i; omega))
  -- Largest term at most 3: the values 2 and 3 do not occur either, so no first term is left.
  have e2 : ∀ i : Fin k, s i ≠ 2 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 3 2 32 hnat hpos (fun i => (hlast i).trans b3)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have e3 : ∀ i : Fin k, s i ≠ 3 :=
    OMAErdos287Aux.excl s hinj 5342931457063200 3 3 27 hnat hpos (fun i => (hlast i).trans b3)
      (by norm_num)
      (by intro n h1 h2 h3; interval_cases n <;> first | exact absurd rfl h3 | norm_num)
      (by norm_num)
  have hz2 := e2 ⟨0, by omega⟩
  have hz3 := e3 ⟨0, by omega⟩
  have hzl := hfirst ⟨k - 1, by omega⟩
  omega

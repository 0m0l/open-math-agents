import OMAReductions.R_oeis_a283929_R1

namespace OMA.A283929H1

def PMASK : ℕ := 159085582874019712269820766380
def PPRIM : ℕ := 2305567963945518424753102147331756070

def isP (p : ℕ) : Bool :=
  if p ≤ 100 then (PMASK >>> p) &&& 1 == 1
  else decide (p < 10201) && (Nat.gcd p PPRIM == 1)

theorem mask_spec : ∀ p < 101, ((PMASK >>> p) &&& 1 = 1 ↔ (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

theorem prim_spec : ∀ r < 101, (PMASK >>> r) &&& 1 = 1 → PPRIM % r = 0 := by
  decide +kernel

theorem small_prime_iff (p : ℕ) (hp : p ≤ 100) : (PMASK >>> p) &&& 1 = 1 ↔ p.Prime := by
  rw [mask_spec p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

theorem isP_prime (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  split_ifs at h with hp
  · exact (small_prime_iff p hp).mp (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hr := Nat.minFac_prime (by omega : p ≠ 1)
    have hr100 : p.minFac ≤ 100 := by
      by_contra hc
      have := Nat.pow_le_pow_left (show 101 ≤ p.minFac by omega) 2
      omega
    have hrP : p.minFac ∣ PPRIM :=
      Nat.dvd_of_mod_eq_zero (prim_spec _ (by omega) ((small_prime_iff _ hr100).mpr hr))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
    rw [h.2] at hd
    exact hr.one_lt.ne' (Nat.dvd_one.mp hd)

def DATA : ℕ := 0xec28e8205060e08141838261060a081c18282070606084c2818205060e0814183820b0a0a0834182820d0606081c281820b0622082c192825906760834186820d061a081c28582070616081c18f820d0a3a08141838205060e094c1828207060a081c181820b0a0608141838205060e093c182820d060a083418182070a06082c188820b0626081c288820b061a082c18682490616081c1858207061a091c1858205060e081418382290a0a081418282050606090c1818207060a081c18182130a0608141838205060e082c282820d060a0834181823d0606082c188820b064a08ec19a820d061a083418682070a16081c1858207063e083428e8205060e08141838235060a081c18282070606082c2818205060e0814183821d0a0a0834182820d060608bc181820b0622082c18982070a22082c186820b061a08ac18582070616081c1868229061608141838205060e085c2828205060a0814181822506060834182820d0606081c281820b0622082c18f82110a3a0834186820d061a087c18582070616081c18f821d062e08141838205060e082c2828207060a081c18182070a0608141838205060e085c182820d060a083418182070a06081c1858207063a084c18b8205060e08141838211060a081c18282070606081c2818205060e0814183820d060a081c18282070606082c1818205060e081418382

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    let w := data &&& 32767
    let p := w &&& 127
    let q := (w >>> 7) &&& 255
    let t := n - p * q
    decide (p < q) && decide (p * q ≤ n) && isP p && isP q && isP t && (isP (t - 2) || isP (t + 2)) &&
    checkAll c (n + 1) (data >>> 15)

theorem checkAll_ok : checkAll 270 31 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ x, n ≤ x → x < n + c →
      ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = x := by
  intro c
  induction c with
  | zero => intro n data _ x h1 h2; omega
  | succ c ih =>
    intro n data hc x h1 h2
    simp only [checkAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set w := data &&& 32767
      set p := w &&& 127
      set q := (w >>> 7) &&& 255
      set t := n - p * q
      have htwin : (t - 2).Prime ∨ (t + 2).Prime := by
        rcases hc.1.2 with h1 | h2
        · exact Or.inl (isP_prime _ h1)
        · exact Or.inr (isP_prime _ h2)
      have hle : p * q ≤ n := hc.1.1.1.1.1.2
      exact ⟨t, p, q, isP_prime _ hc.1.1.2, htwin, isP_prime _ hc.1.1.1.1.2,
        isP_prime _ hc.1.1.1.2, hc.1.1.1.1.1.1, by omega⟩
    · exact ih (n + 1) (data >>> 15) hc.2 x (by omega) (by omega)

end OMA.A283929H1

theorem OMA.solution : OMA.R_oeis_a283929_R1.H1 := by
  intro n hle h30
  exact OMA.A283929H1.checkAll_sound 270 31 OMA.A283929H1.DATA OMA.A283929H1.checkAll_ok n (by omega) (by omega)

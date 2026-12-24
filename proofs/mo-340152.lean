import OMAStatements.S_mo_340152
import Mathlib

-- Problem: mo-340152
-- Upstream: https://mathoverflow.net/questions/340152
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_340152
open OMA.S_mo_340152

theorem ext' {p : ℕ} {x y : PadicInt p} (h : ∀ n, x.digit n = y.digit n) : x = y := by
  cases x; cases y
  congr
  exact funext h

theorem eq_of_modEq {p : ℕ} {x y : PadicInt p} (n : ℕ)
    (h : x.digit n ≡ y.digit n [MOD p ^ n]) : x.digit n = y.digit n := by
  have h' : x.digit n % p ^ n = y.digit n % p ^ n := h
  rwa [Nat.mod_eq_of_lt (x.lt_pow n), Nat.mod_eq_of_lt (y.lt_pow n)] at h'

theorem mul_digit {p : ℕ} (hp : 2 ≤ p) (x y : PadicInt p) (n : ℕ) :
    (zMul hp x y).digit n ≡ x.digit n * y.digit n [MOD p ^ n] := Nat.mod_modEq _ _

theorem pow_digit {p : ℕ} (hp : 2 ≤ p) (x : PadicInt p) (n a : ℕ) :
    (zPow hp x a).digit n ≡ x.digit n ^ a [MOD p ^ n] := by
  induction a with
  | zero => exact Nat.mod_modEq _ _
  | succ a ih =>
    rw [pow_succ]
    exact (mul_digit hp _ _ n).trans (ih.mul_right _)

theorem coprime_digit {p : ℕ} {x : PadicInt p} (hx : IsPadicUnit p x) (n : ℕ) :
    Nat.Coprime (x.digit n) (p ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply Nat.Coprime.pow_right
    have h : x.digit n % p = x.digit 1 := by
      induction n, hn using Nat.le_induction with
      | base =>
        have := Nat.mod_eq_of_lt (x.lt_pow 1)
        rwa [pow_one] at this
      | succ n hn ih =>
        rw [← ih, ← x.compat n, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    have h2 : Nat.gcd (x.digit 1) p = 1 := hx
    rw [← h] at h2
    rw [← Nat.gcd_rec, Nat.gcd_comm] at h2
    exact h2

theorem exists_inv {p : ℕ} (hp : 2 ≤ p) {x : PadicInt p} (hx : IsPadicUnit p x) :
    ∃ y : PadicInt p, ∀ n, x.digit n * y.digit n ≡ 1 [MOD p ^ n] := by
  have h : ∀ n, ∃ y, y < p ^ n ∧ x.digit n * y ≡ 1 [MOD p ^ n] := by
    intro n
    have hpos : 0 < p ^ n := Nat.pow_pos (by omega)
    obtain ⟨y, hy⟩ := Int.mod_coprime (coprime_digit hx n)
    refine ⟨(y % ((p ^ n : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos y (by exact_mod_cast hpos : (0:ℤ) < ((p ^ n : ℕ) : ℤ))
      omega
    · rw [← Int.natCast_modEq_iff]
      have h1 := Int.emod_nonneg y (by exact_mod_cast hpos.ne' : ((p ^ n : ℕ) : ℤ) ≠ 0)
      rw [Nat.cast_mul, Int.toNat_of_nonneg h1]
      exact ((Int.mod_modEq y _).mul_left _).trans (by exact_mod_cast hy)
  choose y hy1 hy2 using h
  refine ⟨⟨y, hy1, fun n => ?_⟩, hy2⟩
  have h1 : x.digit n * y (n+1) ≡ 1 [MOD p ^ n] := by
    have h3 := (hy2 (n+1)).of_dvd (pow_dvd_pow p (Nat.le_succ n))
    have h4 : x.digit (n+1) ≡ x.digit n [MOD p ^ n] := by
      have := Nat.mod_modEq (x.digit (n+1)) (p ^ n)
      rw [x.compat n] at this
      exact this.symm
    exact (h4.symm.mul_right _).trans h3
  have h2 : y (n+1) ≡ y n [MOD p ^ n] :=
    Nat.ModEq.cancel_left_of_coprime (coprime_digit hx n).symm (h1.trans (hy2 n).symm)
  have h5 : y (n+1) % p ^ n = y n % p ^ n := h2
  rwa [Nat.mod_eq_of_lt (hy1 n)] at h5

theorem cont {p : ℕ} (hp : IsPrimeNat p) (x : PadicInt p) (hx : IsPadicUnit p x) :
    IsContinuousUnramChar hp.1 x := by
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · refine ext' fun n => eq_of_modEq n ?_
    refine (pow_digit _ _ _ _).trans ?_
    rw [pow_add]
    exact (((mul_digit _ _ _ n)).trans ((pow_digit _ _ _ _).mul (pow_digit _ _ _ _))).symm
  · obtain ⟨y, hy⟩ := exists_inv hp.1 hx
    refine ⟨y, ext' fun n => hy n, ext' fun n => ?_⟩
    have := hy n
    rw [mul_comm] at this
    exact this
  · intro n hn a b hab
    have hpp : p.Prime := Nat.prime_def.2 hp
    have ht : totientPow p n = Nat.totient (p ^ n) := by
      rw [Nat.totient_prime_pow hpp hn, totientPow, if_neg (by omega), mul_comm]
    rw [ht] at hab
    have key : ∀ c, x.digit n ^ c ≡ x.digit n ^ (c % Nat.totient (p ^ n)) [MOD p ^ n] := by
      intro c
      conv_lhs => rw [← Nat.div_add_mod c (Nat.totient (p ^ n)), pow_add, pow_mul]
      have := ((Nat.ModEq.pow_totient (coprime_digit hx n)).pow
        (c / Nat.totient (p ^ n))).mul_right (x.digit n ^ (c % Nat.totient (p ^ n)))
      simpa using this
    apply eq_of_modEq
    refine (pow_digit _ _ _ _).trans ((key a).trans ?_)
    rw [hab]
    exact (key b).symm.trans (pow_digit _ _ _ _).symm

def E : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: r, a => c + a * E r a

noncomputable def Q : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: r => Polynomial.C c + Polynomial.X * Q r

def S : List ℤ → ℕ
  | [] => 0
  | c :: r => c.natAbs + S r

theorem Q_eval (cs : List ℤ) (a : ℤ) : (Q cs).eval a = E cs a := by
  induction cs with
  | nil => simp [Q, E]
  | cons c r ih => simp [Q, E, ih]

theorem Q_zero (cs : List ℤ) (h : Q cs = 0) : ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp
  | cons c r ih =>
    have h0 : c = 0 := by
      have := congrArg (fun q => Polynomial.coeff q 0) h
      simpa [Q] using this
    have h1 : Q r = 0 := by
      rw [Q, h0] at h
      simpa using h
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h0
    · exact ih h1 d hd

theorem E_bound (cs : List ℤ) (a : ℕ) (ha : 1 ≤ a) :
    (E cs a).natAbs ≤ S cs * a ^ cs.length := by
  induction cs with
  | nil => simp [E]
  | cons c r ih =>
    have h1 : (E (c :: r) a).natAbs ≤ c.natAbs + a * (E r a).natAbs := by
      rw [E]
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : 1 ≤ a ^ (r.length + 1) := Nat.one_le_pow _ _ ha
    have h3 := Nat.mul_le_mul_left a ih
    have h4 := Nat.mul_le_mul_left c.natAbs h2
    rw [S, List.length_cons]
    calc _ ≤ _ := h1
      _ ≤ c.natAbs * a ^ (r.length + 1) + a * (S r * a ^ r.length) := by omega
      _ = _ := by ring

theorem eval_digit {p : ℕ} (hp : 2 ≤ p) (x : PadicInt p) (n : ℕ) (cs : List ℤ) :
    (((evalPolyPadic hp cs x).digit n : ℕ) : ℤ) ≡ E cs (x.digit n) [ZMOD ((p ^ n : ℕ) : ℤ)] := by
  induction cs with
  | nil => exact Int.ModEq.refl _
  | cons c r ih =>
    have h1 : (evalPolyPadic hp (c :: r) x).digit n ≡
        (zOfInt p hp c).digit n + x.digit n * (evalPolyPadic hp r x).digit n [MOD p ^ n] :=
      (Nat.mod_modEq _ _).trans ((mul_digit hp _ _ n).add_left _)
    have h2 := Int.natCast_modEq_iff.2 h1
    refine h2.trans ?_
    rw [Nat.cast_add, Nat.cast_mul, E]
    refine Int.ModEq.add ?_ (ih.mul_left _)
    have hpos : 0 < p ^ n := Nat.pow_pos (by omega)
    have h3 := Int.emod_nonneg c (by exact_mod_cast hpos.ne' : ((p ^ n : ℕ) : ℤ) ≠ 0)
    change (((c % ((p ^ n : ℕ) : ℤ)).toNat : ℕ) : ℤ) ≡ c [ZMOD _]
    rw [Int.toNat_of_nonneg h3]
    exact Int.mod_modEq _ _

theorem E_congr (cs : List ℤ) {a b m : ℤ} (h : a ≡ b [ZMOD m]) : E cs a ≡ E cs b [ZMOD m] := by
  induction cs with
  | nil => exact Int.ModEq.refl _
  | cons c r ih => exact (h.mul ih).add_left c

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem part_congr (p k n : ℕ) (h : k ≤ n) :
    liouvillePartial p n ≡ liouvillePartial p k [MOD p ^ (k+1).factorial] := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ n hn ih =>
    rw [liouvillePartial, fact_eq]
    have h1 : p ^ (n+1).factorial ≡ 0 [MOD p ^ (k+1).factorial] :=
      (Nat.modEq_zero_iff_dvd).2 (pow_dvd_pow p (Nat.factorial_le (by omega)))
    simpa using ih.add h1

theorem part_pos (p k : ℕ) : 1 ≤ liouvillePartial p k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [liouvillePartial]; omega

theorem part_bound (p k : ℕ) (hp : 2 ≤ p) : liouvillePartial p k ≤ p ^ (k.factorial + 1) := by
  induction k with
  | zero => exact Nat.one_le_pow _ _ (by omega)
  | succ k ih =>
    rw [liouvillePartial, fact_eq]
    have h1 : liouvillePartial p k ≤ p ^ (k+1).factorial := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Nat.one_le_pow _ _ (by omega)
      · refine ih.trans (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.factorial_pos k
        rw [Nat.factorial_succ]
        nlinarith
    rw [pow_succ]
    nlinarith

theorem transc {p : ℕ} (hp : 2 ≤ p) : ¬ IsAlgebraicOverQ hp (padicLiouville p hp) := by
  rintro ⟨cs, ⟨c, hc, hc0⟩, h⟩
  apply hc0
  refine Q_zero cs ?_ c hc
  have root : ∀ k, S cs + 2 * cs.length ≤ k → E cs (liouvillePartial p k : ℕ) = 0 := by
    intro k hk
    have h1 := eval_digit hp (padicLiouville p hp) (k+1).factorial cs
    rw [h] at h1
    have h2 : (padicLiouville p hp).digit (k+1).factorial ≡ liouvillePartial p k
        [MOD p ^ (k+1).factorial] :=
      (Nat.mod_modEq _ _).trans
        (part_congr p k _ ((Nat.le_succ k).trans (Nat.self_le_factorial _)))
    have h3 := h1.trans (E_congr cs (Int.natCast_modEq_iff.2 h2))
    have h4 : ((p ^ (k+1).factorial : ℕ) : ℤ) ∣ E cs (liouvillePartial p k : ℕ) :=
      Int.modEq_zero_iff_dvd.1 h3.symm
    have h5 := Int.natCast_dvd.1 h4
    apply Int.natAbs_eq_zero.1
    apply Nat.eq_zero_of_dvd_of_lt h5
    have h6 := E_bound cs _ (part_pos p k)
    have h7 := Nat.pow_le_pow_left (part_bound p k hp) cs.length
    have h8 : S cs < p ^ S cs := Nat.lt_pow_self (by omega)
    have h9 : 0 < (p ^ (k.factorial + 1)) ^ cs.length := by positivity
    calc _ ≤ _ := h6
      _ ≤ S cs * (p ^ (k.factorial + 1)) ^ cs.length := Nat.mul_le_mul_left _ h7
      _ < p ^ S cs * (p ^ (k.factorial + 1)) ^ cs.length := Nat.mul_lt_mul_of_pos_right h8 h9
      _ = p ^ (S cs + (k.factorial + 1) * cs.length) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by omega)
        have hf := Nat.factorial_pos k
        rw [Nat.factorial_succ]
        have h10 := Nat.mul_le_mul_right k.factorial hk
        have h11 := Nat.mul_le_mul_left (S cs + cs.length) hf
        nlinarith
  have mono : StrictMono (liouvillePartial p) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [liouvillePartial]
    have : 0 < p ^ fact (k+1) := Nat.pow_pos (by omega)
    omega
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ((liouvillePartial p (k + (S cs + 2 * cs.length)) : ℕ) : ℤ)) ?_ ?_
  · intro a b hab
    have := mono.injective (Int.ofNat.inj hab)
    omega
  · intro k
    change (Q cs).eval _ = 0
    rw [Q_eval]
    exact root _ (by omega)

end OMA.P_mo_340152

open OMA.S_mo_340152 OMA.P_mo_340152 in
theorem OMA.solution : type_of% @OMA.S_mo_340152.main := by
  refine ⟨fun p hp x hx => ⟨hx, cont hp x hx⟩, fun p l hp hl hne => ?_, fun p hp => ?_⟩
  · have hpp : p.Prime := Nat.prime_def.2 hp
    have hll : l.Prime := Nat.prime_def.2 hl
    have hu : IsPadicUnit p (zOfNat p hp.1 l) := by
      change Nat.gcd (l % p ^ 1) p = 1
      rw [pow_one, ← Nat.gcd_rec]
      exact (Nat.coprime_primes hpp hll).2 hne
    refine ⟨hu, cont hp _ hu, ?_⟩
    rintro ⟨m, h | h⟩
    · have h1 : l ∣ p ^ m := h ▸ Dvd.intro _ rfl
      exact hne ((Nat.prime_dvd_prime_iff_eq hll hpp).1 (hll.dvd_of_dvd_pow h1)).symm
    · have h1 := Nat.eq_one_of_mul_eq_one_right h
      have h2 := Nat.eq_one_of_mul_eq_one_right h1
      exact hll.one_lt.ne' h2
  · have hu : IsPadicUnit p (padicLiouville p hp.1) := by
      change Nat.gcd ((1 + p ^ 1) % p ^ 1) p = 1
      rw [pow_one, ← Nat.gcd_rec]
      simp
    exact ⟨hu, cont hp _ hu, transc hp.1⟩

import OMAStatements.S_oeis_a301640

/- Zhi-Wei Sun's witness 5884015571, first formal disproof #98443 and later
certificate #176309. The coprime-divisor test below needs no primality
certificates for the tabulated divisors. Doubling the witness gives an entire
family on which no exponent is represented. -/
namespace DyadicNorm

private abbrev inert (q : ℕ) := q % 8 = 5 ∨ q % 8 = 7

private theorem factor (q : ℕ) (hq : inert q) : ∃ p, p.Prime ∧ p ∣ q ∧ inert p := by
  induction q using induction_on_primes with
  | zero => exact absurd hq (by decide)
  | one => exact absurd hq (by decide)
  | prime_mul p a hp ih =>
    by_cases h : inert p
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    have table : ∀ u v : Fin 8, inert (u.val*v.val) → inert u.val ∨ inert v.val := by decide
    have g := table ⟨p%8, Nat.mod_lt _ (by decide)⟩ ⟨a%8, Nat.mod_lt _ (by decide)⟩
    simp only [inert, Nat.mod_mod] at g h hq
    rw [Nat.mul_mod] at hq
    obtain ⟨r, hr, hd, hb⟩ := ih ((g hq).resolve_left h)
    exact ⟨r, hr, hd.trans (dvd_mul_left _ _), hb⟩

/-- A coprime divisor in either forbidden residue class obstructs a norm. -/
private theorem obstruction (q b x y : ℕ) (hb : q.Coprime b) (hq : inert q)
    (eqn : q*b = x^2 + 2*y^2) : False := by
  obtain ⟨p, hp, hd, h8⟩ := factor q hq
  let : Fact p.Prime := ⟨hp⟩
  have dz := (ZMod.natCast_eq_zero_iff _ p).2 ((hd.trans (dvd_mul_right _ _)) : p ∣ q*b)
  rw [eqn] at dz
  push_cast at dz
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hn]
      linear_combination -dz
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by unfold inert at h8; omega)).mp hs
    unfold inert at h8
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using dz
  obtain ⟨u, rfl⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hx
  obtain ⟨v, rfl⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hy
  have hd2 : p^2 ∣ q*b := ⟨u^2+2*v^2, by rw [eqn]; ring⟩
  obtain ⟨t, ht⟩ := ((hb.coprime_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right hd2
  have oddSquare : p^2%8=1 := by
    unfold inert at h8
    rw [Nat.pow_mod]; rcases h8 with h|h <;> rw [h]
  have ht8 : inert t := by
    unfold inert at hq ⊢
    rwa [ht, Nat.mul_mod, oddSquare, one_mul, Nat.mod_mod] at hq
  have htpos : 0 < t := by unfold inert at ht8; omega
  have smaller : t < q := by rw [ht]; exact lt_mul_of_one_lt_left htpos (by nlinarith [hp.two_le])
  have scaled : p^2*(t*b) = p^2*(u^2+2*v^2) := by rw [ht] at eqn; linear_combination eqn
  exact obstruction t b u v (hb.coprime_dvd_left ⟨p^2, by rw [ht, mul_comm]⟩) ht8
    (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) scaled)
termination_by q

private abbrev seed : ℕ := 11768031142
private def divisors : List ℕ := [2749,383] ++ [277, 5, 13, 23, 91583, 5, 23869, 53, 43319, 5, 229309, 797, 47, 5, 13, 71, 13067743052389, 51239, 112621, 19853, 37, 5, 18661, 60029, 233183, 5, 13, 6053, 1117, 5, 15287, 1061, 853, 5, 1213, 47, 23, 57269, 13, 12238968167, 1093, 5, 181, 204391124279, 61, 5, 36781, 23, 109, 5, 13, 389, 311, 5, 373, 317591, 37, 701, 23, 53, 8293, 5, 13, 4390281887]

private theorem seed_fails (k x y : ℕ) (eqn : seed^2 = 3*2^k + x^2 + 2*y^2) : False := by
  have hk : k < 66 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    change 73786976294838206464 ≤ 2^k at hpow
    change 138486556959081824164 = _ at eqn
    omega
  let r := seed^2 - 3*2^k
  let q := divisors.getD k 0
  have table : ∀ i : Fin 66, let m := seed^2 - 3*2^i.val
                             let d := divisors.getD i.val 0
                             (d % 8 = 5 ∨ d % 8 = 7) ∧ d ∣ m ∧ d.Coprime (m/d) := by decide +kernel
  obtain ⟨h8, hd, hc⟩ := table ⟨k,hk⟩
  apply obstruction q (r/q) x y hc h8
  rw [Nat.mul_div_cancel' hd]
  dsimp [r]; omega

private theorem family (t k x y : ℕ) : (seed*2^t)^2 ≠ 3*2^k + x^2 + 2*y^2 := by
  induction t generalizing k x y with
  | zero => simpa using seed_fails k x y
  | succ t ih =>
    let a := seed*2^t
    intro he
    change (seed*2^(t+1))^2 = _ at he
    rw [pow_succ 2 t, ← mul_assoc] at he
    change (a*2)^2 = _ at he
    have ha : a%2=0 := by dsimp [a,seed]; omega
    have table : ∀ a x y z : Fin 16, a.val%2=0 →
        ((a.val*2)^2)%16 = (3*z.val+x.val^2+2*y.val^2)%16 →
        z.val ≠ 1 ∧ z.val ≠ 2 ∧ (z.val%4=0 → x.val%2=0 ∧ y.val%2=0) := by decide +kernel
    have cong : ((a%16*2)^2)%16 = (3*(2^k%16)+(x%16)^2+2*(y%16)^2)%16 := by
      calc
        _ ≡ (a*2)^2 [MOD 16] := ((Nat.mod_modEq a 16).mul_right 2).pow 2
        _ = _ := he
        _ ≡ _ [MOD 16] := ((((Nat.mod_modEq (2^k) 16).mul_left 3).add
          ((Nat.mod_modEq x 16).pow 2)).add (((Nat.mod_modEq y 16).pow 2).mul_left 2)).symm
    obtain ⟨h1,h2,h4⟩ := table ⟨a%16,by omega⟩ ⟨x%16,by omega⟩ ⟨y%16,by omega⟩
      ⟨2^k%16,by omega⟩ (by dsimp; omega) cong
    cases k with
    | zero => exact h1 rfl
    | succ k => cases k with
      | zero => exact h2 rfl
      | succ k =>
        rw [pow_succ 2 (k+1), pow_succ 2 k] at he
        obtain ⟨hx,hy⟩ := h4 (by
          change (2^(k+1+1)%16)%4 = 0
          rw [pow_succ 2 (k+1), pow_succ 2 k]; omega)
        have ex : x = 2*(x/2) := by dsimp at hx; omega
        have ey : y = 2*(y/2) := by dsimp at hy; omega
        apply ih k (x/2) (y/2)
        change a^2 = _
        conv at he => rhs; rw [ex,ey]
        nlinarith only [he]

private abbrev original : ℕ := 5884015571

theorem no_rep (t k : ℕ) : ¬ OMA.S_oeis_a301640.Rep (original*2^t) k := by
  rintro ⟨x,y,h⟩
  have scaled : ((seed : ℤ)*2^t)^2 = 3*2^(k+2)+(2*|x|)^2+2*(2*|y|)^2 := by
    push_cast at h
    change ((original : ℤ)*2^t)^2 - 3*2^k = x^2+2*y^2 at h
    rw [mul_pow (2:ℤ) |x|, mul_pow (2:ℤ) |y|, sq_abs, sq_abs, pow_add]
    change (((2*original : ℕ) : ℤ)*2^t)^2 = _
    push_cast
    linear_combination 4*h
  apply family t (k+2) (2*x.natAbs) (2*y.natAbs)
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at scaled
  exact_mod_cast scaled

theorem infinitely_many : {n : ℕ | ∀ k, ¬ OMA.S_oeis_a301640.Rep n k}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  exact ⟨original*2^B, no_rep B,
    (Nat.lt_two_pow_self (n := B)).trans_le (Nat.le_mul_of_pos_left _ (by decide))⟩

/-- The second conjunct of the formal statement holds on this same subsequence. -/
theorem upper_subsequence (ε : ℝ) :
    {n : ℕ | ∀ k : ℕ, OMA.S_oeis_a301640.Rep n k → (k : ℝ) < ε*Real.log n}.Infinite :=
  infinitely_many.mono fun _ hn k hk => (hn k hk).elim

end DyadicNorm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301640.main) := by
  intro claim
  obtain ⟨n, hn, hlarge⟩ := Set.infinite_iff_exists_gt.mp DyadicNorm.infinitely_many 2
  obtain ⟨k,hk,_⟩ := claim.1 n hlarge
  exact hn k hk

import OMAReductions.R_oeis_a114784_R1_H2_R1
import Mathlib
set_option maxRecDepth 8192 in
section
set_option maxHeartbeats 3200000 in
section


/-! A Pocklington certificate for the prime obtained from 204 twos and 17.
The factor data come from FactorDB, and all products, coprimalities and modular
powers are checked by the Lean kernel. The underlying Lucas order argument
is adapted from the A239214 certification and the A109132.R1.H1 proof. -/
namespace A114784Certificate

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPow f (a * a % m) (e / 2) m
    else a * modPow f (a * a % m) (e / 2) m % m

theorem modPow_eq (f a e m : ℕ) : modPow f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPow]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

private def partF (L : List (ℕ × ℕ)) := (L.map fun b => b.1^b.2).prod

private theorem factorOrder {G : Type*} [Monoid G] {z : G} {F E : ℕ}
    (hprod : F ∣ E) (hfull : z^E=1)
    (obs : ∀ r : ℕ, r.Prime → r∣F → z^(E/r)≠1) : F ∣ orderOf z := by
  obtain ⟨d,hd⟩ := orderOf_dvd_iff_pow_eq_one.mpr hfull
  have cop : F.Coprime d := by
    apply Nat.coprime_of_dvd'
    intro r hr hrF hrd
    obtain ⟨e,he⟩ := hrd
    have heq : E = r*(orderOf z * e) := by rw [hd,he];ring
    apply False.elim
    apply obs r hr hrF
    rw [heq,Nat.mul_div_cancel_left _ hr.pos]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_right _ _)
  exact cop.dvd_of_dvd_mul_right (hd ▸ hprod)
private def checkLucas (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (partF L ∣ p-1 ∧ p < (partF L)^2) &&
    decide (modPow 700 a (p-1) p = 1) &&
    L.all fun x => decide ((modPow 700 a ((p-1)/x.1) p + (p-1)).Coprime p)

private theorem primeFromLucas (p a : ℕ) (L : List (ℕ × ℕ)) (hc : checkLucas p a L = true)
    (hp : 1<p) (hL : ∀ x∈L, x.1.Prime) : p.Prime := by
  simp only [checkLucas,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,modPow_eq] at hc
  obtain ⟨⟨⟨hF,hs⟩,hfull⟩,hpart⟩ := hc
  by_contra hn
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q∣p := Nat.minFac_dvd _
  letI : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := a
  have castmod (x : ℕ) : ((x%p : ℕ) : ZMod q)=(x : ZMod q) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    exact Nat.mod_mod_of_dvd _ hqp
  have hpow : z^(p-1) = 1 := by
    rw [show z^(p-1) = ((a^(p-1):ℕ):ZMod q) by simp [z],← castmod _,hfull]
    simp
  have hobs (r : ℕ) (hr : r.Prime) (hrF : r∣partF L) : z^((p-1)/r)≠1 := by
    intro he
    obtain ⟨b,hb,hdiv⟩ := (Prime.dvd_prod_iff hr.prime).mp hrF
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    have eqr := (Nat.prime_dvd_prime_iff_eq hr (hL x hx)).mp (hr.dvd_of_dvd_pow hdiv)
    subst r
    have hpz : (p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p q).mpr hqp
    have hv : ((((a^((p-1)/x.1))%p+(p-1):ℕ) : ZMod q)) = 0 := by
      rw [Nat.cast_add,castmod _,Nat.cast_pow,Nat.cast_sub (show 1 ≤ p by omega),hpz,Nat.cast_one]
      change z^((p-1)/x.1) + (0-1)=0
      rw [he];ring
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp hv) hqp (hpart x hx)
  have hoff := factorOrder hF hpow hobs
  have hpos : 0<orderOf z :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1,by omega,hpow⟩)
  have hcard : orderOf z ≤ q := by simpa [ZMod.card] using (orderOf_le_card_univ (x:=z))
  have hb := (Nat.le_of_dvd hpos hoff).trans hcard
  have hbs := Nat.mul_self_le_mul_self hb
  have hsmall : q^2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  nlinarith only [hsmall,hbs,hs]


private theorem cert0 : Nat.Prime 11 := by
  decide

private theorem cert1 : Nat.Prime 83 := by
  decide

private theorem cert2 : Nat.Prime 151 := by
  decide

private theorem cert3 : Nat.Prime 1511 := by
  apply primeFromLucas 1511 2 [(151, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert2

private theorem cert4 : Nat.Prime 3023 := by
  apply primeFromLucas 3023 2 [(1511, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert3

private theorem cert5 : Nat.Prime 29 := by
  decide

private theorem cert6 : Nat.Prime 73 := by
  decide

private theorem cert7 : Nat.Prime 334487 := by
  apply primeFromLucas 334487 2 [(29, 1), (73, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact cert5
  · exact cert6

private theorem cert8 : Nat.Prime 10629592223430188772061 := by
  apply primeFromLucas 10629592223430188772061 2 [(11, 1), (83, 1), (3023, 1), (334487, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact cert0
  · exact cert1
  · exact cert4
  · exact cert7

private theorem cert9 : Nat.Prime 125666129758763237501585403112546423 := by
  apply primeFromLucas 125666129758763237501585403112546423 2 [(10629592223430188772061, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert8

private theorem cert10 : Nat.Prime 1205279684448647815045630801013224923842299 := by
  apply primeFromLucas 1205279684448647815045630801013224923842299 2 [(125666129758763237501585403112546423, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert9

private theorem cert11 : Nat.Prime 306963040594750522831451343663650150054004393919 := by
  apply primeFromLucas 306963040594750522831451343663650150054004393919 2 [(1205279684448647815045630801013224923842299, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert10

private theorem cert12 : Nat.Prime 2 := by
  decide

private theorem cert13 : Nat.Prime 5 := by
  decide

private theorem cert14 : Nat.Prime 13 := by
  decide

private theorem cert15 : Nat.Prime 59 := by
  decide

private theorem cert16 : Nat.Prime 1601261 := by
  apply primeFromLucas 1601261 2 [(59, 2)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert15

private theorem cert17 : Nat.Prime 4124026842023969909081 := by
  apply primeFromLucas 4124026842023969909081 3 [(2, 3), (5, 1), (13, 1), (83, 1), (1601261, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert1
  · exact cert16

private theorem cert18 : Nat.Prime 6525721284819388509446454188027 := by
  apply primeFromLucas 6525721284819388509446454188027 2 [(4124026842023969909081, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert17

private theorem cert19 : Nat.Prime 22149068075788613288905380195757825187 := by
  apply primeFromLucas 22149068075788613288905380195757825187 2 [(6525721284819388509446454188027, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert18

private theorem cert20 : Nat.Prime 26093395160339721542576274761129564666234887651 := by
  apply primeFromLucas 26093395160339721542576274761129564666234887651 2 [(22149068075788613288905380195757825187, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert19

private theorem cert21 : Nat.Prime 713863104796574101961801724914982630138854056356059 := by
  apply primeFromLucas 713863104796574101961801724914982630138854056356059 2 [(26093395160339721542576274761129564666234887651, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert20

private theorem cert22 : Nat.Prime 1000559094040135820198884839261538634194179511637328567109 := by
  apply primeFromLucas 1000559094040135820198884839261538634194179511637328567109 2 [(713863104796574101961801724914982630138854056356059, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact cert21

private theorem cert23 : Nat.Prime 22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222217 := by
  apply primeFromLucas 22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222217 2 [(306963040594750522831451343663650150054004393919, 1), (1000559094040135820198884839261538634194179511637328567109, 1)] (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact cert11
  · exact cert22

theorem prefixedPrime : OMA.S_oeis_a114784.HasPrime 7 := by
  have h : OMA.S_oeis_a114784.prime 7 = 17 :=
    OMA.R_oeis_a114784_R1_H2_R1.prime_eq 7 17 (by decide) (by decide) (by decide)
  refine ⟨204, by decide, ?_⟩
  rw [h]
  exact cert23

end A114784Certificate

theorem OMA.solution : OMA.R_oeis_a114784_R1_H2_R1.H1 := A114784Certificate.prefixedPrime

end
end

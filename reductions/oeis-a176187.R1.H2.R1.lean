import OMAReductions.R_oeis_a176187_R1

-- Reduction oeis-a176187.R1.H2.R1 of step oeis-a176187.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a176187_R1_H2_R1


open OMA.S_oeis_a176187

def H1 : Prop := ∀ start : ℕ, ∃ B : ℕ, ∀ t p e : ℕ,
    f (f^[t] start) ≤ f^[t] start →
    p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → 2 ≤ e →
    p^e = 2*f (f^[t] start)+1 → f (f (f^[t] start)) = (p^e).totient → p^e ≤ B

def H2 : Prop := ∀ start : ℕ, ∃ B : ℕ, ∀ t p : ℕ,
    let r := 2*(f^[t] start)+1
    r.Prime → r % 8 = 5 → f (f^[t] start) = r-1 →
    p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → p^2+1 = 2*r →
    f (r-1) = (p^2).totient → p^2 ≤ B

lemma not_square {p k x : ℕ} (hp : p.Prime) (po : 3 ≤ p) (hk : 1 ≤ k) (xo : Odd x)
    (eq : x^2 = 2*(p^k*(p-1))+1) : False := by
  have lp : p ≤ p^k := by simpa using Nat.pow_le_pow_right hp.pos hk
  have xp : 1 < x := by
    by_contra! h
    have : 0 < p^k*(p-1) := Nat.mul_pos (by omega) (by omega)
    interval_cases x <;> norm_num at eq
    omega
  have lt : x+1 < 2*p^k := by
    have a := Nat.mul_le_mul_left (p^k) (show p-1 ≤ p^k-1 by omega)
    have b : p^k-1+1 = p^k := by omega
    by_contra! h
    nlinarith [congrArg (fun z => p^k*z) b, Nat.mul_le_mul h h]
  have d : p^k ∣ (x-1)*(x+1) := by
    refine ⟨2*(p-1), ?_⟩
    have t : x-1+1 = x := by omega
    nlinarith [congrArg (fun z => z*(x+1)) t]
  have nd (a : ℕ) (pos : 0 < a) (sm : a < 2*p^k) (ev : Even a) : ¬p^k ∣ a := by
    rintro ⟨y,rfl⟩
    have : y = 1 := by
      by_cases h : y = 0
      · simp [h] at pos
      by_contra hy
      nlinarith [Nat.mul_le_mul_left (p^k) (show 2 ≤ y by omega)]
    rw [this,mul_one] at ev
    obtain ⟨i,hi⟩ := ev
    obtain ⟨j,hj⟩ := (show Odd (p^k) from (hp.odd_of_ne_two (by omega)).pow)
    omega
  obtain ⟨a,ha⟩ := xo
  have n1 := nd (x+1) (by omega) lt ⟨a+1,by omega⟩
  have n2 := nd (x-1) (by omega) (by omega) ⟨a,by omega⟩
  apply n1
  apply Nat.Coprime.dvd_of_dvd_mul_left _ d
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro e
  have h : ¬p ∣ x+1 := by
    intro j
    have h2 := Nat.dvd_sub j e
    rw [show x+1-(x-1)=2 by omega] at h2
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  exact n2 (((hp.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_right d)

lemma exponent_two {r p e : ℕ} (hr : r.Prime) (rr : r%8=3 ∨ r%8=5)
    (hp : p.Prime) (po : p%8=3 ∨ p%8=5) (he : 2 ≤ e)
    (eq : p^e + 1 = 2*r) : e = 2 ∧ r%8=5 := by
  have h : Odd p := hp.odd_of_ne_two (by omega)
  have aux (z b : ℕ) (zb : Odd z) (bo : Odd b) (y : z^b+1=2*r) (hz : 2 ≤ z) : b = 1 := by
    have hd : z+1 ∣ z^b+1 := by
      have hd' := bo.add_dvd_pow_add_pow (z:ℤ) 1
      rw [one_pow] at hd'
      exact_mod_cast hd'
    obtain ⟨a,ha⟩ := zb
    obtain ⟨c,hc⟩ := hd
    have hdiv : a+1 ∣ r := ⟨c, by nlinarith⟩
    have hzr := (Nat.dvd_prime hr).mp hdiv
    by_contra hn
    have hb := Nat.pow_le_pow_right (show 0 < z by omega) (show 2 ≤ b by
      obtain ⟨u,hu⟩ := bo
      omega)
    rcases hzr with hzr | hzr
    · omega
    · nlinarith
  rcases Nat.even_or_odd e with ⟨b,hb⟩|ho
  · rw [hb,← two_mul,pow_mul] at eq
    have bOdd : Odd b := by
      rcases Nat.even_or_odd b with ⟨c,hc⟩|hh
      · rw [hc,← two_mul,pow_mul] at eq
        have hh : (p^2)^2 % 16 = 1 := by
          rw [← pow_mul, Nat.pow_mod]
          have t : p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 11 ∨ p % 16 = 13 := by omega
          rcases t with t|t|t|t <;> rw [t]
        have hh' : ((p^2)^2)^c % 16 = 1 := by rw [Nat.pow_mod,hh,one_pow]; decide
        omega
      · exact hh
    have ht := aux (p^2) b h.pow bOdd eq (by nlinarith [hp.two_le])
    subst b
    rw [pow_one] at eq
    have h9 : p^2%16 = 9 := by
      rw [Nat.pow_mod]
      have t : p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 11 ∨ p % 16 = 13 := by omega
      rcases t with t|t|t|t <;> rw [t]
    omega
  · have := aux p e h ho eq hp.two_le
    omega

lemma transition {r k p e : ℕ} (hr : r.Prime) (rr : r%8=3 ∨ r%8=5) (hk : 1 ≤ k)
    (hp : p.Prime) (po : p%8=3 ∨ p%8=5)
    (eq : p^e = 2*(r^k*(r-1))+1) : r%8=3 ∧ p%8=5 := by
  rcases Nat.even_or_odd e with ⟨u,hu⟩|⟨u,hu⟩
  · rw [hu,← two_mul u,mul_comm 2 u,pow_mul] at eq
    exact (not_square hr (by omega) hk (hp.odd_of_ne_two (by omega)).pow eq).elim
  have pe : p^e % 8 = p%8 := by
    have ps : p^2 % 8 = 1 := by
      rw [Nat.pow_mod]
      rcases po with h|h <;> rw [h]
    rw [hu,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (p^2),ps,one_pow,show (1:ℕ)%8=1 by decide,one_mul,Nat.mod_mod]
  have ev : 2 ∣ r-1 := by omega
  have := dvd_mul_of_dvd_right ev (r^k)
  have h5 : p%8=5 := by omega
  refine ⟨?_,h5⟩
  by_contra h
  have d : 4 ∣ r-1 := by omega
  have := dvd_mul_of_dvd_right d (r^k)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a176187_R1.H2 := by
  intro ha hb start
  obtain ⟨A,hA⟩ := ha start
  obtain ⟨B,hB⟩ := hb start
  let M := A+B+2*start+1
  have z : f 0 = 1 := by
    change orderOf (2 : ZMod 1) = 1
    rw [show (2 : ZMod 1) = 1 from Subsingleton.elim _ _, orderOf_one]
  have bound (t p e : ℕ) (hp : p.Prime) (po : p%8=3 ∨ p%8=5) (he : 2 ≤ e)
      (eq : p^e = 2*(f^[t] start)+1) (full : f (f^[t] start) = (p^e).totient) :
      p^e ≤ M ∨ (p%8=5 ∧ p^e ≤ 2*M+1) := by
    induction t generalizing p e with
    | zero =>
      rw [Function.iterate_zero_apply] at eq
      left
      unfold M
      omega
    | succ t ih =>
      rw [Function.iterate_succ_apply'] at eq full
      by_cases small : f (f^[t] start) ≤ f^[t] start
      · have := hA t p e small hp po he eq full
        left
        unfold M
        omega
      have pos : 0 < f^[t] start := by
        by_contra! h
        rw [show f^[t] start = 0 by omega,z] at eq
        have := Nat.pow_le_pow_right hp.pos he
        nlinarith [hp.two_le]
      obtain ⟨hord,r,a,hr,rr,ha,form⟩ :=
        OMA.R_oeis_a176187_R1.strictIncrease_shape pos (by omega)
      rw [form] at hord
      by_cases one : a = 1
      · rw [one,pow_one,Nat.totient_prime hr] at hord
        rw [one,pow_one] at form
        have h2 : p^e+1 = 2*r := by have := hr.two_le; omega
        obtain ⟨ee,r5⟩ := exponent_two hr rr hp po he h2
        subst e
        rw [hord] at full
        have hv := hB t p
        rw [form] at hv
        have := hv hr r5 hord hp po h2 full
        left
        unfold M
        omega
      have u := ih r a hr rr (by omega) form.symm hord
      have ht : p^e = 2*(r^(a-1)*(r-1))+1 := by
        rw [eq,hord,Nat.totient_prime_pow hr ha]
      obtain ⟨r3,p5⟩ := transition hr rr (by omega : 1 ≤ a-1) hp po ht
      have hle := Nat.totient_le (r^a)
      right
      exact ⟨p5, by omega⟩
  refine ⟨2*M+1, ?_⟩
  intro t p e hp po he eq full
  have := bound t p e hp po he eq full
  omega

end OMA.R_oeis_a176187_R1_H2_R1

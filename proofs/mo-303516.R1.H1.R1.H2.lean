import OMAReductions.R_mo_303516_R1_H1_R1

/-!
# Completing the odd range m < 4φ(m) of Sun's congruence
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Write F = φ(m) and Wᵢ = m + F / 2ⁱ. By the parent classification
W₀ = 9^a and W₁ = (5^b 7^c)², and 256 divides F.

For d = 4 or 8, a prime divisor p > 4d of m + F/d gives the solution
n = (p−1)F/d − m. Indeed, p divides n and hence p−1 divides φ(n).
Otherwise quadratic residues and the common residue of the Wᵢ modulo 8
give W₂ = 33·121^u·169^v and W₃ = 25^x·289^y. Since W₃ is a square,
4W₃ + 3W₀ = 7W₁ modulo 5 forces b = 0.

All six bases have order dividing 36 modulo M = 32·19·37·73.
No four such terms can be equal modulo 32 while satisfying
2W₂ + W₀ = 3W₁ and 4W₃ + 3W₀ = 7W₁ modulo M.
The kernel first checks necessary square conditions modulo 19, 37, 73
to keep the last search small.
-/

namespace SunClosing

private def M : Nat := 32*19*37*73

private def screen (p X Y : Nat) : Prop :=
  (∃ z : Fin p, (66*z.val^2+X)%p = (3*Y)%p) ∧
  (∃ w : Fin p, (4*w.val^2+3*X)%p = (7*Y)%p)

private instance (p X Y : Nat) : Decidable (screen p X Y) := by
  unfold screen
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certificate :
    ∀ a b : Fin 36,
      let X := 9^a.val
      let Y := 49^b.val
      X%32 = Y%32 → screen 19 X Y → screen 37 X Y → screen 73 X Y →
      (∀ u v : Fin 36,
        let Z := 33*121^u.val*169^v.val
        Z%32 = Y%32 → (2*Z+X)%M ≠ (3*Y)%M) ∨
      (∀ x y : Fin 36,
        let W := 25^x.val*289^y.val
        W%32 = Y%32 → (4*W+3*X)%M ≠ (7*Y)%M) := by
  decide +kernel

private theorem period (t n : ℕ) (h : t^36 ≡ 1 [MOD M]) :
    t^(n%36) ≡ t^n [MOD M] := by
  have r := ((h.pow (n/36)).symm).mul_left (t^(n%36))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at r
  exact r

private theorem screen_of {p X Y U V z w : ℕ} (hp : 0 < p) (hx : X ≡ U [MOD p])
    (hy : Y ≡ V [MOD p]) (hz : 66*z^2+U = 3*V) (hw : 4*w^2+3*U = 7*V) :
    screen p X Y := by
  constructor
  · refine ⟨⟨z%p, Nat.mod_lt _ hp⟩, ?_⟩
    have a := (((Nat.mod_modEq z p).pow 2).mul_left 66).add hx
    rw [hz] at a
    exact a.trans (hy.symm.mul_left 3)
  · refine ⟨⟨w%p, Nat.mod_lt _ hp⟩, ?_⟩
    have a := (((Nat.mod_modEq w p).pow 2).mul_left 4).add (hx.mul_left 3)
    rw [hw] at a
    exact a.trans (hy.symm.mul_left 7)

private theorem incompatible (a b u v x y : ℕ)
    (hz : 2*(33*121^u*169^v)+9^a = 3*49^b)
    (hw : 4*(25^x*289^y)+3*9^a = 7*49^b)
    (hr : 9^a%32 = 49^b%32)
    (rz : 33*121^u*169^v%32 = 49^b%32)
    (rw' : 25^x*289^y%32 = 49^b%32) : False := by
  have ha := period 9 a (by decide)
  have hb := period 49 b (by decide)
  have hz' := ((period 121 u (by decide)).mul_left 33).mul (period 169 v (by decide))
  have hw' := (period 25 x (by decide)).mul (period 289 y (by decide))
  have h32 : 32 ∣ M := by decide
  have ok : 9^(a%36)%32 = 49^(b%36)%32 :=
    (ha.of_dvd h32).trans (Nat.ModEq.trans hr (hb.of_dvd h32).symm)
  have look (p : ℕ) (pos : 0 < p) (dv : p ∣ M) : screen p (9^(a%36)) (49^(b%36)) := by
    apply screen_of (z := 11^u*13^v) (w := 5^x*17^y) pos (ha.of_dvd dv) (hb.of_dvd dv)
    · rw [mul_pow, pow_right_comm, pow_right_comm 13, show 11^2 = (121:ℕ) by decide,
        show 13^2 = (169:ℕ) by decide, ← hz]
      ring
    · rw [mul_pow, pow_right_comm, pow_right_comm 17, show 5^2 = (25:ℕ) by decide,
        show 17^2 = (289:ℕ) by decide, hw]
  rcases certificate ⟨a%36, by omega⟩ ⟨b%36, by omega⟩ ok
      (look 19 (by decide) (by decide)) (look 37 (by decide) (by decide))
      (look 73 (by decide) (by decide)) with excl | excl
  · have eq := (hz'.mul_left 2).add ha
    rw [hz] at eq
    exact excl ⟨u%36, by omega⟩ ⟨v%36, by omega⟩
      ((hz'.of_dvd h32).trans (Nat.ModEq.trans rz (hb.of_dvd h32).symm))
      (eq.trans (hb.symm.mul_left 3))
  · have eq := (hw'.mul_left 4).add (ha.mul_left 3)
    rw [hw] at eq
    exact excl ⟨x%36, by omega⟩ ⟨y%36, by omega⟩
      ((hw'.of_dvd h32).trans (Nat.ModEq.trans rw' (hb.of_dvd h32).symm))
      (eq.trans (hb.symm.mul_left 7))

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

/-- A prime divisor of m + φ(m)/d exceeding 4d gives a witness. -/
private theorem shifted {m d p : ℕ} (lt : m < 4*m.totient)
    (test : ∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime)
    (hd : d ∣ m.totient) (pr : p.Prime) (dv : p ∣ m+m.totient/d) (big : 4*d < p) :
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient := by
  let u := m.totient/d
  have uf : d*u = m.totient := Nat.mul_div_cancel' hd
  have size : m < (p-1)*u := by
    have h := Nat.mul_le_mul_right u (by omega : 4*d ≤ p-1)
    rw [mul_assoc, uf] at h
    omega
  let n := (p-1)*u - m
  have eq : m+n = (p-1)*u := by dsimp [n]; omega
  have pn : p ∣ n := by
    have h := Nat.dvd_sub (dvd_mul_right p u) dv
    change p ∣ p*u-(m+u) at h
    rwa [show n = p*u-(m+u) by dsimp [n]; rw [Nat.sub_mul, one_mul]; omega]
  have dw : m+n ∣ m.totient*n.totient := by
    rw [eq, mul_comm (p-1), ← Nat.totient_prime pr]
    exact Nat.mul_dvd_mul (show u ∣ m.totient from ⟨d, by rw [mul_comm, uf]⟩)
      (Nat.totient_dvd_of_dvd pn)
  refine ⟨n, by omega, ?_, dw⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dw
  exact test (m+n) raw (by omega) (by simpa using prime)

private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]

private theorem smooth (A B w : ℕ) (positive : 0 < w)
    (factors : ∀ p : ℕ, p.Prime → p ∣ w → p = A ∨ p = B) :
    ∃ b c : ℕ, w = A^b*B^c := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w = 1
    · exact ⟨0, 0, by simpa⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
    have dich := factors p hp dvd
    obtain ⟨t, rfl⟩ := dvd
    have pos : 0 < t := Nat.pos_of_mul_pos_left positive
    have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    obtain ⟨b, c, he⟩ := ih t lt pos (fun q hq d => factors q hq (dvd_mul_of_dvd_right d _))
    rcases dich with e | e
    · exact ⟨b+1, c, by rw [he, e, pow_succ]; ring⟩
    · exact ⟨b, c+1, by rw [he, e, pow_succ]; ring⟩


private theorem primes_two :
    ∀ p : Fin 17, p.val.Prime → p.val ≠ 2 → p.val ≠ 3 →
      ∀ r s : Fin p.val, r.val ≠ 0 →
        r.val^2%p.val = 3*s.val^2%p.val → p.val = 11 ∨ p.val = 13 := by
  decide +kernel

private theorem primes_three :
    ∀ p : Fin 33, p.val.Prime → p.val ≠ 2 → p.val ≠ 3 →
      ∀ r s : Fin p.val, r.val ≠ 0 →
        3*r.val^2%p.val = 7*s.val^2%p.val → p.val = 5 ∨ p.val = 17 := by
  decide +kernel

private theorem shape_two (A B Z : ℕ) (a3 : 3 ∣ A) (a : ∀ p : ℕ, p.Prime → p ∣ A → p = 3)
    (b : B^2%3 = 1) (eq : 2*Z+A^2 = 3*B^2) (rem : Z%8 = 1)
    (small : ∀ p : ℕ, p.Prime → p ∣ Z → p ≤ 16) :
    ∃ u v : ℕ, Z = 33*121^u*169^v := by
  have sq : 9 ∣ A^2 := by rw [pow_two]; exact Nat.mul_dvd_mul a3 a3
  have factor : Z = 3*(Z/3) := by omega
  have facts (p : ℕ) (pr : p.Prime) (dp : p ∣ Z/3) : p = 11 ∨ p = 13 := by
    have dv : p ∣ Z := by rw [factor]; exact dvd_mul_of_dvd_right dp _
    have n2 : p ≠ 2 := by rintro rfl; omega
    have n3 : p ≠ 3 := by rintro rfl; omega
    have lo := pr.pos
    refine primes_two ⟨p, Nat.lt_succ_of_le (small p pr dv)⟩ pr n2 n3
      ⟨A%p,Nat.mod_lt _ lo⟩ ⟨B%p,Nat.mod_lt _ lo⟩
      (fun h => n3 (a p pr (Nat.dvd_of_mod_eq_zero h))) ?_
    have zero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv 2)
    have aux := zero.add (Nat.ModEq.refl (A^2))
    rw [eq,zero_add] at aux
    exact ((Nat.mod_modEq A p).pow 2).trans
      (aux.symm.trans (((Nat.mod_modEq B p).pow 2).mul_left 3).symm)
  obtain ⟨u,v,h⟩ := smooth 11 13 (Z/3) (by omega) facts
  rw [h] at factor
  have red := rem
  rw [factor, Nat.mul_mod, Nat.mul_mod (11^u) (13^v), residue 11 u (by decide),
    residue 13 v (by decide)] at red
  have par : u%2 = 1 ∧ v%2 = 0 := by
    split_ifs at red <;> norm_num at red
    omega
  refine ⟨u/2,v/2,?_⟩
  have uu : 11^u = 121^(u/2)*11 := by
    rw [show 121 = (11:ℕ)^2 by decide, ← pow_mul, ← pow_succ, show 2*(u/2)+1 = u by omega]
  have vv : 13^v = 169^(v/2) := by
    rw [show 169 = (13:ℕ)^2 by decide, ← pow_mul, show 2*(v/2) = v by omega]
  rw [factor, uu, vv]
  ring

private theorem pow_two_mod_three (n : ℕ) (hn : n%3 ≠ 0) : n^2%3 = 1 := by
  rw [pow_two, Nat.mul_mod]
  rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h | h <;> rw [h]

private theorem shape_three (A B W : ℕ) (a : ∀ p : ℕ, p.Prime → p ∣ A → p = 3)
    (b : B^2%3 = 1) (eq : 4*W+3*A^2 = 7*B^2) (rem : W%8 = 1)
    (small : ∀ p : ℕ, p.Prime → p ∣ W → p ≤ 32) :
    ∃ x y : ℕ, W = 25^x*289^y := by
  have r3 : W%3 = 1 := by omega
  have facts (p : ℕ) (pr : p.Prime) (dp : p ∣ W) : p = 5 ∨ p = 17 := by
    have n2 : p ≠ 2 := by rintro rfl; omega
    have n3 : p ≠ 3 := by rintro rfl; omega
    have lo := pr.pos
    refine primes_three ⟨p, Nat.lt_succ_of_le (small p pr dp)⟩ pr n2 n3
      ⟨A%p,Nat.mod_lt _ lo⟩ ⟨B%p,Nat.mod_lt _ lo⟩
      (fun h => n3 (a p pr (Nat.dvd_of_mod_eq_zero h))) ?_
    have zero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dp 4)
    have aux := zero.add (Nat.ModEq.refl (3*A^2))
    rw [eq,zero_add] at aux
    exact (((Nat.mod_modEq A p).pow 2).mul_left 3).trans
      (aux.symm.trans (((Nat.mod_modEq B p).pow 2).mul_left 7).symm)
  obtain ⟨x,y,h⟩ := smooth 5 17 W (by omega) facts
  have red := rem
  rw [h, Nat.mul_mod, residue 5 x (by decide), residue 17 y (by decide)] at red
  have par : x%2 = 0 := by split_ifs at red <;> norm_num at red <;> omega
  have xx : 5^x = 25^(x/2) := by
    rw [show 25 = (5:ℕ)^2 by decide, ← pow_mul, show 2*(x/2) = x by omega]
  have yy : y%2 = 0 := by
    have p : 25^(x/2) ≡ 1 [MOD 3] := by
      simpa using (show 25 ≡ 1 [MOD 3] by decide).pow (x/2)
    have q : 289^(y/2) ≡ 1 [MOD 3] := by
      simpa using (show 289 ≡ 1 [MOD 3] by decide).pow (y/2)
    by_contra hn
    have yodd : 17^y = 289^(y/2)*17 := by
      rw [show 289 = (17:ℕ)^2 by decide, ← pow_mul, ← pow_succ, show 2*(y/2)+1 = y by omega]
    have contra : W ≡ 1*(1*17) [MOD 3] := by rw [h, xx, yodd]; exact p.mul (q.mul_right 17)
    change W%3 = (1*(1*17))%3 at contra
    omega
  refine ⟨x/2,y/2,?_⟩
  rw [h, xx, show 289 = (17:ℕ)^2 by decide, ← pow_mul, show 2*(y/2) = y by omega]
private theorem no_five (A B x y : ℕ) (na : ¬ 5 ∣ A)
    (eq : 4*(25^x*289^y)+3*A^2 = 7*B^2) : ¬ 5 ∣ B := by
  intro h5
  have check : ∀ r s : Fin 5, r.val ≠ 0 → (4*s.val^2+3*r.val^2)%5 ≠ 0 := by decide
  let C := 5^x*17^y
  have sq : C^2 = 25^x*289^y := by
    dsimp [C]
    rw [mul_pow, pow_right_comm, pow_right_comm 17, show 5^2 = (25:ℕ) by decide,
      show 17^2 = (289:ℕ) by decide]
  have congr := (((Nat.mod_modEq C 5).pow 2).mul_left 4).add
    (((Nat.mod_modEq A 5).pow 2).mul_left 3)
  rw [sq, eq] at congr
  exact check ⟨A%5, by omega⟩ ⟨C%5, by omega⟩
    (fun h => na (Nat.dvd_of_mod_eq_zero h))
    (congr.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (dvd_pow h5 (by decide : 2 ≠ 0)) 7)))

set_option maxHeartbeats 1500000 in
theorem close : OMA.R_mo_303516_R1_H1_R1.H2 := by
  intro m hm ho many _res _half lt _n3 mod8 _common test a b c _q _r _i _j
    first second _pq _rq _eq _pr _rr _er
  by_contra none
  have high : 256 ∣ m.totient := two_power ho (by omega : 8 ≤ m.primeFactors.card)
  let A := 3^a
  let B := 5^b*7^c
  let Z := m+m.totient/4
  let W := m+m.totient/8
  change m+m.totient = A^2 at first
  change m+m.totient/2 = B^2 at second
  have ea : a ≠ 0 := by
    intro az
    dsimp [A] at first
    rw [az] at first
    norm_num at first
    omega
  have d3 : 3 ∣ A := dvd_pow_self _ ea
  have primes (p : ℕ) (pr : p.Prime) (dv : p ∣ A) : p = 3 :=
    (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp (pr.dvd_of_dvd_pow dv)
  have bmod : B^2%3 = 1 := by
    apply pow_two_mod_three
    intro zero
    have dv : 3 ∣ B := Nat.dvd_of_mod_eq_zero zero
    rcases (by decide : Nat.Prime 3).dvd_mul.mp dv with l | r
    · exact (by decide : ¬ 3 ∣ 5) ((by decide : Nat.Prime 3).dvd_of_dvd_pow l)
    · exact (by decide : ¬ 3 ∣ 7) ((by decide : Nat.Prime 3).dvd_of_dvd_pow r)
  have two : 2*Z+A^2 = 3*B^2 := by dsimp [Z]; omega
  have three : 4*W+3*A^2 = 7*B^2 := by dsimp [W]; omega
  have small₂ (p : ℕ) (pr : p.Prime) (dv : p ∣ Z) : p ≤ 16 := by
    by_contra! big
    exact none (shifted (d := 4) lt test (by omega) pr dv big)
  have small₃ (p : ℕ) (pr : p.Prime) (dv : p ∣ W) : p ≤ 32 := by
    by_contra! big
    exact none (shifted (d := 8) lt test (by omega) pr dv big)
  obtain ⟨u,v,hz⟩ := shape_two A B Z d3 primes bmod two (by dsimp [Z]; omega) small₂
  obtain ⟨x,y,hw⟩ := shape_three A B W primes bmod three (by dsimp [W]; omega) small₃
  have n5 : ¬ 5 ∣ B := no_five A B x y
    (fun d => (by decide : 5 ≠ 3) (primes 5 (by decide) d)) (by rwa [← hw])
  have zb : b = 0 := by
    by_contra ne
    exact n5 (dvd_mul_of_dvd_left (dvd_pow_self _ ne) _)
  have asq : A^2 = 9^a := by dsimp [A]; rw [pow_right_comm, show 3^2 = (9:ℕ) by decide]
  have bsq : B^2 = 49^c := by
    dsimp [B]; rw [zb,pow_zero,one_mul,pow_right_comm, show 7^2 = (49:ℕ) by decide]
  apply incompatible a c u v x y
  · rwa [← hz, ← asq, ← bsq]
  · rwa [← hw, ← asq, ← bsq]
  · rw [← asq, ← bsq]; omega
  · rw [← hz, ← bsq]; dsimp [Z]; omega
  · rw [← hw, ← bsq]; dsimp [W]; omega

end SunClosing

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1.H2 := SunClosing.close

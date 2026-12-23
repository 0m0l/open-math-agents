import OMAReductions.R_mo_312415_R1

-- Reduction mo-312415.R1.H1.R1 of step mo-312415.R1.H1
-- Credit: @cngilliland

/-!
Take the squarefree part m of each candidate and test the monic
quadratic X² + bX + c at its prime divisors. Local roots combine into
a single root modulo m. Multiplying the middle coefficient by f and
the last by f² then handles every square conductor simultaneously.

The remaining integer covering bounds ask how early a run of k²
obstructions can start. They use respectively the odd fundamental
discriminants d and the even fundamental discriminants 4d. In the
even case the test at 2 always has a root. In the odd case it fails
precisely for d equal to 5 modulo 8.
-/

namespace OMA.R_mo_312415_R1_H1_R1

open OMA.S_mo_312415

lemma glue {m : ℕ} (hm : Squarefree m) (b c : ℤ)
    (good : ∀ p : ℕ, p.Prime → p ∣ m →
      ∃ t : ℕ, (p : ℤ) ∣ (t : ℤ)^2 + b*t + c) :
    ∃ x : ℤ, (m : ℤ) ∣ x^2 + b*x + c := by
  have hall (p : ℕ) : ∃ t : ℕ, p ∈ m.primeFactors →
      (p : ℤ) ∣ (t : ℤ)^2 + b*t + c := by
    by_cases hp : p ∈ m.primeFactors
    · obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨t,ht⟩ := good p h₁ h₂
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose t ht using hall
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset t (fun p => p) m.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  let z := (x : ℤ)^2 + b*x + c
  have hz (p : ℕ) (hp : p ∈ m.primeFactors) : (p : ℤ) ∣ z := by
    have hd : (p : ℤ) ∣ (t p : ℤ) - x := (hx p hp).dvd
    have he : z = (t p : ℤ)^2 + b*t p + c -
        ((t p : ℤ) - x)*(t p + (x : ℤ) + b) := by unfold z; ring
    rw [he]
    exact dvd_sub (ht p hp) (dvd_mul_of_dvd_left hd _)
  refine ⟨x,?_⟩
  change (m : ℤ) ∣ z
  by_cases he : z = 0
  · simp [he]
  have hd : m ∣ z.natAbs := by
    rw [← Nat.prod_primeFactors_of_squarefree hm, Nat.prod_primeFactors_dvd_iff (by omega)]
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, by
      simpa using Int.natAbs_dvd_natAbs.mpr (hz p hp),by omega⟩
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)

lemma produce {m g : ℕ} (hm : Squarefree m) (hg : 0 < g) (b c f : ℤ)
    (good : ∀ p : ℕ, p.Prime → p ∣ m →
      ∃ t : ℕ, (p : ℤ) ∣ (t : ℤ)^2 + b*t + c) :
    g^2*m ∈ S (f^2*(b^2-4*c)) := by
  obtain ⟨x,r,hr⟩ := glue hm b c good
  refine ⟨Nat.mul_pos (pow_pos hg 2) (Nat.pos_of_ne_zero hm.ne_zero),
    m,f*(2*x+b),f^2*r,g,0,?_,?_⟩
  · linear_combination 4*f^2 * hr
  · push_cast; ring

lemma prime_y {p : ℕ} (hp : p.Prime) {B C a b c x y : ℤ}
    (hd : b^2-4*a*c = B^2-4*C)
    (hb : ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2+B*t+C)
    (hv : (p : ℤ) ∣ a*x^2+b*x*y+c*y^2) : (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  let r := (b-B)/2
  have hr : b = 2*r+B := by
    have h : b^2 % 2 = B^2 % 2 := by rw [show b^2 = B^2 + 4*(a*c-C) by linarith]; omega
    have hpar (z : ℤ) : z^2 % 2 = z % 2 := by
      rw [pow_two, Int.mul_emod]
      rcases show z % 2 = 0 ∨ z % 2 = 1 by omega with hz | hz <;> rw [hz] <;> decide
    rw [hpar b,hpar B] at h
    unfold r
    omega
  have hrel : r^2+B*r+C = a*c := by
    rw [hr] at hd
    linarith
  let z := a*x + r*y
  have hz : z^2+B*z*y+C*y^2 = a*(a*x^2+b*x*y+c*y^2) := by
    unfold z
    rw [hr]
    linear_combination y^2 * hrel
  have he : ((z : ZMod p)^2+B*z*y+C*y^2 : ZMod p) = 0 := by
    have hdv : (p : ℤ) ∣ z^2+B*z*y+C*y^2 := by rw [hz]; exact dvd_mul_of_dvd_right hv _
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdv
  by_contra hn
  have hy : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  let u := (z : ZMod p) / y
  have hu : u^2+B*u+C = 0 := by
    unfold u
    field_simp
    linear_combination he
  apply hb u.val
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hu

lemma prime_g {p m g : ℕ} (hp : p.Prime) (hm : Squarefree m)
    (hpm : p ∣ m) (hs : p^2 ∣ g^2*m) : p ∣ g := by
  obtain ⟨j,hj⟩ := hpm
  rw [hj,pow_two p,show g^2*(p*j)=p*(g^2*j) by ring] at hs
  have h := Nat.dvd_of_mul_dvd_mul_left hp.pos hs
  rcases hp.dvd_mul.mp h with h | h
  · exact hp.dvd_of_dvd_pow h
  · apply False.elim
    apply Nat.squarefree_iff_prime_squarefree.mp hm p hp
    rw [hj]
    exact Nat.mul_dvd_mul_left _ h

lemma local_root {p m : ℕ} {B C : ℤ} (hp : p.Prime) (hm : Squarefree m)
    (hpm : p ∣ m) (g : ℕ) (hs : g^2*m ∈ S (B^2-4*C)) :
    ∃ t : ℕ, (p : ℤ) ∣ (t : ℤ)^2+B*t+C := by
  by_contra! hbad
  induction g using Nat.strong_induction_on with
  | h g ih =>
    obtain ⟨hpos,a,b,c,x,y,hd,he⟩ := hs
    have hgv : 0 < g := Nat.pos_of_ne_zero (by intro e; simp [e] at hpos)
    have hv : (p : ℤ) ∣ a*x^2+b*x*y+c*y^2 := by
      rw [he]
      exact_mod_cast dvd_mul_of_dvd_right hpm (g^2)
    obtain ⟨v,hv'⟩ := prime_y hp hd hbad hv
    obtain ⟨u,hu'⟩ := prime_y (a := c) (c := a) (x := y) (y := x) (b := b) hp
      (by rw [← hd]; ring) hbad (by convert hv using 1; ring)
    rw [hu',hv'] at he
    have hp2 : (p : ℤ)^2 ∣ (↑(g^2*m : ℕ) : ℤ) :=
      ⟨a*u^2+b*u*v+c*v^2, by rw [← he]; ring⟩
    obtain ⟨j,hj⟩ := prime_g (g := g) hp hm hpm (by exact_mod_cast hp2)
    have hjp : 0 < j := Nat.pos_of_ne_zero (by intro e; simp [e] at hj; omega)
    have hjg : j < g := by rw [hj]; nlinarith [hp.two_le]
    apply ih j hjg
    refine ⟨Nat.mul_pos (pow_pos hjp _) (Nat.pos_of_ne_zero hm.ne_zero),a,b,c,u,v,hd,?_⟩
    rw [hj] at he
    push_cast at he ⊢
    apply mul_left_cancel₀ (show (p : ℤ)^2 ≠ 0 by have := hp.pos; positivity)
    linear_combination he

theorem exact_test (B C : ℤ) {g m : ℕ} (hg : 0 < g) (hm : Squarefree m) :
    g^2*m ∈ S (B^2-4*C) ↔
      ∀ p : ℕ, p.Prime → p ∣ m → ∃ t : ℕ, (p : ℤ) ∣ (t : ℤ)^2+B*t+C := by
  constructor
  · exact fun hs p hp hpm => local_root hp hm hpm g hs
  · intro h
    simpa using produce hm hg B C 1 h

lemma descend_disc {D : ℤ} (h : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) :
    ∃ d f : ℤ, Squarefree d.natAbs ∧
      ((d % 4 = 1 ∧ D = f^2 * (1^2 - 4 * ((1-d)/4))) ∨
       (d % 4 ≠ 1 ∧ D = f^2 * (0^2 - 4 * (-d)))) := by
  obtain ⟨m,g,hg,hm⟩ := Nat.sq_mul_squarefree D.natAbs
  have aux : ∃ d : ℤ, Squarefree d.natAbs ∧ D = (g : ℤ)^2 * d := by
    have hh : (g : ℤ)^2 * m = (D.natAbs : ℤ) := by exact_mod_cast hg
    rcases Int.natAbs_eq D with he | he
    · exact ⟨m,by simpa using hm,by omega⟩
    · exact ⟨-(m : ℤ),by simpa using hm,by rw [mul_neg]; omega⟩
  obtain ⟨d,hd,he⟩ := aux
  by_cases h1 : d % 4 = 1
  · refine ⟨d,g,hd,Or.inl ⟨h1,?_⟩⟩
    rw [show (1:ℤ)^2 - 4 * ((1-d)/4) = d by omega]
    exact he
  have h2 : (g : ℤ) % 2 = 0 := by
    by_contra ho
    have hs : (g : ℤ)^2 % 4 = 1 := by
      obtain ⟨a,ha⟩ : ∃ a : ℤ, (g : ℤ) = 2*a+1 := ⟨(g : ℤ)/2,by omega⟩
      rw [ha,show (2*a+1)^2 = 4*(a^2+a)+1 by ring]
      omega
    have heq : D % 4 = d % 4 := by rw [he,Int.mul_emod,hs,one_mul,Int.emod_emod]
    unfold Int.ModEq at h
    rcases h with h0 | h1'
    · have h4 : 4 ∣ d.natAbs := by omega
      exact (Nat.squarefree_iff_prime_squarefree.mp hd 2 (by decide)) h4
    · omega
  refine ⟨d,(g : ℤ)/2,hd,Or.inr ⟨h1,?_⟩⟩
  calc
    D = (2*((g : ℤ)/2))^2 * d := by rw [show 2*((g : ℤ)/2) = (g : ℤ) by omega]; exact he
    _ = _ := by ring

lemma avoid (X : ℝ) (hX : 128 ≤ X) (C : ℕ) :
    ∃ A k : ℕ, 128 ≤ A ∧ X ≤ (A : ℝ) ∧ (A : ℝ) ≤ X + 1 ∧
      A^C < 2^k ∧ (k : ℝ) ≤ (4*C+1) * Real.log X := by
  let A := ⌈X⌉₊
  have hx : 0 < X := by linarith
  have ha : X ≤ (A : ℝ) := Nat.le_ceil _
  have hau : (A : ℝ) ≤ X+1 := (Nat.ceil_lt_add_one hx.le).le
  have hl : 1 ≤ Real.log X := by
    have he := Real.log_le_log (show 0 < (2:ℝ)^2 by norm_num) (show (2:ℝ)^2 ≤ X by linarith)
    rw [Real.log_pow] at he
    norm_num at he
    linarith [Real.log_two_gt_d9]
  have hg : Real.log A ≤ 2 * Real.log X := by
    have h := Real.log_le_log (hx.trans_le ha) (show (A : ℝ) ≤ X^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  let k := ⌊4 * (C : ℝ) * Real.log X⌋₊ + 1
  have hk : 4*(C : ℝ)*Real.log X < k := by
    unfold k
    push_cast
    exact Nat.lt_floor_add_one _
  refine ⟨A,k,by exact_mod_cast (hX.trans ha),ha,hau,?_,?_⟩
  · have ht : Real.log ((A : ℝ)^C) < Real.log ((2 : ℝ)^k) := by
      rw [Real.log_pow, Real.log_pow]
      nlinarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg C),
        mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
          (Nat.cast_nonneg k)]
    have hp := hx.trans_le ha
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp ht
  · have hp : 0 ≤ Real.log X := by linarith
    unfold k
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 4 * (C : ℝ) * Real.log X by positivity)]

lemma hit (b c f : ℤ) (bound : ∃ C : ℕ, ∀ A k : ℕ, 128 ≤ A →
    (∀ i : ℕ, i < k^2 → ∃ g m p : ℕ, g^2*m = A+i ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2+b*t+c) → 2^k ≤ A^C) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ X : ℝ, 128 ≤ X →
      ∃ n ∈ S (f^2*(b^2-4*c)), X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + cD * Real.log X ^ 2 := by
  obtain ⟨C,hC⟩ := bound
  refine ⟨(4*(C : ℝ)+1)^2,by positivity,?_⟩
  intro X hX
  obtain ⟨A,k,hA,ha,hb,hk,hu⟩ := avoid X hX C
  by_contra hmiss
  apply hk.not_ge
  apply hC A k hA
  intro i hi
  obtain ⟨m,g,_,hg,he,hm⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < A+i by omega)
  have hn : A+i ∉ S (f^2*(b^2-4*c)) := by
    intro hin
    apply hmiss
    refine ⟨A+i,hin,?_,?_⟩
    · push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    · have hi' : (i : ℝ) + 1 ≤ (k : ℝ)^2 := by exact_mod_cast (show i+1 ≤ k^2 by omega)
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) hu 2
      rw [mul_pow] at hsq
      push_cast
      linarith
  have hbad : ¬ ∀ p : ℕ, p.Prime → p ∣ m →
      ∃ t : ℕ, (p : ℤ) ∣ (t : ℤ)^2 + b*t + c := by
    intro h
    apply hn
    rw [← he]
    exact produce hm hg b c f h
  push Not at hbad
  obtain ⟨p,hp,hpm,ht⟩ := hbad
  exact ⟨g,m,p,he,hm,hp,hpm,ht⟩

def H1 : Prop :=
  ∀ d : ℤ, Squarefree d.natAbs → d % 4 = 1 → d ≠ 1 →
    ∃ C : ℕ, ∀ A k : ℕ, 128 ≤ A →
      (∀ i : ℕ, i < k^2 → ∃ g m p : ℕ, g^2*m = A+i ∧ Squarefree m ∧
        p.Prime ∧ p ∣ m ∧ ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2+t+(1-d)/4) →
      2^k ≤ A^C

def H2 : Prop :=
  ∀ d : ℤ, Squarefree d.natAbs → d % 4 ≠ 1 →
    ∃ C : ℕ, ∀ A k : ℕ, 128 ≤ A →
      (∀ i : ℕ, i < k^2 → ∃ g m p : ℕ, g^2*m = A+i ∧ Squarefree m ∧
        p.Prime ∧ p ∣ m ∧ ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-d) →
      2^k ≤ A^C

theorem main : H1 → H2 → OMA.R_mo_312415_R1.H1 := by
  intro h₁ h₂ D hD
  obtain ⟨d,f,hd,⟨hr,rfl⟩ | ⟨hr,rfl⟩⟩ := descend_disc hD
  · apply hit
    by_cases he : d = 1
    · subst d
      refine ⟨0,?_⟩
      intro A k _ h
      by_cases hk : k = 0
      · simp [hk]
      obtain ⟨g,m,p,_,_,_,_,ht⟩ := h 0 (pow_pos (Nat.pos_of_ne_zero hk) 2)
      exact (ht 0 (by simp)).elim
    · simpa only [one_mul] using h₁ d hd hr he
  · apply hit
    simpa only [zero_mul, add_zero, sub_eq_add_neg] using h₂ d hd hr

end OMA.R_mo_312415_R1_H1_R1

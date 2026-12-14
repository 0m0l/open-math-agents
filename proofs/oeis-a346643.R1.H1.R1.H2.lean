import OMAReductions.R_oeis_a346643_R1_H1_R1

namespace MinusTwo

def Norm (n : ℕ) : Prop := ∃ x y : ℤ, (n:ℤ) = x^2+2*y^2

theorem small (a : ℤ) {k : ℕ} (hk : 0 < k) :
    ∃ b : ℤ, b ≡ a [ZMOD k] ∧ 4*b^2 ≤ (k:ℤ)^2 := by
  have K : 0 < (k:ℤ) := by exact_mod_cast hk
  let r := a % k
  have hb : r ≡ a [ZMOD k] := Int.mod_modEq _ _
  have P : 0 ≤ r := Int.emod_nonneg a (by omega)
  have Q : r < (k:ℤ) := Int.emod_lt_of_pos a K
  by_cases h : 2*r ≤ (k:ℤ)
  · exact ⟨r,hb,by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ k+2*r by omega)]⟩
  have h' : r-k ≡ r [ZMOD k] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
  exact ⟨r-k,h'.trans hb, by nlinarith [mul_nonneg (show 0 ≤ 2*r-k by omega) (show 0 ≤ 3*(k:ℤ)-2*r by omega)]⟩

theorem descend (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hlt : k < p)
    (h : Norm (k*p)) : Norm p := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · simpa [h1] using h
    obtain ⟨a,b,he⟩ := h
    push_cast at he
    have K : 0 < (k:ℤ) := by exact_mod_cast hk
    obtain ⟨u,hu,hu'⟩ := small a hk
    obtain ⟨v,hv,hv'⟩ := small b hk
    have hd : (k : ℤ) ∣ a^2+2*b^2 := ⟨p,he.symm⟩
    have hd' := ((hu.pow 2).add ((hv.pow 2).mul_left 2)).dvd_iff.mpr hd
    obtain ⟨m,hm⟩ := hd'
    have nz : 0 < u^2+2*v^2 := by
      by_contra! hle
      have u0 : u = 0 := by nlinarith [sq_nonneg v]
      have v0 : v = 0 := by nlinarith [sq_nonneg u]
      obtain ⟨x,hx⟩ := hu.dvd_iff.mp (by simp [u0])
      obtain ⟨y,hy⟩ := hv.dvd_iff.mp (by simp [v0])
      have hkp : (k:ℤ) ∣ p := by
        refine ⟨x^2+2*y^2, mul_left_cancel₀ K.ne' ?_⟩
        rw [he,hx,hy]
        ring
      have hh := (Nat.dvd_prime hp).mp (by exact_mod_cast hkp : k ∣ p)
      omega
    have mp : 0 < m := pos_of_mul_pos_right (hm ▸ nz) K.le
    have ml : m < k := by
      apply lt_of_mul_lt_mul_left _ K.le
      nlinarith
    obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le mp.le
    have hX : (k:ℤ) ∣ u*a+2*(v*b) := by
      apply ((hu.mul_right a).add ((hv.mul_right b).mul_left 2)).dvd_iff.mpr
      simpa [pow_two] using hd
    have hY : (k:ℤ) ∣ u*b-v*a := by
      apply ((hu.mul_right b).sub (hv.mul_right a)).dvd_iff.mpr
      simp [mul_comm]
    obtain ⟨x,hx⟩ := hX
    obtain ⟨y,hy⟩ := hY
    apply ih l (by omega) (by omega) (by omega)
    refine ⟨x,y,?_⟩
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 2 K.ne')
    calc
      (k:ℤ)^2 * (l*p : ℤ) = (k*l : ℤ)*(k*p : ℤ) := by ring
      _ = (u^2+2*v^2)*(a^2+2*b^2) := by rw [he,hm]
      _ = (u*a+2*(v*b))^2+2*(u*b-v*a)^2 := by ring
      _ = _ := by rw [hx,hy]; ring
theorem splitPrime (p : ℕ) (hp : p.Prime) (good : p = 2 ∨ p%8 = 1 ∨ p%8 = 3) : Norm p := by
  by_cases h2 : p = 2
  · exact ⟨0,1,by norm_num [h2]⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_neg_two_iff h2).mpr (good.resolve_left h2)
  have he : p ∣ x.val^2+2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, pow_two, ← hx]
    ring
  obtain ⟨k,hk⟩ := he
  have K : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hk)
  have le : k < p := by
    apply lt_of_mul_lt_mul_left _ hp.pos.le
    have := hp.two_le
    have : x.val+1 ≤ p := x.val_lt
    nlinarith [Nat.mul_le_mul this this]
  apply descend p k hp K le
  refine ⟨x.val,1,?_⟩
  rw [mul_comm, ← hk]
  push_cast
  ring

theorem product {a b : ℕ} (ha : Norm a) (hb : Norm b) : Norm (a*b) := by
  obtain ⟨x,y,hx⟩ := ha
  obtain ⟨u,v,hu⟩ := hb
  refine ⟨x*u+2*y*v,x*v-y*u,?_⟩
  rw [Nat.cast_mul,hx,hu]
  ring

theorem power {p : ℕ} (h : Norm p) (e : ℕ) : Norm (p^e) := by
  induction e with
  | zero => exact ⟨1,0,by norm_num⟩
  | succ e ih => rw [pow_succ]; exact product ih h

def Criterion (n : ℕ) := ∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → Even (n.factorization p)

theorem enough (n : ℕ) : Criterion n → Norm n := by
  induction n using Nat.recOnPrimePow with
  | zero => exact fun _ => ⟨0,0,by norm_num⟩
  | one => exact fun _ => ⟨1,0,by norm_num⟩
  | prime_pow_mul a p e hp hpa _ ih =>
    intro h
    have a0 : a ≠ 0 := by intro H; simp [H] at hpa
    have fac (q : ℕ) : (p^e*a).factorization q = (if p = q then e else 0) + a.factorization q := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) a0,Finsupp.add_apply,
        hp.factorization_pow,Finsupp.single_apply]
    apply product
    · by_cases hi : p%8=5 ∨ p%8=7
      · have he := h p hp hi
        rw [fac,if_pos rfl,Nat.factorization_eq_zero_of_not_dvd hpa,add_zero] at he
        obtain ⟨k,rfl⟩ := he
        exact ⟨(p:ℤ)^k,0,by push_cast; rw [pow_add]; ring⟩
      have := hp.eq_two_or_odd
      exact power (splitPrime p hp (by omega)) _
    · apply ih
      intro q hq hq'
      by_cases he : p = q
      · subst q
        rw [Nat.factorization_eq_zero_of_not_dvd hpa]
        exact Even.zero
      simpa only [fac,if_neg he,zero_add] using h q hq hq'
theorem inert (p : ℕ) (hp : p.Prime) (hi : p%8 = 5 ∨ p%8 = 7)
    (x y : ℕ) (h : p ∣ x^2+2*y^2) : p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    have H : IsSquare (-2 : ZMod p) := by
      refine ⟨(x:ZMod p)/y, ?_⟩
      rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero 2 hn)]
      linear_combination -h
    have := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp H
    omega
  simp [hy] at h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp h,(ZMod.natCast_eq_zero_iff _ _).mp hy⟩

theorem needed (n : ℕ) (h : ∃ x y : ℕ, n = x^2+2*y^2) : Criterion n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hi
    by_cases hn : n=0
    · simp [hn]
    by_cases hd : p ∣ n
    · obtain ⟨x,y,hxy⟩ := h
      rw [hxy] at hd
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert p hp hi x y hd
      have he : n = p^2*(a^2+2*b^2) := by rw [hxy]; ring
      have hn' : a^2+2*b^2 ≠ 0 := by intro hh; simp [hh] at he; contradiction
      have hl : a^2+2*b^2 < n := by
        rw [he]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn') (one_lt_pow₀ hp.one_lt (by decide))
      have even := ih _ hl ⟨a,b,rfl⟩ p hp hi
      rw [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn',Finsupp.add_apply,
        hp.factorization_pow,Finsupp.single_eq_same]
      exact Even.add (by decide) even
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Even.zero

theorem criterion (n : ℕ) : Criterion n ↔ ∃ x y : ℕ, n = x^2+2*y^2 := by
  refine ⟨fun h => ?_,needed n⟩
  obtain ⟨x,y,hxy⟩ := enough n h
  refine ⟨x.natAbs,y.natAbs, Nat.cast_injective (R:=ℤ) ?_⟩
  push_cast
  rwa [sq_abs,sq_abs]
end MinusTwo
namespace MinusTwo

theorem residues (x y : ℕ) (h : (x^2+2*y^2)%2 = 1) :
    (x^2+2*y^2)%8 = 1 ∨ (x^2+2*y^2)%8 = 3 := by
  have H : ∀ a b : Fin 8, (a.val^2+2*b.val^2)%2 = 1 →
      (a.val^2+2*b.val^2)%8 = 1 ∨ (a.val^2+2*b.val^2)%8 = 3 := by decide
  have he : (x^2+2*y^2)%8 = ((x%8)^2+2*(y%8)^2)%8 := by
    exact (show x^2+2*y^2 ≡ (x%8)^2+2*(y%8)^2 [MOD 8] from
      ((Nat.mod_modEq x 8).symm.pow 2).add (((Nat.mod_modEq y 8).symm.pow 2).mul_left 2))
  rw [he]
  exact H ⟨x%8, by omega⟩ ⟨y%8, by omega⟩ (by dsimp; omega)

theorem short (k m : ℕ) (hm : m%8 = 1 ∨ m%8 = 3)
    (test : ∀ p : ℕ, p.Prime → p^2 ≤ m → (p%8=5 ∨ p%8=7) → Even (m.factorization p)) :
    ∃ x y : ℕ, 2^k*m = x^2+2*y^2 := by
  have clean : Criterion m := by
    intro p hp hi
    by_cases small : p^2 ≤ m
    · exact test p hp small hi
    by_cases hd : p ∣ m
    · obtain ⟨a,ha⟩ := hd
      have a0 : a ≠ 0 := by intro h; rw [h,mul_zero] at ha; omega
      have ap : a < p := by
        rw [ha,pow_two] at small
        exact lt_of_mul_lt_mul_left (lt_of_not_ge small) hp.pos.le
      have ca : Criterion a := by
        intro q hq hq'
        by_cases hdq : q ∣ a
        · have qa := Nat.le_of_dvd (Nat.pos_of_ne_zero a0) hdq
          have qp : p ≠ q := by omega
          have qs : q^2 ≤ m := by
            rw [ha,pow_two]
            exact Nat.mul_le_mul (by omega) qa
          have h := test q hq qs hq'
          rw [ha,Nat.factorization_mul hp.ne_zero a0,Finsupp.add_apply,
              hp.factorization,Finsupp.single_apply,if_neg qp,zero_add] at h
          exact h
        rw [Nat.factorization_eq_zero_of_not_dvd hdq]
        exact Even.zero
      have odd : a%2=1 := by
        have h : m%2=1 := by omega
        rw [ha,Nat.mul_mod] at h
        by_contra hn
        rw [show a%2=0 by omega, mul_zero] at h
        contradiction
      obtain ⟨x,y,hxy⟩ := (criterion a).mp ca
      have ha' : a%8 = 1 ∨ a%8 = 3 := by
        rw [hxy] at odd ⊢
        exact residues x y odd
      rw [ha,Nat.mul_mod] at hm
      rcases hi with h|h <;> rcases ha' with g|g <;> norm_num [h,g] at hm
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Even.zero
  have H : Norm (2^k*m) := product (power (splitPrime 2 Nat.prime_two (.inl rfl)) k) (enough _ clean)
  obtain ⟨x,y,hxy⟩ := H
  refine ⟨x.natAbs,y.natAbs,Nat.cast_injective (R:=ℤ) ?_⟩
  push_cast at hxy ⊢
  rwa [sq_abs,sq_abs]
end MinusTwo
namespace MinusTwo

theorem compact (r : ℕ) :
    (∃ x y : ℕ, r = x^2+2*y^2) ↔
    (r = 0 ∨ ∃ k m : ℕ, r = 2^k*m ∧ (m%8 = 1 ∨ m%8 = 3) ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ m → (p%8=5 ∨ p%8=7) → Even (m.factorization p)) := by
  constructor
  · induction r using Nat.strong_induction_on with
    | h r ih =>
      rintro ⟨x,y,h⟩
      by_cases hr : r=0
      · exact Or.inl hr
      right
      rcases Nat.even_or_odd r with he|ho
      · have hx : Even x := by
          rw [h, Nat.even_add] at he
          simpa [pow_two, Nat.even_mul] using he
        obtain ⟨a,ha⟩ := hx
        have eq : r = 2*(y^2+2*a^2) := by rw [h,ha]; ring
        rcases ih (y^2+2*a^2) (by omega) ⟨y,a,rfl⟩ with H|⟨k,m,hm,h8,ht⟩
        · omega
        exact ⟨k+1,m,by rw [eq,hm,pow_succ]; ring,h8,ht⟩
      · have h8 : r%8 = 1 ∨ r%8 = 3 := by
          rw [h] at ho ⊢
          exact residues _ _ (Nat.odd_iff.mp ho)
        exact ⟨0,r,by simp,h8,fun p hp _ hi => needed r ⟨x,y,h⟩ p hp hi⟩
  · rintro (rfl|⟨k,m,rfl,h8,ht⟩)
    · exact ⟨0,0,by norm_num⟩
    exact short k m h8 ht
end MinusTwo

theorem OMA.solution : OMA.R_oeis_a346643_R1_H1_R1.H2 := MinusTwo.compact

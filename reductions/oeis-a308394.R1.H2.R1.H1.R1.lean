import OMAReductions.R_oeis_a308394_R1_H2_R1

/-!
The exponent eight in the remaining even-exponent cube branch is impossible.
A polynomial identity lifts each of the residues one and negative one modulo
the smaller prime to a representative modulo its fourth power. This
representative cannot meet the size constraints of the original equation.

Credit: @kimihiro64
-/

namespace OMA.R_oeis_a308394_R1_H2_R1_H1_R1

private theorem prime_lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (h : p^8+q=q^3+p) : 17 ≤ p := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have ho' := hq.eq_two_or_odd.resolve_left (by omega)
  have hpop : p % 2 = 1 := ho
  have hqop : q % 2 = 1 := ho'
  have table : ∀ u v : ZMod 8, u.val % 2 = 1 → v.val % 2 = 1 →
      u^8+v=v^3+u → u.val=1 := by decide
  have he : (p : ZMod 8)^8+(q : ZMod 8)=(q : ZMod 8)^3+(p : ZMod 8) := by
    have hh := congrArg (fun m : ℕ => (m : ZMod 8)) h
    push_cast at hh
    exact hh
  have ht := table (p : ZMod 8) (q : ZMod 8)
    (by rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hpop)
    (by rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hqop) he
  rw [ZMod.val_natCast] at ht
  by_contra! ht'
  have hp9 : p=9 := by omega
  subst p
  exact (by decide : ¬ Nat.Prime 9) hp

private theorem cube_minus_mono {x y : ℤ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x^3-x ≤ y^3-y := by
  have hy : 0 ≤ y := by omega
  have hx2 : 1 ≤ x^2 := by nlinarith [mul_nonneg (show 0≤x-1 by omega) (show 0≤x+1 by omega)]
  have hpos : 0 ≤ y^2+y*x+x^2-1 := by nlinarith only [sq_nonneg y,mul_nonneg hy (by omega : 0≤x),hx2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hpos]

private theorem q_bound {P Q : ℤ} (hp : 17 ≤ P)
    (h : P^8+Q=Q^3+P) : Q < P^3 := by
  by_contra! hq'
  have hp1 : (1:ℤ) ≤ P := by omega
  have hp3 : 1 ≤ P^3 := one_le_pow₀ hp1
  have hm := cube_minus_mono hp3 hq'
  have h38 : P^3 ≤ P^8 := pow_le_pow_right₀ hp1 (by decide)
  have h89 : 2*P^8 ≤ P^9 := calc
    2*P^8 = P^8*2 := by ring
    _ ≤ P^8*P := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    _ = P^9 := by ring
  have hpow : (P^3)^3=P^9 := by ring
  rw [hpow] at hm
  linarith

private theorem divis_root (P e : ℤ) (hs : e=1 ∨ e= -1) :
    let T := 8*e-4*P-3*e*P^2-4*P^3
    P^4 ∣ T^3-64*T+512*P := by
  dsimp
  rcases hs with rfl | rfl
  · refine ⟨840 + 276*P + 69*P^2 - 300*P^3 - 144*P^4 - 64*P^5, ?_⟩
    ring
  · refine ⟨-840 + 276*P - 69*P^2 - 300*P^3 + 144*P^4 - 64*P^5, ?_⟩
    ring

private theorem no_octic {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (h : p^8+q=q^3+p) : False := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp17 := prime_lower hp hq hp2 hpq h
  have hp17z : (17:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp17
  have hpqz : (p:ℤ) < (q:ℤ) := by exact_mod_cast hpq
  have hz : (p:ℤ)^8+(q:ℤ)=(q:ℤ)^3+(p:ℤ) := by exact_mod_cast h
  have hq3 := q_bound hp17z hz
  have hp0 : (0:ℤ) < p := by omega
  have hq0 : (0:ℤ) < q := by omega
  have heq : (p:ZMod p)^8+(q:ZMod p)=(q:ZMod p)^3+(p:ZMod p) := by
    have hh := congrArg (fun m : ℕ => (m : ZMod p)) h
    push_cast at hh
    exact hh
  have hpz : (p:ZMod p)=0 := ZMod.natCast_self p
  rw [hpz] at heq
  norm_num at heq
  have hqz : (q:ZMod p) ≠ 0 := by
    intro he
    exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp he))
  have hr : (q:ZMod p)*(((q:ZMod p)-1)*((q:ZMod p)+1))=0 := by linear_combination -heq
  obtain ⟨e,he,hr⟩ : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (q:ZMod p)=(e:ZMod p) := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hqz) with ha | hb
    · exact ⟨1,Or.inl rfl,by simpa using sub_eq_zero.mp ha⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      push_cast
      linear_combination hb
  let X : ℤ := 8*(q:ℤ)
  let T : ℤ := 8*e-4*(p:ℤ)-3*e*(p:ℤ)^2-4*(p:ℤ)^3
  let D : ℤ := X^2+X*T+T^2-64
  have hT : ((p:ℤ)^4) ∣ T^3-64*T+512*(p:ℤ) := divis_root _ _ he
  have hX : ((p:ℤ)^4) ∣ X^3-64*X+512*(p:ℤ) := by
    refine ⟨512*(p:ℤ)^4, ?_⟩
    dsimp [X]
    linear_combination -512*hz
  have hfactor : (X-T)*D =
      (X^3-64*X+512*(p:ℤ))-(T^3-64*T+512*(p:ℤ)) := by
    dsimp only [D]
    ring
  have hprod : ((p:ℤ)^4) ∣ (X-T)*D := by
    rw [hfactor]
    exact dvd_sub hX hT
  have hXz : (X:ZMod p)=8*(e:ZMod p) := by
    dsimp [X]
    push_cast
    rw [hr]
  have hTz : (T:ZMod p)=8*(e:ZMod p) := by
    dsimp [T]
    push_cast
    simp
  have hDz : (D:ZMod p)=128 := by
    dsimp [D]
    push_cast
    rw [hXz,hTz]
    rcases he with rfl | rfl <;> norm_num
  have h2z : (2:ZMod p)≠0 := by
    intro hh
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hh
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hDn : ¬ p ∣ D.natAbs := by
    intro hd
    have hd' : (p:ℤ)∣D := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hd'
    rw [hDz,show (128:ZMod p)=(2:ZMod p)^7 by norm_num] at h0
    exact pow_ne_zero _ h2z h0
  have hcop := (Nat.coprime_pow_left_iff (by decide : 0<4) p D.natAbs).mpr
    ((hp.coprime_iff_not_dvd).mpr hDn)
  have hprodn : p^4 ∣ (X-T).natAbs * D.natAbs := by
    rw [←Int.natAbs_mul]
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast Int.dvd_natAbs.mpr hprod)
  have hpart : p^4 ∣ (X-T).natAbs := hcop.dvd_mul_right.mp hprodn
  have hpartz : (p:ℤ)^4 ∣ X-T := Int.dvd_natAbs.mp (by exact_mod_cast hpart)
  have hp2z : (p:ℤ) ≤ (p:ℤ)^2 := by nlinarith only [mul_nonneg (show 0≤(p:ℤ)-1 by omega) hp0.le]
  have hp8z : (8:ℤ) ≤ (p:ℤ)^2 := by omega
  have hp3z : 3*(p:ℤ)^2 ≤ (p:ℤ)^3 := by
    nlinarith only [mul_nonneg (show 0≤(p:ℤ)-3 by omega) (sq_nonneg (p:ℤ))]
  have hp4z : 17*(p:ℤ)^3 ≤ (p:ℤ)^4 := by
    nlinarith only [mul_nonneg (show 0≤(p:ℤ)-17 by omega) (show 0≤(p:ℤ)^3 by positivity)]
  have hTneg : T<0 := by
    dsimp [T]
    rcases he with rfl | rfl <;>
      nlinarith only [hp17z,hp2z,hp8z,hp3z]
  have hTlow : -8*(p:ℤ)^3 ≤ T := by
    dsimp [T]
    rcases he with rfl | rfl <;>
      nlinarith only [hp0,hp2z,hp8z,hp3z]
  have hDpos : 0<X-T := by dsimp [X]; linarith
  have hDsmall : X-T<(p:ℤ)^4 := by dsimp [X]; linarith
  exact (not_le_of_gt hDsmall) (Int.le_of_dvd hDpos hpartz)

/-- The exponent ten in the even-exponent branch. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p < q →
    p^10+q=q^3+p → False

/-- The exponents fourteen and above in the even-exponent branch. -/
def H2 : Prop :=
  ∀ p q a : ℕ, p.Prime → q.Prime → 2 < p → p < q → 14 ≤ a →
    Even a → a.Coprime 3 → p^a+q=q^3+p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R1_H2_R1.H1 := by
  intro ht hlarge p q a hp hq hp2 hpq h8 he hc hv
  by_cases hh : 14 ≤ a
  · exact hlarge p q a hp hq hp2 hpq hh he hc hv
  obtain ⟨k,hk⟩ := he
  have ha : a=8 ∨ a=10 ∨ a=12 := by omega
  rcases ha with rfl | rfl | rfl
  · exact no_octic hp hq hp2 hpq hv
  · exact ht p q hp hq hp2 hpq hv
  · exact (by decide : ¬ Nat.Coprime 12 3) hc

end OMA.R_oeis_a308394_R1_H2_R1_H1_R1


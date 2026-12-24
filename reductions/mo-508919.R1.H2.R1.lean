import OMAReductions.R_mo_508919_R1

-- Reduction mo-508919.R1.H2.R1 of step mo-508919.R1.H2
-- Credit: @minimumnz

namespace OMA.R_mo_508919_R1_H2_R1

/- In the negative range put T = -t. The discriminant lies strictly between
(3T)² and (3T+1)² once T ≥ 31. The small factor determines the other one.
In each orientation require both shifted-modulus square tests, opposite
Jacobi symbols and the sharper 2-adic constraint before testing the square.
The two shifted tests inspect roots of the factor itself, not of the
candidate square. -/

def H1 : Prop :=
  ∀ T u v : ℤ, 31 ≤ T → T%24 = 7 → 0 < u → 0 < v →
    u ≤ 3*T → 3*T < v →
    u*v = 9*T^2+4*T+24 → u%48 = 37 → v%48 = 25 →
    jacobiSym T u.toNat = -1 → jacobiSym T v.toNat = 1 →
    (∃ r : ℤ, (u+3*T)/2 ∣ r^2-u) → (∃ r : ℤ, (v+3*T)/2 ∣ r^2-v) →
    ((u+v+6*T)*T+8)%128 = 16 → ¬ IsSquare ((u+v+6*T)*T+8)

def H2 : Prop :=
  ∀ T u v : ℤ, 31 ≤ T → T%24 = 7 → 0 < u → 0 < v →
    v ≤ 3*T → 3*T < u →
    u*v = 9*T^2+4*T+24 → u%48 = 37 → v%48 = 25 →
    jacobiSym T u.toNat = -1 → jacobiSym T v.toNat = 1 →
    (∃ r : ℤ, (u+3*T)/2 ∣ r^2-u) → (∃ r : ℤ, (v+3*T)/2 ∣ r^2-v) →
    ((u+v+6*T)*T+8)%128 = 16 → ¬ IsSquare ((u+v+6*T)*T+8)

-- If u*v = 9T²+4T+24 and the candidate is a square, reduction modulo
-- k = (u+3T)/2 makes u times a square congruent to the unit square (2T)².
lemma testFactor {u v T y : ℤ} (hu : 0 < u) (ht : 0 < T)
    (hr : u%48 = 37 ∨ u%48 = 25) (hrT : T%24 = 7)
    (hd : u*v = 9*T^2+4*T+24) (hy : y^2 = (u+v+6*T)*T+8) :
    (∃ r : ℤ, (u+3*T)/2 ∣ r^2-u) ∧
    jacobiSym T u.toNat = (if u%48 = 37 then -1 else 1) := by
  let k := ((u+3*T)/2).toNat
  have hk : 2*(k:ℤ) = u+3*T := by unfold k; omega
  have ko : Odd k := Nat.odd_iff.mpr (by omega)
  have gc : (2*T).gcd k = 1 := by
    let g := (2*T).gcd k
    have h1 : (g:ℤ) ∣ 2*T := Int.gcd_dvd_left _ _
    have h2 : (g:ℤ) ∣ k := Int.gcd_dvd_right _ _
    have h48 : g ∣ 48 := by
      have h : (48:ℤ) = (k:ℤ)*(4*v) - (2*T)*(3*v+9*T+4) := by
        linear_combination -2*hd - 2*v*hk
      apply Int.natCast_dvd_natCast.mp
      rw [show ((48:ℕ):ℤ) = 48 by rfl,h]
      exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
    have hkg : g ∣ k := Int.natCast_dvd_natCast.mp h2
    have cp : Nat.Coprime 48 k := by
      change Nat.Coprime (12*4) k
      apply Nat.Coprime.mul_left
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
        rcases (show k%12=5 ∨ k%12=11 by omega) with h|h <;> rw [h] <;> decide
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
        rcases (show k%4=1 ∨ k%4=3 by omega) with h|h <;> rw [h] <;> decide
    exact Nat.eq_one_of_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd h48 hkg)
  have he : u*y^2 ≡ (2*T)^2 [ZMOD k] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-2*(T*(u+3*T)+8),?_⟩
    linear_combination -u*hy - T*hd + (T*(u+3*T)+8)*hk
  constructor
  · let a := Int.gcdA (2*T) k
    have bez := Int.gcd_eq_gcd_ab (2*T) k
    rw [gc, Nat.cast_one] at bez
    have inv : 1 ≡ 2*T*a [ZMOD k] := Int.modEq_iff_dvd.mpr
      ⟨-Int.gcdB (2*T) k, by unfold a; linear_combination -bez⟩
    refine ⟨u*y*a, ?_⟩
    rw [show (u+3*T)/2 = (k:ℤ) by omega]
    apply Int.modEq_iff_dvd.mp
    calc
      u = u*1^2 := by ring
      _ ≡ u*(2*T*a)^2 [ZMOD k] := (Int.ModEq.refl u).mul (inv.pow 2)
      _ = (u*a^2)*(2*T)^2 := by ring
      _ ≡ (u*a^2)*(u*y^2) [ZMOD k] := (Int.ModEq.refl _).mul he.symm
      _ = (u*y*a)^2 := by ring
  have js := jacobiSym.mod_left' he
  rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.sq_one' gc] at js
  have ju : jacobiSym u k = 1 := by
    have hj : (jacobiSym y k)^2 = 1 := by
      have hj' : (jacobiSym y k)^2 ∣ 1 := ⟨jacobiSym u k, by rw [mul_comm,js]⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hj') with h|h
      · exact h
      · nlinarith [sq_nonneg (jacobiSym y k)]
    rwa [hj,mul_one] at js
  have qr := jacobiSym.quadratic_reciprocity_one_mod_four
    (a := u.toNat) (by omega) ko
  rw [Int.toNat_of_nonneg hu.le, ju] at qr
  have eq : 2*(k:ℤ) ≡ 3*T [ZMOD u.toNat] := by
    rw [Int.toNat_of_nonneg hu.le,hk]
    exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  have j := jacobiSym.mod_left' eq
  rw [jacobiSym.mul_left, jacobiSym.mul_left, ← qr, mul_one] at j
  have uo : Odd u.toNat := Nat.odd_iff.mpr (by omega)
  have j3 : jacobiSym 3 u.toNat = 1 := by
    rw [jacobiSym.mod_right _ uo, show u.toNat % (4*(3:ℤ).natAbs) = 1 by
      change u.toNat % 12 = 1; omega]
    simp
  rw [j3,one_mul] at j
  rw [← j, jacobiSym.at_two uo, ZMod.χ₈_nat_mod_eight]
  split
  · rw [show u.toNat%8=5 by omega]; decide
  · rw [show u.toNat%8=1 by omega]; decide

lemma square128 (y : ℤ) (h : y^2 %64 = 16) : y^2 %128 = 16 := by
  have tab : ∀ i : Fin 128, (i.val:ℤ)^2 %64 = 16 → (i.val:ℤ)^2 %128 = 16 := by decide
  let i : Fin 128 := ⟨(y%128).toNat,by omega⟩
  have eq : y ≡ (i.val:ℤ) [ZMOD 128] := by change y%128 = (↑(y%128).toNat:ℤ)%128; omega
  have hi := eq.pow 2
  have hj := hi.of_dvd (by decide : (64:ℤ) ∣ 128)
  rw [show y^2%128 = (i.val:ℤ)^2%128 from hi]
  apply tab
  rw [← show y^2%64 = (i.val:ℤ)^2%64 from hj, h]

theorem main : H1 → H2 → OMA.R_mo_508919_R1.H2 := by
  intro left right n t D u hu hd hr hs
  let T : ℤ := 24*n+7
  let v := D/u
  have ht : T % 24 = 7 := by unfold T; omega
  have hp : 7 ≤ T := by unfold T; omega
  have eq : u*v = 9*T^2+4*T+24 := by
    unfold v
    rw [Int.mul_ediv_cancel' hd]
    change 9*(-T)^2-4*(-T)+24 = _
    ring
  have hv : 0 < v := pos_of_mul_pos_right (by rw [eq]; positivity : 0 < u*v) hu.le
  have hsum := (OMA.R_mo_508919_R1.oneDivisorSuffices (t := -T) (d := -u) (e := -v)
    (by omega) (by rw [neg_mul_neg,eq];ring) (by omega)).1
  have rv : v%48 = 25 := by omega
  have h31 : 31 ≤ T := by
    by_contra! h
    rw [show T = 7 by omega] at eq
    nlinarith [mul_le_mul (show 37 ≤ u by omega) (show 25 ≤ v by omega)
      (by decide : (0:ℤ) ≤ 25) hu.le]
  change IsSquare ((-(u+v)+6*(-T))*(-T)+8) at hs
  rw [show (-(u+v)+6*(-T))*(-T)+8 = (u+v+6*T)*T+8 by ring] at hs
  obtain ⟨y,hy⟩ := hs
  rw [← sq] at hy
  obtain ⟨su,ju⟩ := testFactor hu (by omega)
    (.inl hr) ht eq hy.symm
  obtain ⟨sv,jv⟩ := testFactor (y := y) hv (by omega) (.inr rv) ht (by rw [mul_comm,eq] : v*u = _)
    (by rw [add_comm v,hy])
  rw [if_pos hr] at ju
  rw [if_neg (by omega : ¬v%48 = 37)] at jv
  have m : ((u+v+6*T)*T+8)%128 = 16 := by
    rw [hy]
    apply square128
    rw [← hy, Int.add_emod, Int.mul_emod, show (u+v+6*T)%64 = 56 by omega]
    omega
  have cases' : (u ≤ 3*T ∧ 3*T < v) ∨ (v ≤ 3*T ∧ 3*T < u) := by
    have a : ¬ (u ≤ 3*T ∧ v ≤ 3*T) := by
      rintro ⟨h,g⟩
      nlinarith [mul_le_mul h g hv.le (by omega)]
    have b : ¬ (3*T < u ∧ 3*T < v) := by
      rintro ⟨h,g⟩
      nlinarith [mul_le_mul (show 3*T+1 ≤ u by omega) (show 3*T+1 ≤ v by omega)
        (by omega) hu.le]
    omega
  rcases cases' with ⟨a,b⟩ | ⟨a,b⟩
  · exact left T u v h31 ht hu hv a b eq hr rv ju jv su sv m ⟨y,by rw [hy,sq]⟩
  · exact right T u v h31 ht hu hv a b eq hr rv ju jv su sv m ⟨y,by rw [hy,sq]⟩

end OMA.R_mo_508919_R1_H2_R1

import OMAReductions.R_oeis_a100351_R1_H1_R1

/-!
If p divides n-2^j and 2^f = 1+p*t with p not dividing t, the exponents
j+fi for i=0,...,p-1 lift 2^j to every residue over that class modulo p².
One corresponding semiprime difference is then exactly p².
-/
namespace OMA.R_oeis_a100351_R1_H1_R1_H1_R1

open OMA.S_oeis_a100351

-- The square-factor observation is also used in the parent reduction.
private lemma semiprime_square {p m : ℕ} (hp : p.Prime) (hm : IsSemiprime m)
    (hd : p*p ∣ m) : m = p*p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hm
  rcases hp.dvd_mul.mp ((dvd_mul_right p p).trans hd) with h | h
  · have ea := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
    subst a
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hb).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    rfl
  · have eb := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
    subst b
    rw [Nat.mul_comm a p] at hd ⊢
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp ha).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    rfl

private lemma linearize (p t i : ℕ) :
    (1+p*t)^i ≡ 1+p*(t*i) [MOD p*p] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    calc
      (1+p*t)^(i+1) ≡ (1+p*(t*i))*(1+p*t) [MOD p*p] := by
        rw [pow_succ]
        exact ih.mul_right _
      _ = (p*p)*(t*t*i) + (1+p*(t*(i+1))) := by ring
      _ ≡ _ [MOD p*p] := Nat.ModEq.modulus_mul_add

theorem lifted_bound {n p f t j q : ℕ} (hp : p.Prime) (hodd : ¬ p ∣ 2)
    (hj : 0 < j) (hn : n = 2^j+p*q) (hf : 2^f = 1+p*t) (ht : ¬ p ∣ t)
    (qual : ∀ k : ℕ, 0 < k → 2^k < n → IsSemiprime (n-2^k)) :
    n ≤ 2^(j+f*(p-1))+p*p := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr hodd
  have ht' : (t : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff t p).not.mpr ht
  let v : ZMod p := (q : ZMod p) / ((2 : ZMod p)^j*(t : ZMod p))
  let i : ℕ := v.val
  have hi : i < p := v.val_lt
  have hm : 2^j*t*i ≡ q [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, i, ZMod.natCast_zmod_val]
    dsimp only [v]
    field_simp [htwo, ht'] <;> ring
  have he : 2^(j+f*i) ≡ n [MOD p*p] := by
    rw [hn,pow_add,pow_mul,hf]
    calc
      2^j*(1+p*t)^i ≡ 2^j*(1+p*(t*i)) [MOD p*p] := (linearize p t i).mul_left _
      _ = 2^j+p*(2^j*t*i) := by ring
      _ ≡ _ [MOD p*p] := (hm.mul_left' p).add_left _
  have hb : (2:ℕ)^(j+f*i) ≤ 2^(j+f*(p-1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left f (by omega)) j)
  by_contra! h
  have hhit := semiprime_square hp (qual (j+f*i) (by omega) (by omega)) he.dvd'
  omega

/-- Solutions whose least prime factor of n-2 is a base-two Wieferich prime. -/
def H1 : Prop := {n : ℕ | (∀ k : ℕ, 0 < k → 2^k < n → IsSemiprime (n-2^k)) ∧
  n%4=1 ∧ 105 ∣ n ∧ (let p := (n-2).minFac; 2^(p-1) ≡ 1 [MOD p*p])}.Finite

/-- Remaining solutions, whose least prime factor of n-2 bounds n explicitly. -/
def H2 : Prop := {n : ℕ | (∀ k : ℕ, 0 < k → 2^k < n → IsSemiprime (n-2^k)) ∧
  n%4=1 ∧ 105 ∣ n ∧ (let p := (n-2).minFac; ¬ 2^(p-1) ≡ 1 [MOD p*p]) ∧
  (let p := (n-2).minFac; n ≤ 2^(1+(p-1)*(p-1))+p*p)}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a100351_R1_H1_R1.H1 := by
  intro h1 h2
  apply (((Set.finite_Iic (4 : ℕ)).union h1).union h2).subset
  rintro n ⟨qual,h4,h105⟩
  by_cases hs : n ≤ 4
  · exact Or.inl (Or.inl hs)
  let p := (n-2).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n-2 ≠ 1)
  have hd : p ∣ n-2 := Nat.minFac_dvd _
  have hodd : ¬ p ∣ 2 := by
    intro hh
    have hpe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
    rw [hpe] at hd
    omega
  by_cases hw : 2^(p-1) ≡ 1 [MOD p*p]
  · exact Or.inl (Or.inr ⟨qual,h4,h105,hw⟩)
  apply Or.inr
  refine ⟨qual,h4,h105,hw,?_⟩
  have hfer := Nat.ModEq.pow_card_sub_one_eq_one hp ((hp.coprime_iff_not_dvd.mpr hodd).symm)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_two_pow (n:=p-1))).mp hfer.symm
  have hnon : ¬ p ∣ t := by
    rintro ⟨s,rfl⟩
    apply hw
    rw [ht]
    simpa only [Nat.add_comm 1, ← Nat.mul_assoc] using
      (Nat.ModEq.modulus_mul_add (m:=p*p) (a:=s) (b:=1))
  obtain ⟨q,hq⟩ := hd
  have hn : n = 2^1+p*q := by simp only [pow_one]; omega
  exact lifted_bound hp hodd (by decide : 0 < 1) hn ht hnon qual

end OMA.R_oeis_a100351_R1_H1_R1_H1_R1

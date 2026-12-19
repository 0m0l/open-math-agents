import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2

/-! Forced prime factors and the cyclotomic quotient at exponent eight times a prime. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1

/-- Away from the exceptional exponent 257, a prime divisor of the
cyclotomic quotient has multiplicative order 16*r for the base two. -/
def H1 : Prop :=
  ∀ r B : ℕ, r.Prime → Odd r → r ≠ 257 → 2^(8*r)+1 = 257*B →
    ∀ q : ℕ, q.Prime → q ∣ B → 16*r ∣ q-1

/-- The remaining balance after cancelling the forced primes imposes
a uniform bound on the least prime factor of the cyclotomic quotient. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ r B : ℕ, r.Prime → Odd r → r ≠ 257 → 2^(8*r)+1 = 257*B →
    ∀ T : Finset ℕ,
      (∀ q ∈ T, q.Prime ∧ q ∉ ({2,3,5,7,11,13,17,19,43,103,257,617,398581} : Finset ℕ)) →
      B * 2^20 * (∏ q ∈ T, (q+1)) = 2^(8*r+1) * 2187 * ∏ q ∈ T, q →
      B.minFac ≤ C

lemma forced {a : ℕ} {P : Finset ℕ}
    (hp : ∀ q ∈ P, q.Prime)
    (hb : (2^a+1)*(∏ q ∈ P, ordCompl[2](q+1)) = 19683*∏ q ∈ P,q)
    (h : 257 ∣ 2^a+1) : ({257,43,11} : Finset ℕ) ⊆ P := by
  have mem {p : ℕ} (pr : p.Prime) (nd : ¬p∣19683)
      (d : p ∣ (2^a+1)*(∏ q ∈ P, ordCompl[2](q+1))) : p∈P := by
    rw [hb] at d
    obtain ⟨s,hs,div⟩ := (pr.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp
      ((pr.dvd_mul.mp d).resolve_left nd)
    rwa [(Nat.prime_dvd_prime_iff_eq pr (hp s hs)).mp div]
  have shift {q p : ℕ} (hq : q∈P) (pr : p.Prime) (nd : ¬p∣19683)
      (d : p∣ordCompl[2](q+1)) : p∈P :=
    mem pr nd (dvd_mul_of_dvd_right (d.trans
      (Finset.dvd_prod_of_mem (fun s : ℕ => ordCompl[2](s+1)) hq)) _)
  have m := mem (by norm_num1 : Nat.Prime 257) (by decide) (dvd_mul_of_dvd_left h _)
  have n := shift (p:=43) m (by decide) (by decide)
    (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide) (by decide))
  have k := shift (p:=11) n (by decide) (by decide)
    (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide) (by decide))
  simpa [Finset.insert_subset_iff] using And.intro m (And.intro n k)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2.H2 := by
  intro order bound
  obtain ⟨C,small⟩ := bound
  apply (Set.finite_Iic (8*(C+257))).subset
  intro a ha
  obtain ⟨⟨mod16,pr⟩,low,S,_,_,hp,E⟩ := ha
  let r := a/8
  have ar : a=8*r := by dsimp [r]; omega
  have od : Odd r := Nat.odd_iff.mpr (by dsimp [r]; omega)
  change a ≤ 8*(C+257)
  by_cases ex : r=257
  · omega
  have dv := od.nat_add_dvd_pow_add_pow (2^8 : ℕ) 1
  rw [one_pow, ← pow_mul, ← ar] at dv
  change 257 ∣ 2^a+1 at dv
  obtain ⟨P,_,good,bal,hodd,_⟩ := Core1594323Seed.of_test (by omega : 0<a) hp E
  let F : Finset ℕ := {257,43,11}
  have sub : F ⊆ P := forced (fun q hq => (good q hq).1) hodd dv
  let T := P \ F
  have spec (q : ℕ) (h : q∈T) : q.Prime ∧
      q ∉ ({2,3,5,7,11,13,17,19,43,103,257,617,398581} : Finset ℕ) := by
    obtain ⟨hq,out⟩ := Finset.mem_sdiff.mp h
    obtain ⟨prime,two,off⟩ := good q hq
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at out off ⊢
    exact ⟨prime,by tauto⟩
  obtain ⟨B,seed⟩ := dv
  have split (f : ℕ → ℕ) : (∏ q ∈ T,f q)*(∏ q ∈ F,f q) = ∏ q ∈ P,f q :=
    Finset.prod_sdiff sub
  rw [← split (fun q => q+1),← split (fun q => q),seed] at bal
  norm_num [F, Finset.prod_insert] at bal
  have eqn : B*2^20*(∏ q ∈ T,(q+1)) = 2^(8*r+1)*2187*∏ q ∈ T,q := by
    rw [← ar]
    linarith only [bal]
  have seed' : 2^(8*r)+1=257*B := ar ▸ seed
  have rb : 2 ≤ r := pr.two_le
  have high : 2^9 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by omega)
  have prime := Nat.minFac_prime (show B ≠ 1 by omega)
  have d := order r B pr od ex seed' B.minFac prime (Nat.minFac_dvd B)
  have leq := Nat.le_of_dvd (by have := prime.two_le; omega) d
  have := small r B pr od ex seed' T spec eqn
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1

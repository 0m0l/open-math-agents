import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Binary cyclotomic layers in the three-repeated-prime case of Erdős 1052.
The unitary-product obstruction uses the merged component and seed arguments.
The finite records, prime-power tests, and separation of prime support from
individual multiplicities are contributions of Solver B. -/
namespace SolverB.UnitaryLayers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- A composite divisor that is two modulo three also supplies a forbidden
prime. Only coprimality with the large factor of the sixth Fermat number is needed. -/
theorem seed_excludes {a p d w : ℕ} {S : Finset ℕ}
    (repeated : ∀ r : ℕ, r.Prime → r∣2^a+1 → r%3=2 → r∈S)
    (shape : S={p,274177,67280421310721}) (p3 : p%3=1)
    (ha : a%128=64) (wm : w%3=2) (cop : w.Coprime 67280421310721)
    (seed : w ∣ 2^(64*d)+1) : ¬d ∣ a/64 := by
  intro dt
  obtain ⟨r,rp,rw_,rm⟩ := exists_prime_mod3 w wm
  have rneQ : r≠67280421310721 := by
    intro er; subst r
    have h := Nat.dvd_gcd rw_ (dvd_refl 67280421310721)
    rw [cop.gcd_eq_one] at h
    exact rp.not_dvd_one h
  have rOut : r∉S := by
    rw [shape]; simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e|e)
    · rw [e,p3] at rm; contradiction
    · subst r; exact (by decide : ¬ (274177%3=2)) rm
    · exact rneQ e
  obtain ⟨k,eqt⟩ := dt
  have oddt : Odd (a/64) := ⟨a/128,by omega⟩
  have ko := Odd.of_dvd_nat oddt (eqt ▸ dvd_mul_left k d)
  have ea : a=(64*d)*k := by
    calc a = 64*(a/64) := by omega
         _ = (64*d)*k := by rw [eqt]; ring
  have power : 2^(64*d)+1 ∣ 2^a+1 := by
    rw [ea,pow_mul 2 (64*d) k]; simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^(64*d):ℕ) 1
  exact rOut (repeated r rp (rw_.trans (seed.trans power)) rm)

theorem finite_box {M t : ℕ} (v : ℕ → ℕ) (ht : t≠0)
    (primes : ∀ r∈t.primeFactors, r≤M)
    (powers : ∀ r∈t.primeFactors, t.factorization r≤v r) :
    t ≤ ∏ r ∈ Finset.range (M+1), (max 1 r)^(v r) := by
  calc t = ∏ r ∈ t.primeFactors, r^t.factorization r := Nat.prod_primeFactors_pow_factorization ht
       _ ≤ ∏ r ∈ t.primeFactors, (max 1 r)^(v r) := Finset.prod_le_prod' fun r hr => by
         have rp := Nat.prime_of_mem_primeFactors hr
         rw [max_eq_right rp.one_lt.le]
         exact Nat.pow_le_pow_right rp.pos (powers r hr)
       _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (fun r hr => Finset.mem_range.mpr (by have := primes r hr; omega))
         (fun r _ _ => Nat.one_le_pow _ _ (by omega))

private theorem digit_sound (m : ℕ) (L : List ℕ) (v e : ℕ) (hv : v ≡ 2^e [MOD m]) :
    L.foldl (fun a d => (a^16*2^d)%m) v ≡ 2^(L.foldl (fun a d => a*16+d) e) [MOD m] := by
  induction L generalizing v e with
  | nil => exact hv
  | cons d L ih =>
    apply ih
    rw [pow_add,pow_mul]
    exact (Nat.mod_modEq _ _).trans ((hv.pow 16).mul_right _)

private theorem row_sound (d w : ℕ) (L : List ℕ)
    (digits : L.foldl (fun a k => a*16+k) 0=64*d)
    (test : (L.foldl (fun a k => (a^16*2^k)%w) 1+1)%w=0) : w ∣ 2^(64*d)+1 := by
  have h := digit_sound w L 1 0 (by rw [pow_zero])
  rw [digits] at h
  have eq := h.add_right 1
  apply Nat.dvd_of_mod_eq_zero
  change (_ + 1) % w = (2^(64*d)+1)%w at eq
  exact Eq.trans eq.symm test

set_option maxRecDepth 8192 in
/-- Each row gives a forbidden divisor of the odd part of v₂(n), its
modulus, and a short base-16 power certificate. -/
theorem computed_layers {a p : ℕ} {S : Finset ℕ}
    (repeated : ∀ r : ℕ, r.Prime → r∣2^a+1 → r%3=2 → r∈S)
    (shape : S={p,274177,67280421310721}) (p3 : p%3=1)
    (ha : a%128=64) :
    ∀ d ∈ ([43,53,59,67,83,89,103,109,113,127,157,167,181,191,223,227,233,269,281,307,331,379,397,421,433,443,463,467,541,563,617,661,673,683,691,733,743,757,773,877,883,919,937,991,1013,1051,1061,1063,1117,1171,1193,1277,1361,1423,1433,1471,1483,1927,2173,2209,2809,3977,4141,4183,4187,4469,4559,5029,5041,5329,6527,8453,29929,357911] : List ℕ), ¬d∣a/64 := by
  let cert : List (ℕ×ℕ×List ℕ) := [(43,176129,[10,12,0]),(53,26956129838081,[13,4,0]),(59,75521,[14,12,0]),(67,583169,[1,0,12,0]),(83,2464769,[1,4,12,0]),(89,5408670977,[1,6,4,0]),(103,184577,[1,9,12,0]),(109,3745219073,[1,11,4,0]),(113,5698817,[1,12,4,0]),(127,422657,[1,15,12,0]),(157,40193,[2,7,4,0]),(167,1496321,[2,9,12,0]),(181,46337,[2,13,4,0]),(191,244481,[2,15,12,0]),(223,57089,[3,7,12,0]),(227,7787009,[3,8,12,0]),(233,119297,[3,10,4,0]),(269,3030017,[4,3,4,0]),(281,143873,[4,6,4,0]),(307,2200577,[4,12,12,0]),(331,84737,[5,2,12,0]),(379,1261313,[5,14,12,0]),(397,1931009,[6,3,4,0]),(421,107777,[6,9,4,0]),(433,110849,[6,12,4,0]),(443,31187201,[6,14,12,0]),(463,15053057,[7,3,12,0]),(467,4542977,[7,4,12,0]),(541,138497,[8,7,4,0]),(563,288257,[8,12,12,0]),(617,2211329,[9,10,4,0]),(661,169217,[10,5,4,0]),(673,4307201,[10,8,4,0]),(683,349697,[10,10,12,0]),(691,7075841,[10,12,12,0]),(733,3002369,[11,7,4,0]),(743,380417,[11,9,12,0]),(757,193793,[11,13,4,0]),(773,6926081,[12,1,4,0]),(877,224513,[13,11,4,0]),(883,19214081,[13,12,12,0]),(919,1646849,[14,5,12,0]),(937,239873,[14,10,4,0]),(991,5581313,[15,7,12,0]),(1013,518657,[15,13,4,0]),(1051,269057,[1,0,6,12,0]),(1061,543233,[1,0,9,4,0]),(1063,1904897,[1,0,9,12,0]),(1117,285953,[1,1,7,4,0]),(1171,299777,[1,2,4,12,0]),(1193,610817,[1,2,10,4,0]),(1277,7518977,[1,3,15,4,0]),(1361,696833,[1,5,4,4,0]),(1423,364289,[1,6,3,12,0]),(1433,733697,[1,6,6,4,0]),(1471,376577,[1,6,15,12,0]),(1483,9491201,[1,7,2,12,0]),(1927,493313,[1,14,1,12,0]),(2173,5562881,[2,1,15,4,0]),(2209,2262017,[2,2,8,4,0]),(2809,17664789761,[2,11,14,4,0]),(3977,23416577,[3,14,2,4,0]),(4141,1060097,[4,0,11,4,0]),(4183,161698049,[4,1,5,12,0]),(4187,947534849,[4,1,6,12,0]),(4469,187626497,[4,5,13,4,0]),(4559,5835521,[4,7,3,12,0]),(5029,74670593,[4,14,9,4,0]),(5041,280037633,[4,14,12,4,0]),(5329,5456897,[5,3,4,4,0]),(6527,118634753,[6,5,15,12,0]),(8453,4327937,[8,4,1,4,0]),(29929,30647297,[1,13,3,10,4,0]),(357911,10353649409,[1,5,13,8,5,12,0])]
  have ok : ∀ row ∈ cert, row.2.1%3=2 ∧ row.2.1.Coprime 67280421310721 ∧
      row.2.2.foldl (fun a k => a*16+k) 0=64*row.1 ∧
      (row.2.2.foldl (fun a k => (a^16*2^k)%row.2.1) 1+1)%row.2.1=0 := by
    dsimp only [cert]; decide +kernel
  intro d hd
  change d ∈ cert.map Prod.fst at hd
  obtain ⟨row,hr,ed⟩ := List.mem_map.mp hd
  obtain ⟨rm,cp,dig,modular⟩ := ok row hr
  rw [←ed]
  exact seed_excludes repeated shape p3 ha rm cp (row_sound _ _ _ dig modular)

end SolverB.UnitaryLayers
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2
open SolverB.UnitaryLayers

/-- Bound the possible prime divisors of the odd cofactor. A single
incompatible divisor of the first binary layer already removes that prime. -/
def H1 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ), ∃ M : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    S = {p,274177,67280421310721} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r) →
    (256 ∣ n.factorization 67280421310721 ∧ 2048 ∣ n.factorization 274177) →
    2624 ≤ padicValNat 2 n →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) → ∀ r : ℕ, r.Prime → r∣padicValNat 2 n/64 →
    (∀ w : ℕ, w%3=2 → w.Coprime 67280421310721 → ¬w∣2^(64*r)+1) → r ≤ M

/-- Only a fixed prime whose every prime-power layer passes the divisor
test requires an independent bound on its exponent. -/
def H2 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ), ∀ r : ℕ, r.Prime → 41 ≤ r →
    (∀ k w : ℕ, 0<k → w%3=2 → w.Coprime 67280421310721 → ¬w∣2^(64*r^k)+1) → ∃ E : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    S = {p,274177,67280421310721} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r) →
    (256 ∣ n.factorization 67280421310721 ∧ 2048 ∣ n.factorization 274177) →
    2624 ≤ padicValNat 2 n →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) → (padicValNat 2 n/64).factorization r≤E

private theorem cofactor_ne_zero (a : ℕ) (ha : 2624 ≤ a) : a/64 ≠ 0 := by omega
private theorem factor_bound_from_not_dvd (r k t : ℕ)
    (eqv : r^k ∣ t ↔ k≤t.factorization r) (no : ¬r^k∣t) : t.factorization r ≤ k-1 := by omega
private theorem bound_whole (a b : ℕ) (am : a%128=64) (u : a/64≤b) : a≤64*b := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro first fixed p hp
  obtain ⟨M,hm⟩ := first p hp
  have p3 : p%3=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  have localBound : ∀ r : ℕ, r.Prime → 41 ≤ r → ∃ E : ℕ,
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    S = {p,274177,67280421310721} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r) →
    (256 ∣ n.factorization 67280421310721 ∧ 2048 ∣ n.factorization 274177) →
    2624 ≤ padicValNat 2 n →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) → (padicValNat 2 n/64).factorization r≤E := by
    intro r rp r41
    by_cases good : ∀ k w : ℕ, 0<k → w%3=2 → w.Coprime 67280421310721 → ¬w∣2^(64*r^k)+1
    · exact fixed p hp r rp r41 good
    · push_neg at good
      obtain ⟨k,w,hk,res,cp,dvd⟩ := good
      refine ⟨k-1,?_⟩
      intro n hn S hs hz prod cover small core boost am cop shape pm minp q8 b8 minr powers lower leaf1 leaf2 leaf3 leaf4
      have no := seed_excludes (fun r rp rd rm => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.repeated_of_seed_mod_three hn hs (fun z h => (hz z h).1) am core.2.1 rp rd rm) shape p3 am res cp dvd
      have tn : padicValNat 2 n/64 ≠ 0 := cofactor_ne_zero _ lower
      have iff := rp.pow_dvd_iff_le_factorization (k:=k) tn
      exact factor_bound_from_not_dvd r k _ iff no
  let v (r : ℕ) : ℕ := if ok : r.Prime ∧ 41 ≤ r then (localBound r ok.1 ok.2).choose else 0
  refine ⟨64*(∏ r ∈ Finset.range (M+1), (max 1 r)^(v r)),?_⟩
  intro n hn S hs hz prod cover small core boost am cop shape pm minp q8 b8 minr powers lower leaf1 leaf2 leaf3 leaf4
  have tn : padicValNat 2 n/64 ≠ 0 := cofactor_ne_zero _ lower
  have bound := finite_box (M:=M) (t:=padicValNat 2 n/64) v tn
  have upper := bound (fun r hr => by
    obtain ⟨rp,rt,_⟩ := Nat.mem_primeFactors.mp hr
    apply hm n hn S hs hz prod cover small core boost am cop shape pm minp q8 b8 minr powers lower leaf1 leaf2 leaf3 leaf4 r rp rt
    intro w res cp wd
    exact seed_excludes (fun r rp rd rm => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.repeated_of_seed_mod_three hn hs (fun z h => (hz z h).1) am core.2.1 rp rd rm) shape p3 am res cp wd rt)
    (fun r hr => by
      obtain ⟨rp,rt,_⟩ := Nat.mem_primeFactors.mp hr
      have ok : r.Prime ∧ 41 ≤ r := ⟨rp,minr r rp rt⟩
      dsimp only [v]
      rw [dif_pos ok]
      exact (localBound r rp ok.2).choose_spec n hn S hs hz prod cover small core boost am cop shape pm minp q8 b8 minr powers lower leaf1 leaf2 leaf3 leaf4)
  exact bound_whole _ _ am upper
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2

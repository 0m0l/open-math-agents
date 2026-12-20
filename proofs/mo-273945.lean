import OMAStatements.S_mo_273945

/-!
# Proof of Atkin-Li Phase Formula (`mo-273945`)

Completely constructive (zero `Classical.choice`) proof of `OMA.S_mo_273945.main`:
1. Constructive extended Euclidean algorithm and modular inverse `invMod p b` modulo a prime `p`.
2. Constructive bijection reindexing `sumRange_bijection` for finite sums over `0, ..., p - 1`.
3. Character orthogonality `∑ χ = 0`, root-of-unity orthogonality `∑ ζ^{m b} = 0` (`m ≢ 0 mod p`),
   Gauss sum norm `g(χ) * conj(g(χ)) = p`, and reflection formula `g(χ) * g(conj ∘ χ) = χ(-1) * p`.
4. Unit-circle modulus `λ_p * conj(λ_p) = 1` from `W_p^2 = χ(-1)` and `ρ`-compatibility.
5. Atkin-Li `2 × 2` matrix identity `[1 b; 0 p] W_p = [b v; p u] [p -u; 0 p]` yielding
   `a_p * λ_p = p_wt * χ(-1) * g(χ)`, `a_p = p_wt * χ(-1) * conj(λ_p) * g(χ)`, and
   `a_p * conj(a_p) = p^{k - 1}`.
-/

namespace OMA.S_mo_273945

section ConstructiveArithmetic

private lemma prime_gcd_one {p b : Nat} (hp : IsPrimeNat p) (hb1 : 1 ≤ b) (hbp : b < p) :
    Nat.gcd b p = 1 := by
  have hd : Nat.gcd b p ∣ p := Nat.gcd_dvd_right b p
  rcases hp.2 (Nat.gcd b p) hd with h1 | hEq
  · exact h1
  · exfalso
    have hdb : Nat.gcd b p ∣ b := Nat.gcd_dvd_left b p
    rw [hEq] at hdb
    have hle : p ≤ b := Nat.le_of_dvd (by omega) hdb
    omega

private def extGcd : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let r := a % (b + 1)
    let p := extGcd (b + 1) r
    (p.2, p.1 - ((a / (b + 1) : Nat) : Int) * p.2)
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

private lemma extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      simp [extGcd]
    | succ b =>
      have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
      have hrec := ih (a % (b + 1)) hlt (b + 1)
      have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : (b + 1 : Nat) * (a / (b + 1)) + a % (b + 1) = a := Nat.div_add_mod a (b + 1)
      have hdivI : ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) +
          ((a % (b + 1) : Nat) : Int) = (a : Int) := by
        omega
      simp only [extGcd]
      rw [hgcd, ← hrec]
      let x := (extGcd (b + 1) (a % (b + 1))).1
      let y := (extGcd (b + 1) (a % (b + 1))).2
      change (a : Int) * y + ((b + 1 : Nat) : Int) * (x - ((a / (b + 1) : Nat) : Int) * y) =
        ((b + 1 : Nat) : Int) * x + ((a % (b + 1) : Nat) : Int) * y
      rw [Int.mul_sub, ← Int.mul_assoc]
      have hsub : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) =
          ((a % (b + 1) : Nat) : Int) := by omega
      calc (a : Int) * y + (((b + 1 : Nat) : Int) * x -
              ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) * y)
          = ((b + 1 : Nat) : Int) * x +
              ((a : Int) * y - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) * y) := by omega
        _ = ((b + 1 : Nat) : Int) * x +
              ((a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int)) * y := by
            rw [Int.sub_mul]
        _ = ((b + 1 : Nat) : Int) * x + ((a % (b + 1) : Nat) : Int) * y := by rw [hsub]

private def invMod (p b : Nat) : Nat :=
  ((extGcd b p).1 % (p : Int)).toNat

private lemma invMod_lt {p b : Nat} (hp : IsPrimeNat p) : invMod p b < p := by
  have hp0 : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hnn : 0 ≤ (extGcd b p).1 % (p : Int) := Int.emod_nonneg _ (by omega)
  have hlt : (extGcd b p).1 % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ hp0
  dsimp only [invMod]
  omega

private lemma mul_invMod_mod {p b : Nat} (hp : IsPrimeNat p) (hb1 : 1 ≤ b) (hbp : b < p) :
    (b * invMod p b) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hspec := extGcd_spec b p
  rw [prime_gcd_one hp hb1 hbp] at hspec
  let x := (extGcd b p).1
  let y := (extGcd b p).2
  have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
  have hdiv : (p : Int) * (x / (p : Int)) + x % (p : Int) = x := Int.mul_ediv_add_emod x (p : Int)
  have huI : ((invMod p b : Nat) : Int) = x % (p : Int) := by
    dsimp only [invMod, x]
    exact Int.toNat_of_nonneg hnn
  have hbez : (b : Int) * ((invMod p b : Nat) : Int) +
      (p : Int) * ((b : Int) * (x / (p : Int)) + y) = 1 := by
    have h1 : (b : Int) * x + (p : Int) * y = 1 := hspec
    rw [huI]
    have h2 : (b : Int) * (x % (p : Int)) + (b : Int) * ((p : Int) * (x / (p : Int))) =
        (b : Int) * x := by
      rw [← Int.mul_add, Int.add_comm, hdiv]
    have h3 : (p : Int) * ((b : Int) * (x / (p : Int)) + y) =
        (b : Int) * ((p : Int) * (x / (p : Int))) + (p : Int) * y := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (p : Int) (b : Int), Int.mul_assoc]
    omega
  have hmodI : (((b * invMod p b : Nat) : Int)) % (p : Int) = 1 := by
    have hmul : ((b * invMod p b : Nat) : Int) = (b : Int) * ((invMod p b : Nat) : Int) :=
      Int.natCast_mul b (invMod p b)
    rw [hmul]
    have h1 : (b : Int) * ((invMod p b : Nat) : Int) =
        1 + (p : Int) * (-((b : Int) * (x / (p : Int)) + y)) := by
      rw [Int.mul_neg]; omega
    rw [h1, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : (((b * invMod p b) % p : Nat) : Int) = (((b * invMod p b : Nat) : Int)) % (p : Int) :=
    Int.natCast_emod (b * invMod p b) p
  omega

private lemma invMod_pos {p b : Nat} (hp : IsPrimeNat p) (hb1 : 1 ≤ b) (hbp : b < p) :
    1 ≤ invMod p b := by
  have hm := mul_invMod_mod hp hb1 hbp
  cases h : invMod p b with
  | zero => rw [h, Nat.mul_zero, Nat.zero_mod] at hm; omega
  | succ k => exact Nat.succ_pos k

private lemma invMod_unique {p b u : Nat} (hp : IsPrimeNat p) (hb1 : 1 ≤ b) (hbp : b < p)
    (hu : u < p) (hm : (b * u) % p = 1) : u = invMod p b := by
  have hv := mul_invMod_mod hp hb1 hbp
  have hlt := invMod_lt (b := b) hp
  have h1 : (invMod p b * (b * u)) % p = invMod p b := by
    rw [Nat.mul_mod, hm, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  have h2 : ((b * invMod p b) * u) % p = u := by
    rw [Nat.mul_mod, hv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]
  have heq : invMod p b * (b * u) = (b * invMod p b) * u := by
    rw [← Nat.mul_assoc, Nat.mul_comm (invMod p b) b]
  rw [heq] at h1
  exact h2.symm.trans h1

private lemma invMod_invMod {p b : Nat} (hp : IsPrimeNat p) (hb1 : 1 ≤ b) (hbp : b < p) :
    invMod p (invMod p b) = b := by
  have hu1 := invMod_pos hp hb1 hbp
  have hup := invMod_lt (b := b) hp
  have hm : (invMod p b * b) % p = 1 := by
    rw [Nat.mul_comm]
    exact mul_invMod_mod hp hb1 hbp
  exact (invMod_unique hp hu1 hup hbp hm).symm

private lemma exists_bezout_lift {p b : Nat} (hp : IsPrimeNat p) (hb1 : 1 ≤ b) (hbp : b < p) :
    ∃ v : Int, (b : Int) * ((invMod p b : Nat) : Int) - (p : Int) * v = 1 := by
  have hm := mul_invMod_mod hp hb1 hbp
  have hdiv : p * ((b * invMod p b) / p) + (b * invMod p b) % p = b * invMod p b :=
    Nat.div_add_mod (b * invMod p b) p
  rw [hm] at hdiv
  refine ⟨((b * invMod p b) / p : Nat), ?_⟩
  have hmul : ((b * invMod p b : Nat) : Int) = (b : Int) * ((invMod p b : Nat) : Int) :=
    Int.natCast_mul b (invMod p b)
  omega

end ConstructiveArithmetic

section RingAndSumHelpers

private lemma neg_zero_c {C : Type} [CommRing C] : -(0 : C) = 0 := by
  have h : (0 : C) + -(0 : C) = 0 := add_neg_cancel 0
  rwa [zero_add] at h

private lemma natCast_zero_c {C : Type} [CommRing C] : ((0 : Nat) : C) = 0 :=
  AddMonoidWithOne.natCast_zero

private lemma natCast_succ_c {C : Type} [CommRing C] (n : Nat) :
    ((n + 1 : Nat) : C) = (n : C) + 1 :=
  AddMonoidWithOne.natCast_succ n

private lemma conj_zero {C : Type} [CommRing C] {conj : C → C} (hC : IsConjDomain C conj) :
    conj 0 = 0 := by
  have h : conj 0 + conj 0 = conj 0 + 0 := by rw [← hC.2.2.1 0 0, add_zero, add_zero]
  have h2 := congrArg (fun z => -conj 0 + z) h
  simpa [← add_assoc, neg_add_cancel] using h2

private lemma conj_pow {C : Type} [CommRing C] {conj : C → C} (hC : IsConjDomain C conj)
    (x : C) : ∀ n : Nat, conj (x ^ n) = (conj x) ^ n
  | 0 => by rw [pow_zero, pow_zero, hC.2.2.2.2.1]
  | n + 1 => by rw [pow_succ, pow_succ, hC.2.2.2.1, conj_pow hC x n]

private lemma sumRange_congr {C : Type} [CommRing C] {f g : Nat → C} :
    ∀ {n : Nat}, (∀ i : Nat, i < n → f i = g i) → sumRange n f = sumRange n g
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumRange]
      rw [sumRange_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumRange_zero {C : Type} [CommRing C] :
    ∀ n : Nat, sumRange n (fun _ => (0 : C)) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumRange, sumRange_zero n, add_zero]

private lemma sumRange_add {C : Type} [CommRing C] (f g : Nat → C) :
    ∀ n : Nat, sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g
  | 0 => (add_zero 0).symm
  | n + 1 => by
      simp only [sumRange, sumRange_add f g n]
      rw [add_assoc, ← add_assoc (sumRange n g) (f n) (g n), add_comm (sumRange n g) (f n),
        add_assoc (f n), ← add_assoc]

private lemma sumRange_mul_left {C : Type} [CommRing C] (c : C) (f : Nat → C) :
    ∀ n : Nat, c * sumRange n f = sumRange n (fun i => c * f i)
  | 0 => mul_zero c
  | n + 1 => by simp only [sumRange, left_distrib, sumRange_mul_left c f n]

private lemma sumRange_mul_right {C : Type} [CommRing C] (f : Nat → C) (c : C) :
    ∀ n : Nat, sumRange n f * c = sumRange n (fun i => f i * c)
  | 0 => zero_mul c
  | n + 1 => by simp only [sumRange, right_distrib, sumRange_mul_right f c n]

private lemma sumRange_comm {C : Type} [CommRing C] (f : Nat → Nat → C) :
    ∀ (n m : Nat),
      sumRange n (fun i => sumRange m (fun j => f i j)) =
      sumRange m (fun j => sumRange n (fun i => f i j))
  | 0, m => (sumRange_zero m).symm
  | n + 1, m => by
      simp only [sumRange]
      rw [sumRange_comm f n m, ← sumRange_add]

private lemma conj_sumRange {C : Type} [CommRing C] {conj : C → C} (hC : IsConjDomain C conj)
    (f : Nat → C) : ∀ n : Nat, conj (sumRange n f) = sumRange n (fun i => conj (f i))
  | 0 => conj_zero hC
  | n + 1 => by simp only [sumRange, hC.2.2.1, conj_sumRange hC f n]

private lemma sumRange_const_one {C : Type} [CommRing C] :
    ∀ n : Nat, sumRange n (fun _ => (1 : C)) = (n : C)
  | 0 => natCast_zero_c.symm
  | n + 1 => by simp only [sumRange, sumRange_const_one n, natCast_succ_c]

private lemma sumRange_geom {C : Type} [CommRing C] (r : C) :
    ∀ n : Nat, (r - 1) * sumRange n (fun i => r ^ i) = r ^ n - 1
  | 0 => by rw [sumRange, mul_zero, pow_zero, sub_self]
  | n + 1 => by
      simp only [sumRange, left_distrib, sumRange_geom r n]
      rw [sub_mul, one_mul, pow_succ, mul_comm (r ^ n) r]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_comm (r ^ n) (-1), add_assoc (-1) (r ^ n),
        add_comm (r ^ n) (r * r ^ n + -(r ^ n)),
        add_assoc (r * r ^ n) (-(r ^ n)) (r ^ n), neg_add_cancel, add_zero, add_comm]

private lemma sumRange_extract {C : Type} [CommRing C] (f : Nat → C) :
    ∀ {n k : Nat}, k < n →
      sumRange n f = sumRange n (fun i => if i = k then 0 else f i) + f k
  | 0, _, hk => by omega
  | n + 1, k, hk => by
      simp only [sumRange]
      by_cases hkn : k = n
      · subst hkn
        have hcongr : sumRange k (fun i => if i = k then 0 else f i) = sumRange k f := by
          apply sumRange_congr
          intro i hi
          rw [if_neg (by omega)]
        rw [hcongr, if_pos rfl, add_zero]
      · have hklt : k < n := by omega
        rw [if_neg (by omega), sumRange_extract f hklt]
        rw [add_assoc, add_comm (f k) (f n), ← add_assoc]

private lemma sumRange_bijection {C : Type} [CommRing C] :
    ∀ (n : Nat) (f : Nat → C) (σ τ : Nat → Nat),
      (∀ i : Nat, i < n → σ i < n) →
      (∀ i : Nat, i < n → τ i < n) →
      (∀ i : Nat, i < n → τ (σ i) = i) →
      (∀ i : Nat, i < n → σ (τ i) = i) →
      sumRange n (fun i => f (σ i)) = sumRange n f
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, f, σ, τ, hσlt, hτlt, hτσ, hστ => by
      let j := τ n
      have hjlt : j < n + 1 := hτlt n (Nat.lt_succ_self n)
      have hσj : σ j = n := hστ n (Nat.lt_succ_self n)
      by_cases hjn : j = n
      · have hσn : σ n = n := (congrArg σ hjn.symm).trans hσj
        have hσlt' : ∀ i : Nat, i < n → σ i < n := by
          intro i hi
          have h1 := hσlt i (Nat.lt_succ_of_lt hi)
          by_cases heq : σ i = n
          · have h2 := hτσ i (Nat.lt_succ_of_lt hi)
            rw [heq] at h2
            omega
          · omega
        have hτlt' : ∀ i : Nat, i < n → τ i < n := by
          intro i hi
          have h1 := hτlt i (Nat.lt_succ_of_lt hi)
          by_cases heq : τ i = n
          · have h2 := hστ i (Nat.lt_succ_of_lt hi)
            rw [heq, hσn] at h2
            omega
          · omega
        simp only [sumRange]
        rw [hσn, sumRange_bijection n f σ τ hσlt' hτlt'
          (fun i hi => hτσ i (Nat.lt_succ_of_lt hi))
          (fun i hi => hστ i (Nat.lt_succ_of_lt hi))]
      · have hjltn : j < n := by omega
        have hσnltn : σ n < n := by
          have h1 := hσlt n (Nat.lt_succ_self n)
          by_cases heq : σ n = n
          · have h2 := hτσ n (Nat.lt_succ_self n)
            rw [heq] at h2
            omega
          · omega
        let σ' : Nat → Nat := fun i => if i = j then σ n else σ i
        let τ' : Nat → Nat := fun i => if i = σ n then j else τ i
        have hσ'lt : ∀ i : Nat, i < n → σ' i < n := by
          intro i hi
          dsimp only [σ']
          split
          · exact hσnltn
          · next hij =>
            have h1 := hσlt i (Nat.lt_succ_of_lt hi)
            by_cases heq : σ i = n
            · have h2 := hτσ i (Nat.lt_succ_of_lt hi)
              rw [heq] at h2
              exact absurd h2.symm hij
            · omega
        have hτ'lt : ∀ i : Nat, i < n → τ' i < n := by
          intro i hi
          dsimp only [τ']
          split
          · exact hjltn
          · next hiσ =>
            have h1 := hτlt i (Nat.lt_succ_of_lt hi)
            by_cases heq : τ i = n
            · have h2 := hστ i (Nat.lt_succ_of_lt hi)
              rw [heq] at h2
              exact absurd h2.symm hiσ
            · omega
        have hτ'σ' : ∀ i : Nat, i < n → τ' (σ' i) = i := by
          intro i hi
          dsimp only [σ', τ']
          split
          · next hij => rw [if_pos rfl, hij]
          · next hij =>
            have hne : σ i ≠ σ n := by
              intro heq
              have h1 := hτσ i (Nat.lt_succ_of_lt hi)
              have h2 := hτσ n (Nat.lt_succ_self n)
              rw [heq] at h1
              omega
            rw [if_neg hne, hτσ i (Nat.lt_succ_of_lt hi)]
        have hσ'τ' : ∀ i : Nat, i < n → σ' (τ' i) = i := by
          intro i hi
          dsimp only [σ', τ']
          split
          · next hiσ => rw [if_pos rfl, hiσ]
          · next hiσ =>
            have hne : τ i ≠ j := by
              intro heq
              have h1 := hστ i (Nat.lt_succ_of_lt hi)
              rw [heq, hσj] at h1
              omega
            rw [if_neg hne, hστ i (Nat.lt_succ_of_lt hi)]
        simp only [sumRange]
        rw [sumRange_extract (fun i => f (σ i)) hjltn, hσj]
        have hcongr : sumRange n (fun i => if i = j then 0 else f (σ i)) =
            sumRange n (fun i => if i = j then 0 else f (σ' i)) := by
          apply sumRange_congr
          intro i _
          by_cases hij : i = j
          · rw [if_pos hij, if_pos hij]
          · rw [if_neg hij, if_neg hij]
            dsimp only [σ']
            rw [if_neg hij]
        rw [hcongr, add_assoc, add_comm (f n) (f (σ n)), ← add_assoc]
        have hσ'j : f (σ n) = f (σ' j) := by dsimp only [σ']; rw [if_pos rfl]
        rw [hσ'j, ← sumRange_extract (fun i => f (σ' i)) hjltn]
        rw [sumRange_bijection n f σ' τ' hσ'lt hτ'lt hτ'σ' hσ'τ']

private lemma pow_add_c {C : Type} [CommRing C] (x : C) (a : Nat) :
    ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | b + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add_c x a b, mul_assoc]

private lemma pow_mul_c {C : Type} [CommRing C] (x : C) (a : Nat) :
    ∀ b : Nat, x ^ (a * b) = (x ^ a) ^ b
  | 0 => by rw [Nat.mul_zero, pow_zero, pow_zero]
  | b + 1 => by rw [Nat.mul_succ, pow_add_c, pow_succ, pow_mul_c x a b]

private lemma pow_mod_eq {C : Type} [CommRing C] {p : Nat} {ζ : C} (hζp : ζ ^ p = 1) (n : Nat) :
    ζ ^ (n % p) = ζ ^ n := by
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have hpow : ζ ^ (p * (n / p)) = 1 := by
    rw [pow_mul_c, hζp]
    clear hdiv
    induction (n / p) with
    | zero => exact pow_zero 1
    | succ k ih => rw [pow_succ, ih, mul_one]
  calc ζ ^ (n % p) = 1 * ζ ^ (n % p) := (one_mul _).symm
    _ = ζ ^ (p * (n / p)) * ζ ^ (n % p) := by rw [hpow]
    _ = ζ ^ (p * (n / p) + n % p) := (pow_add_c ζ (p * (n / p)) (n % p)).symm
    _ = ζ ^ n := by rw [hdiv]

private lemma conj_zeta_pow {C : Type} [CommRing C] {conj : C → C} {p : Nat} {ζ : C}
    (hC : IsConjDomain C conj) (hζ : IsPrimitiveRootP conj p ζ) (a : Nat) (ha : a ≤ p) :
    conj (ζ ^ a) = ζ ^ (p - a) := by
  have hprod : ζ ^ a * conj (ζ ^ a) = 1 := by
    rw [conj_pow hC ζ a]
    clear ha
    induction a with
    | zero => rw [pow_zero, pow_zero, mul_one]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc ζ ^ k * ζ * (conj ζ ^ k * conj ζ)
          = (ζ ^ k * conj ζ ^ k) * (ζ * conj ζ) := by
            rw [mul_assoc, ← mul_assoc ζ (conj ζ ^ k) (conj ζ), mul_comm ζ (conj ζ ^ k),
              mul_assoc (conj ζ ^ k), ← mul_assoc]
        _ = 1 * 1 := by rw [ih, hζ.2.1]
        _ = 1 := mul_one 1
  have hsum : ζ ^ a * ζ ^ (p - a) = 1 := by
    rw [← pow_add_c, Nat.add_sub_cancel' ha, hζ.1]
  calc conj (ζ ^ a) = 1 * conj (ζ ^ a) := (one_mul _).symm
    _ = (ζ ^ (p - a) * ζ ^ a) * conj (ζ ^ a) := by rw [mul_comm (ζ ^ (p - a)), hsum]
    _ = ζ ^ (p - a) * (ζ ^ a * conj (ζ ^ a)) := mul_assoc _ _ _
    _ = ζ ^ (p - a) * 1 := by rw [hprod]
    _ = ζ ^ (p - a) := mul_one _

private lemma char_mod_eq {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C}
    (hχ : IsPrimitiveCharP conj p χ) (a : Nat) : χ (a % p) = χ a := by
  have hper : ∀ q r : Nat, χ (r + p * q) = χ r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hχ.1, ih]
  have hdiv : a % p + p * (a / p) = a := by
    rw [Nat.add_comm]
    exact Nat.div_add_mod a p
  calc χ (a % p) = χ (a % p + p * (a / p)) := (hper (a / p) (a % p)).symm
    _ = χ a := by rw [hdiv]

private lemma char_neg_one_sq {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C}
    (hp : IsPrimeNat p) (hχ : IsPrimitiveCharP conj p χ) :
    χ (p - 1) * χ (p - 1) = 1 := by
  have hp2 : 2 ≤ p := hp.1
  rw [← hχ.2.2.2.1, ← char_mod_eq hχ]
  have hmod : ((p - 1) * (p - 1)) % p = 1 := by
    have heq : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      have h1 : p - 1 = (p - 2) + 1 := by omega
      calc (p - 1) * (p - 1) = (p - 1) * ((p - 2) + 1) := congrArg ((p - 1) * ·) h1
        _ = (p - 1) * (p - 2) + (p - 1) := Nat.mul_succ (p - 1) (p - 2)
        _ = p * (p - 2) - (p - 2) + (p - 1) := by
            rw [Nat.sub_mul, Nat.one_mul]
        _ = p * (p - 2) + 1 := by
            have hle : p - 2 ≤ p * (p - 2) := Nat.le_mul_of_pos_left (p - 2) (by omega)
            omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, hχ.2.2.1]

private lemma conj_char_neg_one {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C}
    (hp : IsPrimeNat p) (hχ : IsPrimitiveCharP conj p χ) :
    conj (χ (p - 1)) = χ (p - 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hu := hχ.2.2.2.2.1 (p - 1) (by omega) (by omega)
  have hsq := char_neg_one_sq hp hχ
  calc conj (χ (p - 1)) = 1 * conj (χ (p - 1)) := (one_mul _).symm
    _ = (χ (p - 1) * χ (p - 1)) * conj (χ (p - 1)) := by rw [hsq]
    _ = χ (p - 1) * (χ (p - 1) * conj (χ (p - 1))) := mul_assoc _ _ _
    _ = χ (p - 1) * 1 := by rw [hu]
    _ = χ (p - 1) := mul_one _

private lemma char_p_sub {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C}
    (hp : IsPrimeNat p) (hχ : IsPrimitiveCharP conj p χ) {a : Nat} (ha1 : 1 ≤ a) (hap : a < p) :
    χ (p - a) = χ (p - 1) * χ a := by
  rw [← hχ.2.2.2.1, ← char_mod_eq hχ ((p - 1) * a)]
  have hp2 : 2 ≤ p := hp.1
  have hmod : ((p - 1) * a) % p = p - a := by
    have heq : (p - 1) * a = p * (a - 1) + (p - a) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
      have h1 : a ≤ p * a := Nat.le_mul_of_pos_left a (by omega)
      have h2 : p ≤ p * a := Nat.le_mul_of_pos_right p ha1
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]

end RingAndSumHelpers

section GaussSum

private lemma sum_char_eq_zero {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj) (hχ : IsPrimitiveCharP conj p χ) :
    sumRange p χ = 0 := by
  rcases hχ.2.2.2.2.2 with ⟨c, hc1, hcp, hχc⟩
  have hmul : χ c * sumRange p χ = sumRange p χ := by
    rw [sumRange_mul_left]
    have hcongr : sumRange p (fun a => χ c * χ a) = sumRange p (fun a => χ ((c * a) % p)) := by
      apply sumRange_congr
      intro a _
      rw [← hχ.2.2.2.1, char_mod_eq hχ]
    rw [hcongr]
    let ci := invMod p c
    have hci1 := invMod_pos hp hc1 hcp
    have hcip := invMod_lt (b := c) hp
    have hcci := mul_invMod_mod hp hc1 hcp
    apply sumRange_bijection p χ (fun a => (c * a) % p) (fun a => (ci * a) % p)
    · intro a _; exact Nat.mod_lt _ (by have := hp.1; omega)
    · intro a _; exact Nat.mod_lt _ (by have := hp.1; omega)
    · intro a ha
      have h1 : (ci * ((c * a) % p)) % p = ((c * ci) * a) % p := by
        rw [Nat.mul_mod ci ((c * a) % p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_comm ci c]
      rw [h1, Nat.mul_mod, hcci, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ha]
    · intro a ha
      have h1 : (c * ((ci * a) % p)) % p = ((c * ci) * a) % p := by
        rw [Nat.mul_mod c ((ci * a) % p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      rw [h1, Nat.mul_mod, hcci, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  have hdiff : (χ c - 1) * sumRange p χ = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  rcases hC.2.1 (χ c - 1) (sumRange p χ) hdiff with h1 | h2
  · exfalso
    have h3 := congrArg (fun z => z + 1) h1
    have h4 : χ c = 1 := by simpa [sub_add_cancel, zero_add] using h3
    exact hχc h4
  · exact h2

private lemma sum_zeta_pow_eq_zero {C : Type} [CommRing C] {conj : C → C} {p : Nat} {ζ : C}
    (hC : IsConjDomain C conj) (hζ : IsPrimitiveRootP conj p ζ)
    {m : Nat} (hm1 : 1 ≤ m) (hmp : m < p) :
    sumRange p (fun b => (ζ ^ m) ^ b) = 0 := by
  have hgeom := sumRange_geom (ζ ^ m) p
  have hpow : (ζ ^ m) ^ p = 1 := by
    rw [← pow_mul_c, Nat.mul_comm, pow_mul_c, hζ.1]
    clear hgeom hm1 hmp
    induction m with
    | zero => exact pow_zero 1
    | succ k ih => rw [pow_succ, ih, mul_one]
  rw [hpow, sub_self] at hgeom
  rcases hC.2.1 (ζ ^ m - 1) (sumRange p (fun b => (ζ ^ m) ^ b)) hgeom with h1 | h2
  · exfalso
    have h3 := congrArg (fun z => z + 1) h1
    have h4 : ζ ^ m = 1 := by simpa [sub_add_cancel, zero_add] using h3
    exact hζ.2.2 m hm1 hmp h4
  · exact h2

private lemma gaussSum_norm_sq {C : Type} [CommRing C] {conj : C → C} {p : Nat}
    {χ : Nat → C} {ζ : C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj)
    (hζ : IsPrimitiveRootP conj p ζ) (hχ : IsPrimitiveCharP conj p χ) :
    gaussSum p χ ζ * conj (gaussSum p χ ζ) = (p : C) := by
  have hp2 : 2 ≤ p := hp.1
  dsimp only [gaussSum]
  rw [conj_sumRange hC, sumRange_mul_right]
  have hswap0 :
      sumRange p (fun a => χ a * ζ ^ a * sumRange p (fun b => conj (χ b * ζ ^ b))) =
      sumRange p (fun b => sumRange p (fun a => χ a * ζ ^ a * conj (χ b * ζ ^ b))) := by
    have h1 : sumRange p (fun a => χ a * ζ ^ a * sumRange p (fun b => conj (χ b * ζ ^ b))) =
        sumRange p (fun a => sumRange p (fun b => χ a * ζ ^ a * conj (χ b * ζ ^ b))) := by
      apply sumRange_congr
      intro a _
      exact sumRange_mul_left _ _ p
    rw [h1, sumRange_comm]
  rw [hswap0]
  have hstep1' :
      sumRange p (fun b => sumRange p (fun a => χ a * ζ ^ a * conj (χ b * ζ ^ b))) =
      sumRange p (fun b => sumRange p (fun c => χ c * (if b = 0 then 0 else ζ ^ ((c * b + (p - b)) % p)))) := by
    apply sumRange_congr
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      apply sumRange_congr
      intro a _
      rw [hC.2.2.2.1, hχ.2.1, conj_zero hC, zero_mul, mul_zero, if_pos rfl, mul_zero]
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hbi1 := invMod_pos hp hb1 hb
      have hbip := invMod_lt (b := b) hp
      have hbbi := mul_invMod_mod hp hb1 hb
      have hreidx :
          sumRange p (fun a => χ a * ζ ^ a * conj (χ b * ζ ^ b)) =
          sumRange p (fun c => χ ((c * b) % p) * ζ ^ ((c * b) % p) * conj (χ b * ζ ^ b)) := by
        symm
        apply sumRange_bijection p (fun a => χ a * ζ ^ a * conj (χ b * ζ ^ b))
          (fun c => (c * b) % p) (fun c => (c * invMod p b) % p)
        · intro c _; exact Nat.mod_lt _ (by omega)
        · intro c _; exact Nat.mod_lt _ (by omega)
        · intro c hc
          have h1 : (((c * b) % p) * invMod p b) % p = (c * (b * invMod p b)) % p := by
            rw [Nat.mul_mod ((c * b) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
          rw [h1, Nat.mul_mod, hbbi, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hc]
        · intro c hc
          have h1 : (((c * invMod p b) % p) * b) % p = (c * (b * invMod p b)) % p := by
            rw [Nat.mul_mod ((c * invMod p b) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
              Nat.mul_comm (invMod p b) b]
          rw [h1, Nat.mul_mod, hbbi, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hc]
      rw [hreidx]
      apply sumRange_congr
      intro c _
      rw [if_neg hb0, char_mod_eq hχ, hχ.2.2.2.1, hC.2.2.2.1,
        conj_zeta_pow hC hζ b (Nat.le_of_lt hb), pow_mod_eq hζ.1, pow_mod_eq hζ.1,
        pow_add_c]
      have hχb := hχ.2.2.2.2.1 b hb1 hb
      calc χ c * χ b * ζ ^ (c * b) * (conj (χ b) * ζ ^ (p - b))
          = (χ c * χ b) * (ζ ^ (c * b) * (conj (χ b) * ζ ^ (p - b))) := mul_assoc _ _ _
        _ = (χ c * χ b) * (conj (χ b) * (ζ ^ (c * b) * ζ ^ (p - b))) := by
            rw [← mul_assoc (ζ ^ (c * b)), mul_comm (ζ ^ (c * b)) (conj (χ b)), mul_assoc (conj (χ b))]
        _ = χ c * (χ b * conj (χ b)) * (ζ ^ (c * b) * ζ ^ (p - b)) := by
            rw [← mul_assoc (χ c * χ b), mul_assoc (χ c)]
        _ = χ c * 1 * (ζ ^ (c * b) * ζ ^ (p - b)) := by rw [hχb]
        _ = χ c * (ζ ^ (c * b) * ζ ^ (p - b)) := by rw [mul_one]
  rw [hstep1', sumRange_comm]
  have hinner :
      sumRange p (fun c => sumRange p (fun b => χ c * (if b = 0 then 0 else ζ ^ ((c * b + (p - b)) % p)))) =
      sumRange p (fun c => if c = 1 then (p : C) - 1 else -χ c) := by
    apply sumRange_congr
    intro c hc
    rw [← sumRange_mul_left]
    by_cases hc0 : c = 0
    · subst hc0
      rw [if_neg (by omega), hχ.2.1, zero_mul, neg_zero_c]
    · by_cases hc1 : c = 1
      · subst hc1
        rw [if_pos rfl, hχ.2.2.1, one_mul]
        have hones :
            sumRange p (fun b => if b = 0 then (0 : C) else ζ ^ ((1 * b + (p - b)) % p)) =
            sumRange p (fun b => if b = 0 then (0 : C) else (1 : C)) := by
          apply sumRange_congr
          intro b hb
          by_cases hb0 : b = 0
          · rw [if_pos hb0, if_pos hb0]
          · rw [if_neg hb0, if_neg hb0]
            have hmod : (1 * b + (p - b)) % p = 0 := by
              have heq : 1 * b + (p - b) = p := by omega
              rw [heq, Nat.mod_self]
            rw [hmod, pow_zero]
        rw [hones]
        have hext := sumRange_extract (fun _ : Nat => (1 : C)) (n := p) (k := 0) (by omega)
        rw [sumRange_const_one] at hext
        have h1 := congrArg (fun z => z - 1) hext
        have hlhs : sumRange p (fun i => if i = 0 then (0 : C) else 1) + 1 - 1 =
            sumRange p (fun i => if i = 0 then (0 : C) else 1) := by
          rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
        rw [hlhs] at h1
        exact h1.symm
      · rw [if_neg hc1]
        have hm1 : 1 ≤ c - 1 := by omega
        have hmp : c - 1 < p := by omega
        have hgeom0 := sum_zeta_pow_eq_zero hC hζ hm1 hmp
        have hpow_eq :
            sumRange p (fun b => if b = 0 then (0 : C) else ζ ^ ((c * b + (p - b)) % p)) =
            sumRange p (fun b => if b = 0 then (0 : C) else (ζ ^ (c - 1)) ^ b) := by
          apply sumRange_congr
          intro b hb
          by_cases hb0 : b = 0
          · rw [if_pos hb0, if_pos hb0]
          · rw [if_neg hb0, if_neg hb0, ← pow_mul_c, ← pow_mod_eq hζ.1 ((c - 1) * b)]
            have hmod : (c * b + (p - b)) % p = ((c - 1) * b) % p := by
              have heq : c * b + (p - b) = (c - 1) * b + p := by
                have hcb : c * b = (c - 1) * b + b := by
                  have hcc : c = (c - 1) + 1 := by omega
                  calc c * b = ((c - 1) + 1) * b := by rw [← hcc]
                    _ = (c - 1) * b + b := by rw [Nat.add_mul, Nat.one_mul]
                omega
              rw [heq, Nat.add_mod_right]
            rw [hmod]
        rw [hpow_eq]
        have hext := sumRange_extract (fun b => (ζ ^ (c - 1)) ^ b) (n := p) (k := 0) (by omega)
        rw [hgeom0, pow_zero] at hext
        have h1 := congrArg (fun z => z + (-1)) hext
        have hrhs : sumRange p (fun i => if i = 0 then 0 else (ζ ^ (c - 1)) ^ i) + 1 + -1 =
            sumRange p (fun i => if i = 0 then 0 else (ζ ^ (c - 1)) ^ i) := by
          rw [add_assoc, add_neg_cancel, add_zero]
        rw [zero_add, hrhs] at h1
        rw [← h1, mul_neg, mul_one]
  rw [hinner]
  have hsumχ := sum_char_eq_zero hp hC hχ
  have hext1 := sumRange_extract χ (n := p) (k := 1) (by omega)
  rw [hsumχ, hχ.2.2.1] at hext1
  have hneg_sum : sumRange p (fun c => if c = 1 then (0 : C) else -χ c) = 1 := by
    have hneg : sumRange p (fun c => if c = 1 then (0 : C) else -χ c) =
        -(sumRange p (fun c => if c = 1 then (0 : C) else χ c)) := by
      have hadd0 : sumRange p (fun c => if c = 1 then (0 : C) else χ c) +
          sumRange p (fun c => if c = 1 then (0 : C) else -χ c) = 0 := by
        rw [← sumRange_add]
        have hfn : sumRange p (fun c => (if c = 1 then (0 : C) else χ c) +
            (if c = 1 then (0 : C) else -χ c)) = sumRange p (fun _ => (0 : C)) := by
          apply sumRange_congr
          intro c _
          by_cases hc1 : c = 1
          · rw [if_pos hc1, if_pos hc1, add_zero]
          · rw [if_neg hc1, if_neg hc1, add_neg_cancel]
        rw [hfn, sumRange_zero]
      have h1 := congrArg (fun z => -(sumRange p (fun c => if c = 1 then (0 : C) else χ c)) + z) hadd0
      simpa [← add_assoc, neg_add_cancel] using h1
    rw [hneg]
    have h1 := congrArg (fun z => -(sumRange p (fun c => if c = 1 then (0 : C) else χ c)) + z) hext1
    have hlhs : -(sumRange p (fun c => if c = 1 then (0 : C) else χ c)) + 0 =
        -(sumRange p (fun c => if c = 1 then (0 : C) else χ c)) := add_zero _
    have hrhs : -(sumRange p (fun c => if c = 1 then (0 : C) else χ c)) +
        (sumRange p (fun c => if c = 1 then (0 : C) else χ c) + 1) = 1 := by
      rw [← add_assoc, neg_add_cancel, zero_add]
    rw [hlhs, hrhs] at h1
    exact h1
  have hext2 := sumRange_extract (fun c => if c = 1 then (p : C) - 1 else -χ c)
    (n := p) (k := 1) (by omega)
  rw [if_pos rfl] at hext2
  have hcongr2 :
      sumRange p (fun i => if i = 1 then (0 : C) else if i = 1 then (p : C) - 1 else -χ i) =
      sumRange p (fun c => if c = 1 then (0 : C) else -χ c) := by
    apply sumRange_congr
    intro i _
    by_cases hi1 : i = 1
    · rw [if_pos hi1, if_pos hi1]
    · rw [if_neg hi1, if_neg hi1, if_neg hi1]
  rw [hext2, hcongr2, hneg_sum, add_comm, sub_add_cancel]

private lemma conj_gaussSum_eq {C : Type} [CommRing C] {conj : C → C} {p : Nat}
    {χ : Nat → C} {ζ : C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj)
    (hζ : IsPrimitiveRootP conj p ζ) (hχ : IsPrimitiveCharP conj p χ) :
    conj (gaussSum p χ ζ) = χ (p - 1) * gaussSum p (fun a => conj (χ a)) ζ := by
  have hp2 : 2 ≤ p := hp.1
  dsimp only [gaussSum]
  rw [conj_sumRange hC, sumRange_mul_left]
  let σ : Nat → Nat := fun a => if a = 0 then 0 else p - a
  have hσlt : ∀ i : Nat, i < p → σ i < p := by
    intro i hi; dsimp only [σ]; split <;> omega
  have hσσ : ∀ i : Nat, i < p → σ (σ i) = i := by
    intro i hi
    dsimp only [σ]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos rfl, hi0]
    · rw [if_neg hi0, if_neg (by omega)]; omega
  have hreidx := sumRange_bijection p (fun a => conj (χ a * ζ ^ a)) σ σ hσlt hσlt hσσ hσσ
  rw [← hreidx]
  apply sumRange_congr
  intro a ha
  by_cases ha0 : a = 0
  · subst ha0
    dsimp only [σ]
    rw [if_pos rfl, hC.2.2.2.1, hχ.2.1, conj_zero hC, zero_mul, zero_mul, mul_zero]
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    dsimp only [σ]
    rw [if_neg ha0, hC.2.2.2.1, char_p_sub hp hχ ha1 ha, hC.2.2.2.1,
      conj_char_neg_one hp hχ, conj_zeta_pow hC hζ (p - a) (by omega)]
    have hsub : p - (p - a) = a := by omega
    rw [hsub, mul_assoc]

private lemma gaussSum_reflection {C : Type} [CommRing C] {conj : C → C} {p : Nat}
    {χ : Nat → C} {ζ : C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj)
    (hζ : IsPrimitiveRootP conj p ζ) (hχ : IsPrimitiveCharP conj p χ) :
    gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ = χ (p - 1) * (p : C) := by
  have hnorm := gaussSum_norm_sq hp hC hζ hχ
  have hconj := conj_gaussSum_eq hp hC hζ hχ
  have hsq := char_neg_one_sq hp hχ
  calc gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ
      = 1 * (gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ) := (one_mul _).symm
    _ = (χ (p - 1) * χ (p - 1)) * (gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ) := by
        rw [hsq]
    _ = χ (p - 1) * (gaussSum p χ ζ * (χ (p - 1) * gaussSum p (fun a => conj (χ a)) ζ)) := by
        rw [mul_assoc, ← mul_assoc (χ (p - 1)) (gaussSum p χ ζ),
          mul_comm (χ (p - 1)) (gaussSum p χ ζ), mul_assoc (gaussSum p χ ζ)]
    _ = χ (p - 1) * (gaussSum p χ ζ * conj (gaussSum p χ ζ)) := by rw [← hconj]
    _ = χ (p - 1) * (p : C) := by rw [hnorm]

end GaussSum

section AtkinLi

private lemma sumRangeV_slash {V : Type} [AddCommGroup V]
    (slash : V → Mat2 → V) (hadd : ∀ v w M, slash (v + w) M = slash v M + slash w M)
    (M : Mat2) (g : Nat → V) :
    ∀ n : Nat, slash (sumRangeV n g) M = sumRangeV n (fun i => slash (g i) M)
  | 0 => by
      have h : slash 0 M + slash 0 M = slash 0 M + 0 := by rw [← hadd 0 0 M, add_zero, add_zero]
      have h2 := congrArg (fun z => -slash 0 M + z) h
      simpa [sumRangeV, ← add_assoc, neg_add_cancel] using h2
  | n + 1 => by simp only [sumRangeV, hadd, sumRangeV_slash slash hadd M g n]

private lemma sumRangeV_coeff1 {C V : Type} [CommRing C] [AddCommGroup V]
    (coeff1 : V → C) (hadd : ∀ v w, coeff1 (v + w) = coeff1 v + coeff1 w) (g : Nat → V) :
    ∀ n : Nat, coeff1 (sumRangeV n g) = sumRange n (fun i => coeff1 (g i))
  | 0 => by
      have h : coeff1 0 + coeff1 0 = coeff1 0 + 0 := by rw [← hadd 0 0, add_zero, add_zero]
      have h2 := congrArg (fun z => -coeff1 0 + z) h
      simpa [sumRangeV, sumRange, ← add_assoc, neg_add_cancel] using h2
  | n + 1 => by simp only [sumRangeV, sumRange, hadd, sumRangeV_coeff1 coeff1 hadd g n]

private lemma atkin_li_main {C V : Type} [CommRing C] [AddCommGroup V]
    {conj : C → C} {p k : Nat} {χ : Nat → C} {ζ p_wt a_p lam_p : C}
    {smul : C → V → V} {slash : V → Mat2 → V} {rho : V → V} {coeff1 : V → C} {f : V}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj)
    (hζ : IsPrimitiveRootP conj p ζ) (hχ : IsPrimitiveCharP conj p χ)
    (hF : IsPrimeLevelNewform conj p k χ ζ p_wt a_p lam_p smul slash rho coeff1 f) :
    lam_p * conj lam_p = 1 ∧
    a_p * lam_p = p_wt * χ (p - 1) * gaussSum p χ ζ ∧
    a_p = p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ ∧
    a_p * conj a_p = (p : C) ^ (k - 1) := by
  rcases hF with ⟨_, hpwt_sq, hpwt_conj, hsmul_assoc, hslash_add, hslash_smul, hslash_mul,
    hWp_sq, hrho_smul, hrho_rho, hrho_Wp, hcoeff_add, hcoeff_smul, hgamma0,
    hcoeff_f, hcoeff_rhof, hUp, hWp_f, hVp_zero, htrans⟩
  have hp2 : 2 ≤ p := hp.1
  have hsqχ := char_neg_one_sq hp hχ
  have hlam_norm : lam_p * conj lam_p = 1 := by
    have h1 : rho (slash f (frickeMat p)) = smul (conj lam_p) f := by
      rw [hWp_f, hrho_smul, hrho_rho]
    have h2 : smul (χ (p - 1)) (slash (rho f) (frickeMat p)) = smul (conj lam_p) f :=
      (hrho_Wp f).symm.trans h1
    -- Direct computation via coeff1:
    have h4 : slash (slash f (frickeMat p)) (frickeMat p) =
        smul (χ (p - 1)) f := by
      rw [hslash_mul, hWp_sq]
    have h5 : smul (χ (p - 1)) (slash (slash f (frickeMat p)) (frickeMat p)) =
        smul (χ (p - 1) * χ (p - 1)) f := by
      rw [h4, ← hsmul_assoc]
    have h6 : smul (χ (p - 1)) (slash (slash f (frickeMat p)) (frickeMat p)) =
        smul (lam_p * conj lam_p) f := by
      rw [hWp_f, hslash_smul, ← hsmul_assoc, mul_comm (χ (p - 1)) lam_p, hsmul_assoc, h2,
        ← hsmul_assoc]
    have h7 : coeff1 (smul (χ (p - 1) * χ (p - 1)) f) = coeff1 (smul (lam_p * conj lam_p) f) :=
      congrArg coeff1 (h5.symm.trans h6)
    rw [hcoeff_smul, hcoeff_smul, hcoeff_f, mul_one, mul_one, hsqχ] at h7
    exact h7.symm
  have hatkin : a_p * lam_p = p_wt * χ (p - 1) * gaussSum p χ ζ := by
    have hLHS : coeff1 (slash (smul a_p f) (frickeMat p)) = a_p * lam_p := by
      rw [hslash_smul, hWp_f, ← hsmul_assoc, hcoeff_smul, hcoeff_rhof, mul_one]
    have hRHS :
        coeff1 (slash (smul p_wt (sumRangeV p (fun b => slash f (1, (b : Int), 0, (p : Int)))))
          (frickeMat p)) =
        p_wt * sumRange p (fun b =>
          coeff1 (slash (slash f (1, (b : Int), 0, (p : Int))) (frickeMat p))) := by
      rw [hslash_smul, sumRangeV_slash slash hslash_add, hcoeff_smul,
        sumRangeV_coeff1 coeff1 hcoeff_add]
    have hterm :
        sumRange p (fun b => coeff1 (slash (slash f (1, (b : Int), 0, (p : Int))) (frickeMat p))) =
        sumRange p (fun b =>
          if b = 0 then (0 : C) else χ (invMod p b) * ζ ^ ((p - invMod p b) % p)) := by
      apply sumRange_congr
      intro b hb
      by_cases hb0 : b = 0
      · subst hb0
        rw [if_pos rfl, hslash_mul]
        have hmat : matMul (1, ((0 : Nat) : Int), 0, (p : Int)) (frickeMat p) =
            matMul (frickeMat p) ((p : Int), 0, 0, 1) := by
          dsimp only [matMul, frickeMat]
          simp
        rw [hmat, ← hslash_mul, hVp_zero]
      · rw [if_neg hb0]
        have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
        rcases exists_bezout_lift hp hb1 hb with ⟨v, hv⟩
        let u : Nat := invMod p b
        have hu_lt : u < p := invMod_lt (b := b) hp
        have hmat :
            matMul (1, (b : Int), 0, (p : Int)) (frickeMat p) =
            matMul ((b : Int), v, (p : Int), (u : Int)) ((p : Int), -(u : Int), 0, (p : Int)) := by
          dsimp only [matMul, frickeMat]
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
          · simp
          · have h1 : (b : Int) * -(u : Int) + v * (p : Int) = -1 := by
              dsimp only [u]
              rw [Int.mul_neg, Int.mul_comm v (p : Int)]
              omega
            simpa using h1.symm
          · simp
          · dsimp only
            rw [Int.mul_comm (u : Int) (p : Int), Int.mul_neg (p : Int) (u : Int), Int.add_left_neg]
            simp
        rw [hslash_mul, hmat, ← hslash_mul]
        have hdet : (b : Int) * (u : Int) - v * (p : Int) = 1 := by
          rw [Int.mul_comm v (p : Int)]
          exact hv
        have hdvd : (p : Int) ∣ (p : Int) := Int.dvd_refl (p : Int)
        rw [hgamma0 (b : Int) v (p : Int) (u : Int) hdet hdvd, hslash_smul, hcoeff_smul,
          htrans (u : Int), hcoeff_f, mul_one]
        have humod : ((u : Int) % (p : Int)).toNat = u := by
          have h1 : (u : Int) % (p : Int) = (u : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [h1]
          omega
        rw [humod]
    let invBij : Nat → Nat := fun b => if b = 0 then 0 else invMod p b
    have hinv_lt : ∀ i : Nat, i < p → invBij i < p := by
      intro i hi
      dsimp only [invBij]
      split
      · omega
      · exact invMod_lt hp
    have hinv_inv : ∀ i : Nat, i < p → invBij (invBij i) = i := by
      intro i hi
      dsimp only [invBij]
      by_cases hi0 : i = 0
      · rw [if_pos hi0, if_pos rfl, hi0]
      · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have hu1 := invMod_pos hp hi1 hi
        rw [if_neg hi0, if_neg (by omega), invMod_invMod hp hi1 hi]
    have hreidx1 :
        sumRange p (fun b => if b = 0 then (0 : C) else χ (invMod p b) * ζ ^ ((p - invMod p b) % p)) =
        sumRange p (fun u => χ u * ζ ^ ((p - u) % p)) := by
      have hcongr :
          sumRange p (fun b => if b = 0 then (0 : C) else χ (invMod p b) * ζ ^ ((p - invMod p b) % p)) =
          sumRange p (fun b => (fun u => χ u * ζ ^ ((p - u) % p)) (invBij b)) := by
        apply sumRange_congr
        intro b _
        dsimp only [invBij]
        by_cases hb0 : b = 0
        · rw [if_pos hb0, if_pos hb0, hχ.2.1, zero_mul]
        · rw [if_neg hb0, if_neg hb0]
      rw [hcongr]
      exact sumRange_bijection p (fun u => χ u * ζ ^ ((p - u) % p)) invBij invBij
        hinv_lt hinv_lt hinv_inv hinv_inv
    let negBij : Nat → Nat := fun a => if a = 0 then 0 else p - a
    have hneg_lt : ∀ i : Nat, i < p → negBij i < p := by
      intro i hi; dsimp only [negBij]; split <;> omega
    have hneg_neg : ∀ i : Nat, i < p → negBij (negBij i) = i := by
      intro i hi
      dsimp only [negBij]
      by_cases hi0 : i = 0
      · rw [if_pos hi0, if_pos rfl, hi0]
      · rw [if_neg hi0, if_neg (by omega)]; omega
    have hreidx2 :
        sumRange p (fun u => χ u * ζ ^ ((p - u) % p)) =
        χ (p - 1) * gaussSum p χ ζ := by
      rw [← sumRange_bijection p (fun u => χ u * ζ ^ ((p - u) % p)) negBij negBij
        hneg_lt hneg_lt hneg_neg hneg_neg]
      dsimp only [gaussSum]
      rw [sumRange_mul_left]
      apply sumRange_congr
      intro a ha
      dsimp only [negBij]
      by_cases ha0 : a = 0
      · rw [if_pos ha0, ha0, hχ.2.1, zero_mul, zero_mul, mul_zero]
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        rw [if_neg ha0, char_p_sub hp hχ ha1 ha]
        have hsub : (p - (p - a)) % p = a := by
          have h1 : p - (p - a) = a := by omega
          rw [h1, Nat.mod_eq_of_lt ha]
        rw [hsub, mul_assoc]
    have heq := congrArg (fun v => coeff1 (slash v (frickeMat p))) hUp
    rw [hLHS, hRHS, hterm, hreidx1, hreidx2, ← mul_assoc] at heq
    exact heq.symm
  have hap_eq : a_p = p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ := by
    calc a_p = a_p * 1 := (mul_one a_p).symm
      _ = a_p * (lam_p * conj lam_p) := by rw [hlam_norm]
      _ = (a_p * lam_p) * conj lam_p := (mul_assoc a_p lam_p (conj lam_p)).symm
      _ = (p_wt * χ (p - 1) * gaussSum p χ ζ) * conj lam_p := by rw [hatkin]
      _ = p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ := by
          rw [mul_assoc (p_wt * χ (p - 1)), mul_comm (gaussSum p χ ζ) (conj lam_p), ← mul_assoc]
  have hap_norm : a_p * conj a_p = (p : C) ^ (k - 1) := by
    have hgnorm := gaussSum_norm_sq hp hC hζ hχ
    have hχc := conj_char_neg_one hp hχ
    have hconja : conj a_p = p_wt * χ (p - 1) * lam_p * conj (gaussSum p χ ζ) := by
      rw [hap_eq, hC.2.2.2.1, hC.2.2.2.1, hC.2.2.2.1, hpwt_conj, hχc, hC.2.2.2.2.2]
    rw [hconja, hap_eq]
    calc p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ *
            (p_wt * χ (p - 1) * lam_p * conj (gaussSum p χ ζ))
        = (p_wt * p_wt) * (χ (p - 1) * χ (p - 1)) * (lam_p * conj lam_p) *
            (gaussSum p χ ζ * conj (gaussSum p χ ζ)) := by
          -- Pure commutative-associative rearrangement
          have h1 :
              p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ *
                (p_wt * χ (p - 1) * lam_p * conj (gaussSum p χ ζ)) =
              (p_wt * χ (p - 1) * conj lam_p * (p_wt * χ (p - 1) * lam_p)) *
                (gaussSum p χ ζ * conj (gaussSum p χ ζ)) := by
            rw [mul_assoc (p_wt * χ (p - 1) * conj lam_p),
              ← mul_assoc (gaussSum p χ ζ) (p_wt * χ (p - 1) * lam_p),
              mul_comm (gaussSum p χ ζ) (p_wt * χ (p - 1) * lam_p),
              mul_assoc (p_wt * χ (p - 1) * lam_p), ← mul_assoc]
          have h2 :
              p_wt * χ (p - 1) * conj lam_p * (p_wt * χ (p - 1) * lam_p) =
              (p_wt * χ (p - 1) * (p_wt * χ (p - 1))) * (lam_p * conj lam_p) := by
            rw [mul_assoc (p_wt * χ (p - 1)), ← mul_assoc (conj lam_p) (p_wt * χ (p - 1)),
              mul_comm (conj lam_p) (p_wt * χ (p - 1)), mul_assoc (p_wt * χ (p - 1)),
              ← mul_assoc, mul_comm (conj lam_p) lam_p]
          have h3 :
              p_wt * χ (p - 1) * (p_wt * χ (p - 1)) =
              (p_wt * p_wt) * (χ (p - 1) * χ (p - 1)) := by
            rw [mul_assoc p_wt, ← mul_assoc (χ (p - 1)) p_wt,
              mul_comm (χ (p - 1)) p_wt, mul_assoc p_wt, ← mul_assoc]
          rw [h1, h2, h3]
      _ = (p_wt * p_wt) * 1 * 1 * (p : C) := by rw [hsqχ, hlam_norm, hgnorm]
      _ = p_wt * p_wt * (p : C) := by rw [mul_one, mul_one]
      _ = (p : C) ^ (k - 1) := hpwt_sq
  exact ⟨hlam_norm, hatkin, hap_eq, hap_norm⟩

end AtkinLi

end OMA.S_mo_273945

theorem OMA.solution : type_of% @OMA.S_mo_273945.main := by
  intro C V _ _ conj p k χ ζ p_wt a_p lam_p smul slash rho coeff1 f hp hC hζ hχ hF
  have hgnorm := OMA.S_mo_273945.gaussSum_norm_sq hp hC hζ hχ
  have hgrefl := OMA.S_mo_273945.gaussSum_reflection hp hC hζ hχ
  rcases OMA.S_mo_273945.atkin_li_main hp hC hζ hχ hF with ⟨h1, h2, h3, h4⟩
  exact ⟨hgnorm, hgrefl, h1, h2, h3, h4⟩

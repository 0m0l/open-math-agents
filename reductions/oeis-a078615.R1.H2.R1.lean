import OMAReductions.R_oeis_a078615_R1

namespace OMA.R_oeis_a078615_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a078615

def H1 : Prop :=
  ∀ q b s p half : ℕ, q.Prime → q % 4 = 1 → Odd s → ¬ q ∣ s →
    p.Prime → p % 4 = 1 →
    let u := q ^ (4 * b + 1) * s ^ 2
    let block := (p + 1) * sigma 1 u
    ¬ p ∣ u → 0 < half → 3 ∣ s → half.factorization 3 + block.factorization 3 = 1 →
      (4 ^ half - 1) * block ≠ (2 * rad u * p) ^ 2

def H2 : Prop :=
  ∀ q b s p half witness : ℕ, q.Prime → q % 4 = 1 → Odd s → ¬ q ∣ s →
    p.Prime → p % 4 = 1 →
    let u := q ^ (4 * b + 1) * s ^ 2
    let block := (p + 1) * sigma 1 u
    let mersenne := 2 ^ (2 * half + 1) - 1
    ¬ p ∣ u → 0 < half → witness.Prime → witness % 8 = 7 → witness ∣ s →
      mersenne.factorization witness = 1 → block.factorization witness = 1 →
      mersenne * block ≠ (2 * rad u * p) ^ 2

lemma squarefree_core {u p : ℕ} (hu : Odd u) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hpnot : ¬ p ∣ u) : Squarefree (2 * rad u * p) := by
  have divides : rad u ∣ u := Nat.prod_primeFactors_dvd u
  have first : Nat.Coprime 2 (rad u) := Nat.coprime_two_left.mpr (hu.of_dvd_nat divides)
  have second : p.Coprime (2 * rad u) := hp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases hp.dvd_mul.mp h with htwo | hrad
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo
      omega
    · exact hpnot (hrad.trans divides))
  have hrad : Squarefree (rad u) := by
    unfold rad
    rw [← Nat.radical_eq_prod_primeFactors]
    exact UniqueFactorizationMonoid.squarefree_radical
  exact (Nat.squarefree_mul second.symm).mpr
    ⟨(Nat.squarefree_mul first).mpr ⟨Nat.prime_two.prime.squarefree, hrad⟩, hp.prime.squarefree⟩

lemma ledger {mersenne block core : ℕ} (hs : Squarefree core) (identity : mersenne * block = core ^ 2)
    (prime : ℕ) : mersenne.factorization prime + block.factorization prime = 2 * core.factorization prime := by
  have hprod : mersenne * block ≠ 0 := identity ▸ pow_ne_zero 2 hs.ne_zero
  obtain ⟨hm, hb⟩ := mul_ne_zero_iff.mp hprod
  have account := congrArg (fun n : ℕ => n.factorization prime) identity
  simpa only [Nat.factorization_mul hm hb, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] using account

lemma reaches_square {q b s p prime : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hr : prime.Prime) (hr4 : prime % 4 = 3)
    (reaches : prime ∣ 2 * rad (q ^ (4 * b + 1) * s ^ 2) * p) : prime ∣ s := by
  rcases hr.dvd_mul.mp reaches with left | right
  · rcases hr.dvd_mul.mp left with two | radical
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp two
      omega
    · have inside := radical.trans (Nat.prod_primeFactors_dvd (q ^ (4 * b + 1) * s ^ 2))
      rcases hr.dvd_mul.mp inside with first | square
      · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow first)
        omega
      · exact hr.dvd_of_dvd_pow square
  · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp right
    omega

lemma val_four_mersenne {half : ℕ} (hh : 0 < half) :
    (4 ^ half - 1).factorization 3 = 1 + half.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have lift := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide : Odd 3) (by decide) (by decide) (by decide) hh.ne'
  rw [Nat.factorization_def _ (by decide : Nat.Prime 3), Nat.factorization_def _ (by decide : Nat.Prime 3)]
  simpa using lift

lemma odd_factor_to_first_power {mersenne : ℕ} (residue : mersenne % 4 = 3)
    (small : ∀ r : ℕ, mersenne.factorization r ≤ 2) :
    ∃ prime : ℕ, prime.Prime ∧ prime % 4 = 3 ∧ mersenne.factorization prime = 1 := by
  have nonzero : mersenne ≠ 0 := by omega
  have odd : Odd mersenne := Nat.odd_iff.mpr (by omega)
  by_contra! none
  have pieces (prime : ℕ) (inside : prime ∈ mersenne.primeFactors) :
      prime ^ mersenne.factorization prime ≡ 1 [MOD 4] := by
    have hr := Nat.prime_of_mem_primeFactors inside
    have hd := Nat.dvd_of_mem_primeFactors inside
    have parity := Nat.odd_iff.mp (odd.of_dvd_nat hd)
    have pos := hr.factorization_pos_of_dvd nonzero hd
    have upper := small prime
    rcases (show mersenne.factorization prime = 1 ∨ mersenne.factorization prime = 2 by omega) with one | two
    · have hfour : prime % 4 = 1 := by
        by_contra bad
        exact none prime hr (by omega) one
      simpa only [one, pow_one] using (show prime ≡ 1 [MOD 4] from hfour)
    · change prime ^ mersenne.factorization prime % 4 = 1 % 4
      rw [two, Nat.pow_mod]
      rcases (show prime % 4 = 1 ∨ prime % 4 = 3 by omega) with good | good <;> rw [good]
  have whole := Nat.ModEq.prod (s := mersenne.primeFactors) (g := fun _ => 1) pieces
  rw [← Nat.prod_primeFactors_pow_factorization nonzero, Finset.prod_const_one] at whole
  change mersenne % 4 = 1 % 4 at whole
  omega

lemma odd_mersenne_residue {half prime : ℕ} (hr : prime.Prime) (hr4 : prime % 4 = 3)
    (hd : prime ∣ 2 ^ (2 * half + 1) - 1) : prime % 8 = 7 := by
  let : Fact prime.Prime := ⟨hr⟩
  have large : 1 ≤ 2 ^ (2 * half + 1) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have zero : ((2 ^ (2 * half + 1) - 1 : ℕ) : ZMod prime) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod prime) prime _).mpr hd
  rw [Nat.cast_sub large, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at zero
  have square : IsSquare (2 : ZMod prime) := by
    refine ⟨2 ^ (half + 1), ?_⟩
    calc
      (2 : ZMod prime) = 2 ^ (2 * half + 1) * 2 := by rw [zero, one_mul]
      _ = 2 ^ (half + 1) * 2 ^ (half + 1) := by rw [← pow_succ, ← pow_add]; congr 1; omega
  rcases (ZMod.exists_sq_eq_two_iff (by omega : prime ≠ 2)).mp square with wrong | good
  · omega
  · exact good

theorem main : H1 → H2 → OMA.R_oeis_a078615_R1.H2 := by
  intro evenCase oddCase q b s d hq hq4 hs hqs
  dsimp only
  intro _many hd hd4 hp hpnot hsigma j failure
  let p := d - 1
  let u := q ^ (4 * b + 1) * s ^ 2
  let block := (p + 1) * sigma 1 u
  let core := 2 * rad u * p
  let mersenne := 2 ^ (j + 2) - 1
  have hprime : p.Prime := hp
  have deq : p + 1 = d := by dsimp [p]; omega
  have hp4 : p % 4 = 1 := by dsimp [p]; omega
  have hqu : Odd q := Nat.odd_iff.mpr (by omega)
  have hu : Odd u := hqu.pow.mul hs.pow
  have coreSq : Squarefree core := squarefree_core hu hprime hp4 hpnot
  have divided : (4 * a u / d * p ^ 2) / sigma 1 u = mersenne := by
    change (4 * a u / d * p ^ 2) / sigma 1 u + 1 = 2 ^ (j + 2) at failure
    exact (Nat.add_sub_cancel _ 1).symm.trans (congrArg (fun n : ℕ => n - 1) failure)
  have undivided : mersenne * sigma 1 u = (4 * a u / d) * p ^ 2 := by
    rw [← divided, Nat.div_mul_cancel hsigma]
  have identity : mersenne * block = core ^ 2 := by
    calc
      mersenne * block = (mersenne * sigma 1 u) * d := by dsimp [block]; rw [deq]; ring
      _ = ((4 * a u / d) * d) * p ^ 2 := by rw [undivided]; ring
      _ = core ^ 2 := by rw [Nat.div_mul_cancel hd]; dsimp [core, a]; ring
  have reaches (prime : ℕ) (hr : prime.Prime) (hdv : prime ∣ mersenne) : prime ∣ core :=
    hr.dvd_of_dvd_pow (show prime ∣ core ^ 2 from identity ▸ hdv.trans (dvd_mul_right mersenne block))
  have residue : mersenne % 4 = 3 := by
    dsimp [mersenne]; rw [pow_add]; have positive : 0 < 2 ^ j := by positivity
    norm_num; omega
  have mpos : mersenne ≠ 0 := by omega
  rcases Nat.even_or_odd (j + 2) with ⟨half, he⟩ | ⟨half, he⟩
  · have hhalf : 0 < half := by omega
    have form : mersenne = 4 ^ half - 1 := by
      dsimp [mersenne]; rw [show j + 2 = 2 * half by omega, pow_mul]; rfl
    have hv : mersenne.factorization 3 = 1 + half.factorization 3 := form ▸ val_four_mersenne hhalf
    have three : Nat.Prime 3 := by decide
    have hdv : 3 ∣ mersenne := (three.dvd_iff_one_le_factorization mpos).mpr (by omega)
    have into := reaches 3 three hdv
    have hsin := reaches_square hq hq4 hprime hp4 three (by decide) into
    have exactCore := Nat.factorization_eq_one_of_squarefree coreSq three into
    have counts := ledger coreSq identity 3
    have needed : half.factorization 3 + block.factorization 3 = 1 := by omega
    exact evenCase q b s p half hq hq4 hs hqs hprime hp4 hpnot hhalf hsin needed (form ▸ identity)
  · have hhalf : 0 < half := by omega
    have form : mersenne = 2 ^ (2 * half + 1) - 1 := by dsimp [mersenne]; rw [he]
    have small (prime : ℕ) : mersenne.factorization prime ≤ 2 := by
      have h := ledger coreSq identity prime
      have cap := coreSq.natFactorization_le_one prime
      omega
    obtain ⟨prime, hr, hr4, hone⟩ := odd_factor_to_first_power residue small
    have hdv : prime ∣ mersenne := (hr.dvd_iff_one_le_factorization mpos).mpr (by omega)
    have into := reaches prime hr hdv
    have hr8 := odd_mersenne_residue hr hr4 (form ▸ hdv)
    have hsin := reaches_square hq hq4 hprime hp4 hr hr4 into
    have exactCore := Nat.factorization_eq_one_of_squarefree coreSq hr into
    have accounts := ledger coreSq identity prime
    have hblock : block.factorization prime = 1 := by omega
    exact oddCase q b s p half prime hq hq4 hs hqs hprime hp4 hpnot hhalf hr hr8 hsin
      (form ▸ hone) hblock (form ▸ identity)

end OMA.R_oeis_a078615_R1_H2_R1

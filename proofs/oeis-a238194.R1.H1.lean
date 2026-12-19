import OMAReductions.R_oeis_a238194_R1
import Mathlib

open OMA.S_oeis_a238194 OMA.R_oeis_a238194_R1

namespace OMA.P_oeis_a238194_R1_H1

def listedList : List ℕ :=
  [130, 257, 487, 528, 815, 897, 1176, 1225, 1320, 1373, 1430, 2029, 2050, 2084, 2198, 2247,
   2526, 2608, 2895, 2936, 2958, 3166, 3679, 3849, 3909, 3950, 4237, 4319, 4598, 4647, 4723,
   4795, 5472, 5487, 5620, 5669, 5948, 6030, 6317, 6358, 6588, 6677, 6936, 7101]

def memList (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => x == y || memList x ys

private lemma memList_iff (x : ℕ) : ∀ l : List ℕ, memList x l = true ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [memList]
  | cons y ys ih => simp [memList, ih]

private lemma mem_listed_iff (n : ℕ) : memList n listedList = true ↔ n ∈ listed := by
  rw [memList_iff]
  simp [listedList, listed]

/-- Structural-recursion modular exponentiation for `e < 2^13`. -/
def modPowAux (fuel base acc e m : ℕ) : ℕ :=
  match fuel with
  | 0 => acc % m
  | fuel + 1 =>
    if e == 0 then acc % m
    else
      let acc' := if e % 2 == 1 then (acc * base) % m else acc
      modPowAux fuel ((base * base) % m) acc' (e / 2) m

def modPow (a e m : ℕ) : ℕ := modPowAux 13 (a % m) 1 e m

private lemma modPowAux_eq : ∀ fuel base acc e m : ℕ, e < 2 ^ fuel →
    modPowAux fuel base acc e m = (acc * base ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro base acc e m he
      have : e = 0 := by omega
      subst this
      simp [modPowAux]
  | succ fuel ih =>
      intro base acc e m he
      dsimp only [modPowAux]
      by_cases he0 : e = 0
      · subst he0
        simp
      · have hne : (e == 0) = false := by simp [he0]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have he2 : e / 2 < 2 ^ fuel := by
          rw [pow_succ'] at he
          omega
        rw [ih ((base * base) % m) (if e % 2 == 1 then (acc * base) % m else acc) (e / 2) m he2]
        by_cases hodd : e % 2 = 1
        · have hodd_b : (e % 2 == 1) = true := by simp [hodd]
          simp only [hodd_b, ↓reduceIte]
          calc
            ((acc * base) % m * ((base * base) % m) ^ (e / 2)) % m
                = (((acc * base) % m) * ((((base * base) % m) ^ (e / 2)) % m)) % m := by
                    rw [Nat.mul_mod, Nat.mod_mod]
            _ = (((acc * base) % m) * ((base * base) ^ (e / 2) % m)) % m := by
                    rw [← Nat.pow_mod]
            _ = ((acc * base) * (base * base) ^ (e / 2)) % m := by
                    rw [← Nat.mul_mod]
            _ = (acc * (base * (base ^ 2) ^ (e / 2))) % m := by
                    rw [show base * base = base ^ 2 by ring, mul_assoc]
            _ = (acc * base ^ e) % m := by
                    rw [← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        · have hodd_b : (e % 2 == 1) = false := by simp [hodd]
          simp only [hodd_b, Bool.false_eq_true, ↓reduceIte]
          have hexp : e = 2 * (e / 2) := by omega
          calc
            (acc * ((base * base) % m) ^ (e / 2)) % m
                = (acc % m * (((base * base) % m) ^ (e / 2) % m)) % m := by
                    rw [Nat.mul_mod]
            _ = (acc % m * ((base * base) ^ (e / 2) % m)) % m := by
                    rw [← Nat.pow_mod]
            _ = (acc * (base * base) ^ (e / 2)) % m := by
                    rw [← Nat.mul_mod]
            _ = (acc * (base ^ 2) ^ (e / 2)) % m := by
                    rw [show base * base = base ^ 2 by ring]
            _ = (acc * base ^ e) % m := by
                    rw [← pow_mul, ← hexp]

private lemma modPow_eq {a e m : ℕ} (he : e < 2 ^ 13) :
    modPow a e m = (a ^ e) % m := by
  dsimp only [modPow]
  rw [modPowAux_eq 13 (a % m) 1 e m he, one_mul, ← Nat.pow_mod]

def hitOfPows (p k cur prev : ℕ) : Bool :=
  let m := p * p
  if k % 2 == 0 then (cur + prev) % m == 0 else cur == prev

private lemma hitOfPows_iff {p k : ℕ} (_hp : 2 ≤ p) (hk : 2 ≤ k) :
    hitOfPows p k ((k ^ k) % (p * p)) (((k - 1) ^ (k - 1)) % (p * p)) = true ↔
      ((p * p : ℕ) : ℤ) ∣ v k := by
  let m := p * p
  dsimp only [hitOfPows]
  change (if k % 2 == 0 then ((k ^ k % m) + ((k - 1) ^ (k - 1) % m)) % m == 0
    else k ^ k % m == (k - 1) ^ (k - 1) % m) = true ↔ ((m : ℕ) : ℤ) ∣ v k
  dsimp only [v]
  by_cases heven : k % 2 = 0
  · have hbe : (k % 2 == 0) = true := by simp [heven]
    simp only [hbe, ↓reduceIte, beq_iff_eq]
    have hk_ev : Even k := Nat.even_iff.mpr heven
    have hv_eq : (k : ℤ) ^ k + (-1) ^ k * ((k : ℤ) - 1) ^ (k - 1) =
        ((k ^ k + (k - 1) ^ (k - 1) : ℕ) : ℤ) := by
      rw [hk_ev.neg_one_pow, one_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hv_eq, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod]
  · have hbe : (k % 2 == 0) = false := by simp [heven]
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    have hv_eq : (k : ℤ) ^ k + (-1) ^ k * ((k : ℤ) - 1) ^ (k - 1) =
        ((k ^ k : ℕ) : ℤ) - (((k - 1) ^ (k - 1) : ℕ) : ℤ) := by
      rw [hk_odd.neg_one_pow, neg_one_mul, ← sub_eq_add_neg, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hv_eq]
    constructor
    · intro heq
      have h1 := Nat.div_add_mod (k ^ k) m
      have h2 := Nat.div_add_mod ((k - 1) ^ (k - 1)) m
      refine ⟨((k ^ k / m : ℕ) : ℤ) - (((k - 1) ^ (k - 1) / m : ℕ) : ℤ), ?_⟩
      have h1Z : ((k ^ k : ℕ) : ℤ) = (m : ℤ) * ((k ^ k / m : ℕ) : ℤ) + ((k ^ k % m : ℕ) : ℤ) := by exact_mod_cast h1.symm
      have h2Z : (((k - 1) ^ (k - 1) : ℕ) : ℤ) = (m : ℤ) * (((k - 1) ^ (k - 1) / m : ℕ) : ℤ) + (((k - 1) ^ (k - 1) % m : ℕ) : ℤ) := by exact_mod_cast h2.symm
      have heqZ : ((k ^ k % m : ℕ) : ℤ) = (((k - 1) ^ (k - 1) % m : ℕ) : ℤ) := by exact_mod_cast heq
      linarith
    · rintro ⟨c, hc⟩
      have ha : ((k ^ k : ℕ) : ℤ) = (((k - 1) ^ (k - 1) : ℕ) : ℤ) + (m : ℤ) * c := by linarith
      have hmod : ((k ^ k : ℕ) : ℤ) % (m : ℤ) = (((k - 1) ^ (k - 1) : ℕ) : ℤ) % (m : ℤ) := by
        rw [ha, Int.add_mul_emod_self_left]
      exact_mod_cast hmod

def allMultiplesListed (p T start : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if 7101 < start then true
      else memList start listedList && allMultiplesListed p T (start + T) fuel

private lemma allMultiplesListed_sound (p T : ℕ) (_hT : 0 < T) :
    ∀ fuel start : ℕ, allMultiplesListed p T start fuel = true →
      ∀ j : ℕ, start + j * T ≤ 7101 → start + j * T < start + fuel * T →
        start + j * T ∈ listed := by
  intro fuel
  induction fuel with
  | zero =>
      intro start _ j _ hj
      simp at hj
  | succ fuel ih =>
      intro start hc j hj_le hj_fuel
      dsimp only [allMultiplesListed] at hc
      split_ifs at hc with hgt
      · omega
      · rw [Bool.and_eq_true] at hc
        rcases j with _ | j
        · simpa using (mem_listed_iff start).mp hc.1
        · have hrec := ih (start + T) hc.2 j (by nlinarith) (by nlinarith)
          rwa [show start + T + j * T = start + (j + 1) * T by ring] at hrec

def checkResidueRange (p T start prevPow : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
      let k := 2 + start
      let cur := modPow k k (p * p)
      (if hitOfPows p k cur prevPow then allMultiplesListed p T k 7100 else true) &&
      checkResidueRange p T (start + 1) cur len

def checkBlk (p T start len : ℕ) : Bool :=
  checkResidueRange p T start (modPow (1 + start) (1 + start) (p * p)) len

private lemma checkResidueRange_sound (p : ℕ) (hp : 2 ≤ p) (hT_pos : 0 < p * (p - 1))
    (hT_le : p * (p - 1) ≤ 7100) :
    ∀ len start prevPow : ℕ, start + len ≤ p * (p - 1) →
      prevPow = ((1 + start) ^ (1 + start)) % (p * p) →
      checkResidueRange p (p * (p - 1)) start prevPow len = true →
      ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
        start ≤ (n - 2) % (p * (p - 1)) → (n - 2) % (p * (p - 1)) < start + len →
        ¬ ((p * p : ℕ) : ℤ) ∣ v (2 + (n - 2) % (p * (p - 1))) := by
  intro len
  induction len with
  | zero => intro start _ _ _ _ n _ _ _ h1 h2; omega
  | succ len ih =>
      intro start prevPow hbound hprev hc n hn2 hn7 hnot hr1 hr2
      dsimp only [checkResidueRange] at hc
      rw [Bool.and_eq_true] at hc
      rcases hc with ⟨hcur, hrest⟩
      have hlt13 : 2 + start < 2 ^ 13 := by omega
      have hcur_eq : modPow (2 + start) (2 + start) (p * p) =
          ((2 + start) ^ (2 + start)) % (p * p) := modPow_eq hlt13
      rcases eq_or_lt_of_le hr1 with hr_eq | hr_lt
      · intro hdvd
        have hprev' : prevPow = (((2 + start - 1) ^ (2 + start - 1)) % (p * p)) := by
          simpa [show 2 + start - 1 = 1 + start by omega] using hprev
        have htrue : hitOfPows p (2 + start) (modPow (2 + start) (2 + start) (p * p)) prevPow = true := by
          rw [hcur_eq, hprev']
          exact (hitOfPows_iff hp (by omega)).mpr (by rwa [hr_eq])
        rw [if_pos htrue] at hcur
        let j := (n - 2) / (p * (p - 1))
        have hdiv : 2 + start + j * (p * (p - 1)) = n := by
          have hmd := Nat.div_add_mod (n - 2) (p * (p - 1))
          dsimp [j]
          rw [mul_comm ((n - 2) / (p * (p - 1))) (p * (p - 1))]
          omega
        have hj_lt : j < 7100 := by
          have : j ≤ j * (p * (p - 1)) := Nat.le_mul_of_pos_right j hT_pos
          omega
        have hmem := allMultiplesListed_sound p (p * (p - 1)) hT_pos 7100 (2 + start) hcur j
          (by omega) (by nlinarith)
        rw [hdiv] at hmem
        exact hnot hmem
      · exact ih (start + 1) (modPow (2 + start) (2 + start) (p * p)) (by omega)
          (by simpa [show 1 + (start + 1) = 2 + start by omega] using hcur_eq)
          hrest n hn2 hn7 hnot (by omega) (by omega)

private lemma checkBlk_sound (p : ℕ) (hp : 2 ≤ p) (hT_pos : 0 < p * (p - 1))
    (hT_le : p * (p - 1) ≤ 7100) (len start : ℕ) (hbound : start + len ≤ p * (p - 1))
    (hc : checkBlk p (p * (p - 1)) start len = true) :
    ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
      start ≤ (n - 2) % (p * (p - 1)) → (n - 2) % (p * (p - 1)) < start + len →
      ¬ ((p * p : ℕ) : ℤ) ∣ v (2 + (n - 2) % (p * (p - 1))) := by
  have h13 : 1 + start < 2 ^ 13 := by omega
  exact checkResidueRange_sound p hp hT_pos hT_le len start
    (modPow (1 + start) (1 + start) (p * p)) hbound (modPow_eq h13) hc

def isPrime85 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 ||
  (1 < p && !(p % 2 == 0) && !(p % 3 == 0) && !(p % 5 == 0) && !(p % 7 == 0))

private lemma isPrime85_of_prime {p : ℕ} (hp : p.Prime) : isPrime85 p = true := by
  dsimp only [isPrime85]
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  have hp1 := hp.one_lt
  have hd2 : p % 2 ≠ 0 := fun hm => by rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have hd3 : p % 3 ≠ 0 := fun hm => by rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have hd5 : p % 5 ≠ 0 := fun hm => by rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have hd7 : p % 7 ≠ 0 := fun hm => by rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  simp [h2, h3, h5, h7, hp1, hd2, hd3, hd5, hd7]

private theorem blk_0 : checkBlk 2 2 0 2 = true := by decide +kernel
private theorem blk_1 : checkBlk 3 6 0 6 = true := by decide +kernel
private theorem blk_2 : checkBlk 5 20 0 20 = true := by decide +kernel
private theorem blk_3 : checkBlk 7 42 0 42 = true := by decide +kernel
private theorem blk_4 : checkBlk 11 110 0 110 = true := by decide +kernel
private theorem blk_5 : checkBlk 13 156 0 156 = true := by decide +kernel
private theorem blk_6 : checkBlk 17 272 0 272 = true := by decide +kernel
private theorem blk_7 : checkBlk 19 342 0 342 = true := by decide +kernel
private theorem blk_8 : checkBlk 23 506 0 400 = true := by decide +kernel
private theorem blk_9 : checkBlk 23 506 400 106 = true := by decide +kernel
private theorem blk_10 : checkBlk 29 812 0 400 = true := by decide +kernel
private theorem blk_11 : checkBlk 29 812 400 400 = true := by decide +kernel
private theorem blk_12 : checkBlk 29 812 800 12 = true := by decide +kernel
private theorem blk_13 : checkBlk 31 930 0 400 = true := by decide +kernel
private theorem blk_14 : checkBlk 31 930 400 400 = true := by decide +kernel
private theorem blk_15 : checkBlk 31 930 800 130 = true := by decide +kernel
private theorem blk_16 : checkBlk 37 1332 0 400 = true := by decide +kernel
private theorem blk_17 : checkBlk 37 1332 400 400 = true := by decide +kernel
private theorem blk_18 : checkBlk 37 1332 800 400 = true := by decide +kernel
private theorem blk_19 : checkBlk 37 1332 1200 132 = true := by decide +kernel
private theorem blk_20 : checkBlk 41 1640 0 400 = true := by decide +kernel
private theorem blk_21 : checkBlk 41 1640 400 400 = true := by decide +kernel
private theorem blk_22 : checkBlk 41 1640 800 400 = true := by decide +kernel
private theorem blk_23 : checkBlk 41 1640 1200 400 = true := by decide +kernel
private theorem blk_24 : checkBlk 41 1640 1600 40 = true := by decide +kernel
private theorem blk_25 : checkBlk 43 1806 0 400 = true := by decide +kernel
private theorem blk_26 : checkBlk 43 1806 400 400 = true := by decide +kernel
private theorem blk_27 : checkBlk 43 1806 800 400 = true := by decide +kernel
private theorem blk_28 : checkBlk 43 1806 1200 400 = true := by decide +kernel
private theorem blk_29 : checkBlk 43 1806 1600 206 = true := by decide +kernel
private theorem blk_30 : checkBlk 47 2162 0 400 = true := by decide +kernel
private theorem blk_31 : checkBlk 47 2162 400 400 = true := by decide +kernel
private theorem blk_32 : checkBlk 47 2162 800 400 = true := by decide +kernel
private theorem blk_33 : checkBlk 47 2162 1200 400 = true := by decide +kernel
private theorem blk_34 : checkBlk 47 2162 1600 400 = true := by decide +kernel
private theorem blk_35 : checkBlk 47 2162 2000 162 = true := by decide +kernel
private theorem blk_36 : checkBlk 53 2756 0 400 = true := by decide +kernel
private theorem blk_37 : checkBlk 53 2756 400 400 = true := by decide +kernel
private theorem blk_38 : checkBlk 53 2756 800 400 = true := by decide +kernel
private theorem blk_39 : checkBlk 53 2756 1200 400 = true := by decide +kernel
private theorem blk_40 : checkBlk 53 2756 1600 400 = true := by decide +kernel
private theorem blk_41 : checkBlk 53 2756 2000 400 = true := by decide +kernel
private theorem blk_42 : checkBlk 53 2756 2400 356 = true := by decide +kernel
private theorem blk_43 : checkBlk 59 3422 0 400 = true := by decide +kernel
private theorem blk_44 : checkBlk 59 3422 400 400 = true := by decide +kernel
private theorem blk_45 : checkBlk 59 3422 800 400 = true := by decide +kernel
private theorem blk_46 : checkBlk 59 3422 1200 400 = true := by decide +kernel
private theorem blk_47 : checkBlk 59 3422 1600 400 = true := by decide +kernel
private theorem blk_48 : checkBlk 59 3422 2000 400 = true := by decide +kernel
private theorem blk_49 : checkBlk 59 3422 2400 400 = true := by decide +kernel
private theorem blk_50 : checkBlk 59 3422 2800 400 = true := by decide +kernel
private theorem blk_51 : checkBlk 59 3422 3200 222 = true := by decide +kernel
private theorem blk_52 : checkBlk 61 3660 0 400 = true := by decide +kernel
private theorem blk_53 : checkBlk 61 3660 400 400 = true := by decide +kernel
private theorem blk_54 : checkBlk 61 3660 800 400 = true := by decide +kernel
private theorem blk_55 : checkBlk 61 3660 1200 400 = true := by decide +kernel
private theorem blk_56 : checkBlk 61 3660 1600 400 = true := by decide +kernel
private theorem blk_57 : checkBlk 61 3660 2000 400 = true := by decide +kernel
private theorem blk_58 : checkBlk 61 3660 2400 400 = true := by decide +kernel
private theorem blk_59 : checkBlk 61 3660 2800 400 = true := by decide +kernel
private theorem blk_60 : checkBlk 61 3660 3200 400 = true := by decide +kernel
private theorem blk_61 : checkBlk 61 3660 3600 60 = true := by decide +kernel
private theorem blk_62 : checkBlk 67 4422 0 400 = true := by decide +kernel
private theorem blk_63 : checkBlk 67 4422 400 400 = true := by decide +kernel
private theorem blk_64 : checkBlk 67 4422 800 400 = true := by decide +kernel
private theorem blk_65 : checkBlk 67 4422 1200 400 = true := by decide +kernel
private theorem blk_66 : checkBlk 67 4422 1600 400 = true := by decide +kernel
private theorem blk_67 : checkBlk 67 4422 2000 400 = true := by decide +kernel
private theorem blk_68 : checkBlk 67 4422 2400 400 = true := by decide +kernel
private theorem blk_69 : checkBlk 67 4422 2800 400 = true := by decide +kernel
private theorem blk_70 : checkBlk 67 4422 3200 400 = true := by decide +kernel
private theorem blk_71 : checkBlk 67 4422 3600 400 = true := by decide +kernel
private theorem blk_72 : checkBlk 67 4422 4000 400 = true := by decide +kernel
private theorem blk_73 : checkBlk 67 4422 4400 22 = true := by decide +kernel
private theorem blk_74 : checkBlk 71 4970 0 400 = true := by decide +kernel
private theorem blk_75 : checkBlk 71 4970 400 400 = true := by decide +kernel
private theorem blk_76 : checkBlk 71 4970 800 400 = true := by decide +kernel
private theorem blk_77 : checkBlk 71 4970 1200 400 = true := by decide +kernel
private theorem blk_78 : checkBlk 71 4970 1600 400 = true := by decide +kernel
private theorem blk_79 : checkBlk 71 4970 2000 400 = true := by decide +kernel
private theorem blk_80 : checkBlk 71 4970 2400 400 = true := by decide +kernel
private theorem blk_81 : checkBlk 71 4970 2800 400 = true := by decide +kernel
private theorem blk_82 : checkBlk 71 4970 3200 400 = true := by decide +kernel
private theorem blk_83 : checkBlk 71 4970 3600 400 = true := by decide +kernel
private theorem blk_84 : checkBlk 71 4970 4000 400 = true := by decide +kernel
private theorem blk_85 : checkBlk 71 4970 4400 400 = true := by decide +kernel
private theorem blk_86 : checkBlk 71 4970 4800 170 = true := by decide +kernel
private theorem blk_87 : checkBlk 73 5256 0 400 = true := by decide +kernel
private theorem blk_88 : checkBlk 73 5256 400 400 = true := by decide +kernel
private theorem blk_89 : checkBlk 73 5256 800 400 = true := by decide +kernel
private theorem blk_90 : checkBlk 73 5256 1200 400 = true := by decide +kernel
private theorem blk_91 : checkBlk 73 5256 1600 400 = true := by decide +kernel
private theorem blk_92 : checkBlk 73 5256 2000 400 = true := by decide +kernel
private theorem blk_93 : checkBlk 73 5256 2400 400 = true := by decide +kernel
private theorem blk_94 : checkBlk 73 5256 2800 400 = true := by decide +kernel
private theorem blk_95 : checkBlk 73 5256 3200 400 = true := by decide +kernel
private theorem blk_96 : checkBlk 73 5256 3600 400 = true := by decide +kernel
private theorem blk_97 : checkBlk 73 5256 4000 400 = true := by decide +kernel
private theorem blk_98 : checkBlk 73 5256 4400 400 = true := by decide +kernel
private theorem blk_99 : checkBlk 73 5256 4800 400 = true := by decide +kernel
private theorem blk_100 : checkBlk 73 5256 5200 56 = true := by decide +kernel
private theorem blk_101 : checkBlk 83 6806 0 400 = true := by decide +kernel
private theorem blk_102 : checkBlk 83 6806 400 400 = true := by decide +kernel
private theorem blk_103 : checkBlk 83 6806 800 400 = true := by decide +kernel
private theorem blk_104 : checkBlk 83 6806 1200 400 = true := by decide +kernel
private theorem blk_105 : checkBlk 83 6806 1600 400 = true := by decide +kernel
private theorem blk_106 : checkBlk 83 6806 2000 400 = true := by decide +kernel
private theorem blk_107 : checkBlk 83 6806 2400 400 = true := by decide +kernel
private theorem blk_108 : checkBlk 83 6806 2800 400 = true := by decide +kernel
private theorem blk_109 : checkBlk 83 6806 3200 400 = true := by decide +kernel
private theorem blk_110 : checkBlk 83 6806 3600 400 = true := by decide +kernel
private theorem blk_111 : checkBlk 83 6806 4000 400 = true := by decide +kernel
private theorem blk_112 : checkBlk 83 6806 4400 400 = true := by decide +kernel
private theorem blk_113 : checkBlk 83 6806 4800 400 = true := by decide +kernel
private theorem blk_114 : checkBlk 83 6806 5200 400 = true := by decide +kernel
private theorem blk_115 : checkBlk 83 6806 5600 400 = true := by decide +kernel
private theorem blk_116 : checkBlk 83 6806 6000 400 = true := by decide +kernel
private theorem blk_117 : checkBlk 83 6806 6400 400 = true := by decide +kernel
private theorem blk_118 : checkBlk 83 6806 6800 6 = true := by decide +kernel

private theorem prime_2_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((2 * 2 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (2 * (2 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (2 * (2 - 1)) < 2 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 2 (by decide) (by decide) (by decide) 2 0 (by decide) blk_0 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_3_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((3 * 3 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (3 * (3 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (3 * (3 - 1)) < 6 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 3 (by decide) (by decide) (by decide) 6 0 (by decide) blk_1 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_5_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((5 * 5 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (5 * (5 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (5 * (5 - 1)) < 20 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 5 (by decide) (by decide) (by decide) 20 0 (by decide) blk_2 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_7_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((7 * 7 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (7 * (7 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (7 * (7 - 1)) < 42 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 7 (by decide) (by decide) (by decide) 42 0 (by decide) blk_3 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_11_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((11 * 11 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (11 * (11 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (11 * (11 - 1)) < 110 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 11 (by decide) (by decide) (by decide) 110 0 (by decide) blk_4 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_13_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((13 * 13 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (13 * (13 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (13 * (13 - 1)) < 156 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 13 (by decide) (by decide) (by decide) 156 0 (by decide) blk_5 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_17_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((17 * 17 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (17 * (17 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (17 * (17 - 1)) < 272 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 17 (by decide) (by decide) (by decide) 272 0 (by decide) blk_6 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_19_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((19 * 19 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (19 * (19 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (19 * (19 - 1)) < 342 := Nat.mod_lt _ (by decide)
  exact checkBlk_sound 19 (by decide) (by decide) (by decide) 342 0 (by decide) blk_7 n hn2 hn7 hnot (Nat.zero_le _) hlt

private theorem prime_23_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((23 * 23 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (23 * (23 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (23 * (23 - 1)) < 506 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (23 * (23 - 1)) < 400
  · exact checkBlk_sound 23 (by decide) (by decide) (by decide) 400 0 (by decide) blk_8 n hn2 hn7 hnot (by omega) h0
  exact checkBlk_sound 23 (by decide) (by decide) (by decide) 106 400 (by decide) blk_9 n hn2 hn7 hnot (by omega) hlt

private theorem prime_29_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((29 * 29 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (29 * (29 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (29 * (29 - 1)) < 812 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (29 * (29 - 1)) < 400
  · exact checkBlk_sound 29 (by decide) (by decide) (by decide) 400 0 (by decide) blk_10 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (29 * (29 - 1)) < 800
  · exact checkBlk_sound 29 (by decide) (by decide) (by decide) 400 400 (by decide) blk_11 n hn2 hn7 hnot (by omega) h1
  exact checkBlk_sound 29 (by decide) (by decide) (by decide) 12 800 (by decide) blk_12 n hn2 hn7 hnot (by omega) hlt

private theorem prime_31_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((31 * 31 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (31 * (31 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (31 * (31 - 1)) < 930 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (31 * (31 - 1)) < 400
  · exact checkBlk_sound 31 (by decide) (by decide) (by decide) 400 0 (by decide) blk_13 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (31 * (31 - 1)) < 800
  · exact checkBlk_sound 31 (by decide) (by decide) (by decide) 400 400 (by decide) blk_14 n hn2 hn7 hnot (by omega) h1
  exact checkBlk_sound 31 (by decide) (by decide) (by decide) 130 800 (by decide) blk_15 n hn2 hn7 hnot (by omega) hlt

private theorem prime_37_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((37 * 37 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (37 * (37 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (37 * (37 - 1)) < 1332 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (37 * (37 - 1)) < 400
  · exact checkBlk_sound 37 (by decide) (by decide) (by decide) 400 0 (by decide) blk_16 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (37 * (37 - 1)) < 800
  · exact checkBlk_sound 37 (by decide) (by decide) (by decide) 400 400 (by decide) blk_17 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (37 * (37 - 1)) < 1200
  · exact checkBlk_sound 37 (by decide) (by decide) (by decide) 400 800 (by decide) blk_18 n hn2 hn7 hnot (by omega) h2
  exact checkBlk_sound 37 (by decide) (by decide) (by decide) 132 1200 (by decide) blk_19 n hn2 hn7 hnot (by omega) hlt

private theorem prime_41_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((41 * 41 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (41 * (41 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (41 * (41 - 1)) < 1640 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (41 * (41 - 1)) < 400
  · exact checkBlk_sound 41 (by decide) (by decide) (by decide) 400 0 (by decide) blk_20 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (41 * (41 - 1)) < 800
  · exact checkBlk_sound 41 (by decide) (by decide) (by decide) 400 400 (by decide) blk_21 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (41 * (41 - 1)) < 1200
  · exact checkBlk_sound 41 (by decide) (by decide) (by decide) 400 800 (by decide) blk_22 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (41 * (41 - 1)) < 1600
  · exact checkBlk_sound 41 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_23 n hn2 hn7 hnot (by omega) h3
  exact checkBlk_sound 41 (by decide) (by decide) (by decide) 40 1600 (by decide) blk_24 n hn2 hn7 hnot (by omega) hlt

private theorem prime_43_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((43 * 43 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (43 * (43 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (43 * (43 - 1)) < 1806 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (43 * (43 - 1)) < 400
  · exact checkBlk_sound 43 (by decide) (by decide) (by decide) 400 0 (by decide) blk_25 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (43 * (43 - 1)) < 800
  · exact checkBlk_sound 43 (by decide) (by decide) (by decide) 400 400 (by decide) blk_26 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (43 * (43 - 1)) < 1200
  · exact checkBlk_sound 43 (by decide) (by decide) (by decide) 400 800 (by decide) blk_27 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (43 * (43 - 1)) < 1600
  · exact checkBlk_sound 43 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_28 n hn2 hn7 hnot (by omega) h3
  exact checkBlk_sound 43 (by decide) (by decide) (by decide) 206 1600 (by decide) blk_29 n hn2 hn7 hnot (by omega) hlt

private theorem prime_47_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((47 * 47 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (47 * (47 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (47 * (47 - 1)) < 2162 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (47 * (47 - 1)) < 400
  · exact checkBlk_sound 47 (by decide) (by decide) (by decide) 400 0 (by decide) blk_30 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (47 * (47 - 1)) < 800
  · exact checkBlk_sound 47 (by decide) (by decide) (by decide) 400 400 (by decide) blk_31 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (47 * (47 - 1)) < 1200
  · exact checkBlk_sound 47 (by decide) (by decide) (by decide) 400 800 (by decide) blk_32 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (47 * (47 - 1)) < 1600
  · exact checkBlk_sound 47 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_33 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (47 * (47 - 1)) < 2000
  · exact checkBlk_sound 47 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_34 n hn2 hn7 hnot (by omega) h4
  exact checkBlk_sound 47 (by decide) (by decide) (by decide) 162 2000 (by decide) blk_35 n hn2 hn7 hnot (by omega) hlt

private theorem prime_53_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((53 * 53 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (53 * (53 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (53 * (53 - 1)) < 2756 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (53 * (53 - 1)) < 400
  · exact checkBlk_sound 53 (by decide) (by decide) (by decide) 400 0 (by decide) blk_36 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (53 * (53 - 1)) < 800
  · exact checkBlk_sound 53 (by decide) (by decide) (by decide) 400 400 (by decide) blk_37 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (53 * (53 - 1)) < 1200
  · exact checkBlk_sound 53 (by decide) (by decide) (by decide) 400 800 (by decide) blk_38 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (53 * (53 - 1)) < 1600
  · exact checkBlk_sound 53 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_39 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (53 * (53 - 1)) < 2000
  · exact checkBlk_sound 53 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_40 n hn2 hn7 hnot (by omega) h4
  by_cases h5 : (n - 2) % (53 * (53 - 1)) < 2400
  · exact checkBlk_sound 53 (by decide) (by decide) (by decide) 400 2000 (by decide) blk_41 n hn2 hn7 hnot (by omega) h5
  exact checkBlk_sound 53 (by decide) (by decide) (by decide) 356 2400 (by decide) blk_42 n hn2 hn7 hnot (by omega) hlt

private theorem prime_59_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((59 * 59 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (59 * (59 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (59 * (59 - 1)) < 3422 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (59 * (59 - 1)) < 400
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 0 (by decide) blk_43 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (59 * (59 - 1)) < 800
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 400 (by decide) blk_44 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (59 * (59 - 1)) < 1200
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 800 (by decide) blk_45 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (59 * (59 - 1)) < 1600
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_46 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (59 * (59 - 1)) < 2000
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_47 n hn2 hn7 hnot (by omega) h4
  by_cases h5 : (n - 2) % (59 * (59 - 1)) < 2400
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 2000 (by decide) blk_48 n hn2 hn7 hnot (by omega) h5
  by_cases h6 : (n - 2) % (59 * (59 - 1)) < 2800
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 2400 (by decide) blk_49 n hn2 hn7 hnot (by omega) h6
  by_cases h7 : (n - 2) % (59 * (59 - 1)) < 3200
  · exact checkBlk_sound 59 (by decide) (by decide) (by decide) 400 2800 (by decide) blk_50 n hn2 hn7 hnot (by omega) h7
  exact checkBlk_sound 59 (by decide) (by decide) (by decide) 222 3200 (by decide) blk_51 n hn2 hn7 hnot (by omega) hlt

private theorem prime_61_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((61 * 61 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (61 * (61 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (61 * (61 - 1)) < 3660 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (61 * (61 - 1)) < 400
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 0 (by decide) blk_52 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (61 * (61 - 1)) < 800
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 400 (by decide) blk_53 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (61 * (61 - 1)) < 1200
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 800 (by decide) blk_54 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (61 * (61 - 1)) < 1600
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_55 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (61 * (61 - 1)) < 2000
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_56 n hn2 hn7 hnot (by omega) h4
  by_cases h5 : (n - 2) % (61 * (61 - 1)) < 2400
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 2000 (by decide) blk_57 n hn2 hn7 hnot (by omega) h5
  by_cases h6 : (n - 2) % (61 * (61 - 1)) < 2800
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 2400 (by decide) blk_58 n hn2 hn7 hnot (by omega) h6
  by_cases h7 : (n - 2) % (61 * (61 - 1)) < 3200
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 2800 (by decide) blk_59 n hn2 hn7 hnot (by omega) h7
  by_cases h8 : (n - 2) % (61 * (61 - 1)) < 3600
  · exact checkBlk_sound 61 (by decide) (by decide) (by decide) 400 3200 (by decide) blk_60 n hn2 hn7 hnot (by omega) h8
  exact checkBlk_sound 61 (by decide) (by decide) (by decide) 60 3600 (by decide) blk_61 n hn2 hn7 hnot (by omega) hlt

private theorem prime_67_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((67 * 67 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (67 * (67 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (67 * (67 - 1)) < 4422 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (67 * (67 - 1)) < 400
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 0 (by decide) blk_62 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (67 * (67 - 1)) < 800
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 400 (by decide) blk_63 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (67 * (67 - 1)) < 1200
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 800 (by decide) blk_64 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (67 * (67 - 1)) < 1600
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_65 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (67 * (67 - 1)) < 2000
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_66 n hn2 hn7 hnot (by omega) h4
  by_cases h5 : (n - 2) % (67 * (67 - 1)) < 2400
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 2000 (by decide) blk_67 n hn2 hn7 hnot (by omega) h5
  by_cases h6 : (n - 2) % (67 * (67 - 1)) < 2800
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 2400 (by decide) blk_68 n hn2 hn7 hnot (by omega) h6
  by_cases h7 : (n - 2) % (67 * (67 - 1)) < 3200
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 2800 (by decide) blk_69 n hn2 hn7 hnot (by omega) h7
  by_cases h8 : (n - 2) % (67 * (67 - 1)) < 3600
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 3200 (by decide) blk_70 n hn2 hn7 hnot (by omega) h8
  by_cases h9 : (n - 2) % (67 * (67 - 1)) < 4000
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 3600 (by decide) blk_71 n hn2 hn7 hnot (by omega) h9
  by_cases h10 : (n - 2) % (67 * (67 - 1)) < 4400
  · exact checkBlk_sound 67 (by decide) (by decide) (by decide) 400 4000 (by decide) blk_72 n hn2 hn7 hnot (by omega) h10
  exact checkBlk_sound 67 (by decide) (by decide) (by decide) 22 4400 (by decide) blk_73 n hn2 hn7 hnot (by omega) hlt

private theorem prime_71_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((71 * 71 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (71 * (71 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (71 * (71 - 1)) < 4970 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (71 * (71 - 1)) < 400
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 0 (by decide) blk_74 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (71 * (71 - 1)) < 800
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 400 (by decide) blk_75 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (71 * (71 - 1)) < 1200
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 800 (by decide) blk_76 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (71 * (71 - 1)) < 1600
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_77 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (71 * (71 - 1)) < 2000
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_78 n hn2 hn7 hnot (by omega) h4
  by_cases h5 : (n - 2) % (71 * (71 - 1)) < 2400
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 2000 (by decide) blk_79 n hn2 hn7 hnot (by omega) h5
  by_cases h6 : (n - 2) % (71 * (71 - 1)) < 2800
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 2400 (by decide) blk_80 n hn2 hn7 hnot (by omega) h6
  by_cases h7 : (n - 2) % (71 * (71 - 1)) < 3200
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 2800 (by decide) blk_81 n hn2 hn7 hnot (by omega) h7
  by_cases h8 : (n - 2) % (71 * (71 - 1)) < 3600
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 3200 (by decide) blk_82 n hn2 hn7 hnot (by omega) h8
  by_cases h9 : (n - 2) % (71 * (71 - 1)) < 4000
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 3600 (by decide) blk_83 n hn2 hn7 hnot (by omega) h9
  by_cases h10 : (n - 2) % (71 * (71 - 1)) < 4400
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 4000 (by decide) blk_84 n hn2 hn7 hnot (by omega) h10
  by_cases h11 : (n - 2) % (71 * (71 - 1)) < 4800
  · exact checkBlk_sound 71 (by decide) (by decide) (by decide) 400 4400 (by decide) blk_85 n hn2 hn7 hnot (by omega) h11
  exact checkBlk_sound 71 (by decide) (by decide) (by decide) 170 4800 (by decide) blk_86 n hn2 hn7 hnot (by omega) hlt

private theorem prime_73_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((73 * 73 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (73 * (73 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (73 * (73 - 1)) < 5256 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (73 * (73 - 1)) < 400
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 0 (by decide) blk_87 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (73 * (73 - 1)) < 800
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 400 (by decide) blk_88 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (73 * (73 - 1)) < 1200
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 800 (by decide) blk_89 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (73 * (73 - 1)) < 1600
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_90 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (73 * (73 - 1)) < 2000
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_91 n hn2 hn7 hnot (by omega) h4
  by_cases h5 : (n - 2) % (73 * (73 - 1)) < 2400
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 2000 (by decide) blk_92 n hn2 hn7 hnot (by omega) h5
  by_cases h6 : (n - 2) % (73 * (73 - 1)) < 2800
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 2400 (by decide) blk_93 n hn2 hn7 hnot (by omega) h6
  by_cases h7 : (n - 2) % (73 * (73 - 1)) < 3200
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 2800 (by decide) blk_94 n hn2 hn7 hnot (by omega) h7
  by_cases h8 : (n - 2) % (73 * (73 - 1)) < 3600
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 3200 (by decide) blk_95 n hn2 hn7 hnot (by omega) h8
  by_cases h9 : (n - 2) % (73 * (73 - 1)) < 4000
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 3600 (by decide) blk_96 n hn2 hn7 hnot (by omega) h9
  by_cases h10 : (n - 2) % (73 * (73 - 1)) < 4400
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 4000 (by decide) blk_97 n hn2 hn7 hnot (by omega) h10
  by_cases h11 : (n - 2) % (73 * (73 - 1)) < 4800
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 4400 (by decide) blk_98 n hn2 hn7 hnot (by omega) h11
  by_cases h12 : (n - 2) % (73 * (73 - 1)) < 5200
  · exact checkBlk_sound 73 (by decide) (by decide) (by decide) 400 4800 (by decide) blk_99 n hn2 hn7 hnot (by omega) h12
  exact checkBlk_sound 73 (by decide) (by decide) (by decide) 56 5200 (by decide) blk_100 n hn2 hn7 hnot (by omega) hlt

private theorem prime_83_ok : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed →
    ¬ ((83 * 83 : ℕ) : ℤ) ∣ v (2 + (n - 2) % (83 * (83 - 1))) := by
  intro n hn2 hn7 hnot
  have hlt : (n - 2) % (83 * (83 - 1)) < 6806 := Nat.mod_lt _ (by decide)
  by_cases h0 : (n - 2) % (83 * (83 - 1)) < 400
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 0 (by decide) blk_101 n hn2 hn7 hnot (by omega) h0
  by_cases h1 : (n - 2) % (83 * (83 - 1)) < 800
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 400 (by decide) blk_102 n hn2 hn7 hnot (by omega) h1
  by_cases h2 : (n - 2) % (83 * (83 - 1)) < 1200
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 800 (by decide) blk_103 n hn2 hn7 hnot (by omega) h2
  by_cases h3 : (n - 2) % (83 * (83 - 1)) < 1600
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 1200 (by decide) blk_104 n hn2 hn7 hnot (by omega) h3
  by_cases h4 : (n - 2) % (83 * (83 - 1)) < 2000
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 1600 (by decide) blk_105 n hn2 hn7 hnot (by omega) h4
  by_cases h5 : (n - 2) % (83 * (83 - 1)) < 2400
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 2000 (by decide) blk_106 n hn2 hn7 hnot (by omega) h5
  by_cases h6 : (n - 2) % (83 * (83 - 1)) < 2800
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 2400 (by decide) blk_107 n hn2 hn7 hnot (by omega) h6
  by_cases h7 : (n - 2) % (83 * (83 - 1)) < 3200
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 2800 (by decide) blk_108 n hn2 hn7 hnot (by omega) h7
  by_cases h8 : (n - 2) % (83 * (83 - 1)) < 3600
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 3200 (by decide) blk_109 n hn2 hn7 hnot (by omega) h8
  by_cases h9 : (n - 2) % (83 * (83 - 1)) < 4000
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 3600 (by decide) blk_110 n hn2 hn7 hnot (by omega) h9
  by_cases h10 : (n - 2) % (83 * (83 - 1)) < 4400
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 4000 (by decide) blk_111 n hn2 hn7 hnot (by omega) h10
  by_cases h11 : (n - 2) % (83 * (83 - 1)) < 4800
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 4400 (by decide) blk_112 n hn2 hn7 hnot (by omega) h11
  by_cases h12 : (n - 2) % (83 * (83 - 1)) < 5200
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 4800 (by decide) blk_113 n hn2 hn7 hnot (by omega) h12
  by_cases h13 : (n - 2) % (83 * (83 - 1)) < 5600
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 5200 (by decide) blk_114 n hn2 hn7 hnot (by omega) h13
  by_cases h14 : (n - 2) % (83 * (83 - 1)) < 6000
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 5600 (by decide) blk_115 n hn2 hn7 hnot (by omega) h14
  by_cases h15 : (n - 2) % (83 * (83 - 1)) < 6400
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 6000 (by decide) blk_116 n hn2 hn7 hnot (by omega) h15
  by_cases h16 : (n - 2) % (83 * (83 - 1)) < 6800
  · exact checkBlk_sound 83 (by decide) (by decide) (by decide) 400 6400 (by decide) blk_117 n hn2 hn7 hnot (by omega) h16
  exact checkBlk_sound 83 (by decide) (by decide) (by decide) 6 6800 (by decide) blk_118 n hn2 hn7 hnot (by omega) hlt

private def smallPrimesList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 83]
private lemma check_small_primes :
    (List.range 85).all (fun q => !isPrime85 q || q == 79 || decide (7100 < q * (q - 1)) || memList q smallPrimesList) = true := by
  decide +kernel
private theorem small_primes_cases (p : ℕ) (hp : p.Prime) (hne : p ≠ 79) (hle : p * (p - 1) ≤ 7100) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 83 := by
  have hbound : p < 85 := by
    by_contra hge
    have h85 : 85 ≤ p := by omega
    have h84 : 84 ≤ p - 1 := by omega
    have hmul : 85 * 84 ≤ p * (p - 1) := Nat.mul_le_mul h85 h84
    omega
  have hall := List.all_eq_true.mp check_small_primes p (List.mem_range.mpr hbound)
  have hne' : (p == 79) = false := by simp [hne]
  have hle' : decide (7100 < p * (p - 1)) = false := decide_eq_false (by omega)
  have hmem : memList p smallPrimesList = true := by
    simp [isPrime85_of_prime hp, hne', hle'] at hall
    exact hall
  have hmp := (memList_iff p smallPrimesList).mp hmem
  simpa [smallPrimesList] using hmp

theorem main_H1 : H1 := by
  intro n p hn2 hn7 hnot hp hne hle
  have hcases := small_primes_cases p hp hne hle
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2_ok n hn2 hn7 hnot
  · exact prime_3_ok n hn2 hn7 hnot
  · exact prime_5_ok n hn2 hn7 hnot
  · exact prime_7_ok n hn2 hn7 hnot
  · exact prime_11_ok n hn2 hn7 hnot
  · exact prime_13_ok n hn2 hn7 hnot
  · exact prime_17_ok n hn2 hn7 hnot
  · exact prime_19_ok n hn2 hn7 hnot
  · exact prime_23_ok n hn2 hn7 hnot
  · exact prime_29_ok n hn2 hn7 hnot
  · exact prime_31_ok n hn2 hn7 hnot
  · exact prime_37_ok n hn2 hn7 hnot
  · exact prime_41_ok n hn2 hn7 hnot
  · exact prime_43_ok n hn2 hn7 hnot
  · exact prime_47_ok n hn2 hn7 hnot
  · exact prime_53_ok n hn2 hn7 hnot
  · exact prime_59_ok n hn2 hn7 hnot
  · exact prime_61_ok n hn2 hn7 hnot
  · exact prime_67_ok n hn2 hn7 hnot
  · exact prime_71_ok n hn2 hn7 hnot
  · exact prime_73_ok n hn2 hn7 hnot
  · exact prime_83_ok n hn2 hn7 hnot

end OMA.P_oeis_a238194_R1_H1

theorem OMA.solution : OMA.R_oeis_a238194_R1.H1 :=
  OMA.P_oeis_a238194_R1_H1.main_H1

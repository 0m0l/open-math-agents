import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3
/- References:
Left to Solve contributors, Unitary divisor product identity, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean
Left to Solve contributors, Simple components outside the repeated-prime set, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H2.R1.H1.lean
Left to Solve contributors, Divisibility from a simple component, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1.R41.H2.lean
Mathlib contributors, Odd.nat_add_dvd_pow_add_pow and Finset product lemmas, 2026, https://leanprover-community.github.io/mathlib4_docs/
-/
namespace Packet1052

def residue (x m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, d =>
    let y := residue x m k (d/2)
    ((y*y)%m * (x^(d%2)%m))%m

lemma residue_eq (x m k d : ℕ) (hk : d < 2^k) : residue x m k d = x^d%m := by
  induction k generalizing d with
  | zero =>
    have : d = 0 := by simpa using hk
    subst d
    rfl
  | succ k ih =>
    rw [pow_succ] at hk
    change (((residue x m k (d/2) * residue x m k (d/2)) % m) * (x^(d%2)%m))%m = _
    rw [ih (d/2) (by omega), ← Nat.mul_mod (x^(d/2)) (x^(d/2)) m, ← Nat.mul_mod, ← pow_add, ← pow_add]
    congr 2
    omega

lemma cert {x m k d : ℕ} (hk : d < 2^k) (hc : (residue x m k d + 1)%m = 0) :
    m ∣ x^d + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  simpa only [residue_eq x m k d hk, Nat.mod_add_mod] using hc

lemma liftDvd {p x d t : ℕ} (hd : p ∣ x^d+1) (ht : t%(2*d)=d) :
    p ∣ x^t+1 := by
  have he := Nat.mod_add_div t (2*d)
  have eqn : t = d*(2*(t/(2*d))+1) := by rw [ht] at he; nlinarith only [he]
  rw [eqn, pow_mul]
  exact hd.trans (by simpa using (show Odd (2*(t/(2*d))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (x^d) 1)


abbrev Allowed : Finset ℕ := {2,3,5,7,19,31,223,607,3967}
abbrev Anchors : Finset ℕ := {65537,414721,44479210368001}
abbrev weight (p : ℕ) : ℚ := 1 + 5/(p:ℚ)

structure Data (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  mem : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n
  inc : Anchors ⊆ S
  cap : (∏ p ∈ S, weight p) ≤ 5001/5000
  low : ∀ p : ℕ, p.Prime → p ∣ n → p < 5057 → p ∈ Allowed
  five : 5 ∣ n
  floor : ∀ p ∈ S, 25000 ≤ p

variable {n : ℕ} {S : Finset ℕ}

lemma simple (C : Data n S) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h : p ∣ n) (absent : p ∉ S) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd C.perfect.2.ne' h
  have small : ¬ 2 ≤ n.factorization p := fun he =>
    absent ((C.mem p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization C.perfect.2.ne').mpr he⟩)
  omega

lemma component (C : Data n S) {p : ℕ} (hp : p ∈ n.primeFactors) :
    1 + p^n.factorization p ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul C.perfect]
  exact Finset.dvd_prod_of_mem _ hp

lemma oddCancel {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr h2).dvd_of_dvd_mul_left h

lemma successor (C : Data n S) {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ∣ p+1)
    (h : p ∣ n) (absent : p ∉ S) : r ∣ n := by
  have g := component C (Nat.mem_primeFactors.mpr ⟨hp,h,C.perfect.2.ne'⟩)
  rw [simple C hp hp2 h absent, pow_one, add_comm] at g
  exact oddCancel hr hr2 (hrp.trans g)

lemma repeatLow (C : Data n S) {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ∣ p+1) (hl : r < 5057)
    (bad : r ∉ Allowed) (h : p ∣ n) : p ∈ S := by
  by_contra absent
  exact bad (C.low _ hr (successor C hp hp2 hr hr2 hrp h absent) hl)

lemma repeatThree (C : Data n S) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) (h3 : 3 ∣ 1+p) (h : p ∣ n) : p ∈ S := by
  by_contra absent
  have e5 := simple C (p:=5) (by decide) (by decide) C.five (fun h => by have := C.floor 5 h; omega)
  have sub : ({p,5} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,h,C.perfect.2.ne'⟩,
      Nat.mem_primeFactors.mpr ⟨by decide,C.five,C.perfect.2.ne'⟩⟩
  have g := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul C.perfect] at g
  simp only [Finset.prod_insert (Finset.notMem_singleton.mpr hp5), Finset.prod_singleton,
    simple C hp hp2 h absent, e5, pow_one] at g
  have nine : 3^2 ∣ 2*n := (Nat.mul_dvd_mul h3 (by decide : 3 ∣ 1+5)).trans g
  have hnine : 3^2 ∣ n := (by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left nine
  have := C.floor 3 ((C.mem 3).mpr ⟨by decide,by decide,hnine⟩)
  omega

lemma phase (C : Data n S) {p x d : ℕ} (hx : x ∈ n.primeFactors)
    (hp : p.Prime) (hne : p ≠ 2) (hc : p ∣ x^d+1)
    (ht : n.factorization x % (2*d) = d) : p ∣ n := by
  exact oddCancel hp hne ((liftDvd hc ht).trans (by simpa [add_comm] using component C hx))

lemma anchorMem (C : Data n S) {x : ℕ} (hx : x ∈ Anchors) : x ∈ n.primeFactors := by
  obtain ⟨hp,_,hd⟩ := (C.mem _).mp (C.inc hx)
  exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self x (by decide : 2 ≠ 0)).trans hd,C.perfect.2.ne'⟩

lemma cut (C : Data n S) {T : Finset ℕ} {b q : ℕ}
    (sub : T ⊆ S) (hq : q ∈ S) (fresh : q ∉ T)
    (excess : 5001/5000 < weight b * ∏ p ∈ T, weight p) : b < q := by
  by_contra! h
  have pos : (0:ℚ) < q := by exact_mod_cast ((C.mem q).mp hq).1.pos
  have mono : weight b ≤ weight q := by
    unfold weight
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) pos (show (q:ℚ) ≤ b by exact_mod_cast h)]
  have bd := Finset.prod_le_prod_of_subset_of_one_le (f:=weight) (Finset.insert_subset_iff.mpr ⟨hq,sub⟩)
    (fun p _ => by unfold weight; positivity) (fun p _ _ => by unfold weight; simp; positivity)
  rw [Finset.prod_insert fresh] at bd
  exact (not_lt_of_ge C.cap) (excess.trans_le ((mul_le_mul_of_nonneg_right mono (Finset.prod_nonneg (fun _ _ => by unfold weight; positivity))).trans bd))


lemma binary {n : ℕ} {d : ℕ} (hmod : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hc : Nat.Coprime 80 d)
    (hd : d ∣ padicValNat 2 n) :
    n.factorization 2 % (2*(80*d)) = 80*d := by
  rw [Nat.factorization_def n Nat.prime_two]
  generalize padicValNat 2 n = a at *
  have h80 : 80 ∣ a := (by decide : Nat.Coprime 16 5).mul_dvd_of_dvd_of_dvd (by omega) h5
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd h80 hd
  have oddk : k%2=1 := by
    by_contra bad
    have evenk : k = 2*(k/2) := by omega
    have ha : a = 32*(5*d*(k/2)) := by
      calc
        a = (80*d)*(2*(k/2)) := congrArg ((80*d)*·) evenk |> hk.trans
        _ = _ := by ring
    omega
  have he : a = (2*(80*d))*(k/2) + 80*d := by
    calc
      a = (80*d)*(2*(k/2)+1) := by rw [hk]; congr 1; omega
      _ = _ := by ring
  have hpos : 0 < 80*d := by
    by_contra! hz
    have : a=0 := by rw [hk]; simp [Nat.eq_zero_of_le_zero hz]
    omega
  rw [he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma baseFloor (C : Data n S) {q : ℕ} (hq : q ∈ S) : 44787 ≤ q := by
  by_contra! h
  have fresh : q ∉ Anchors := by simp only [Anchors,Finset.mem_insert,Finset.mem_singleton]; omega
  have := cut (b:=44786) C C.inc hq fresh (by norm_num [weight,Anchors,Finset.prod_insert])
  omega

abbrev Extended : Finset ℕ := insert 47681 Anchors

lemma extraFloor (C : Data n S) (extra : 47681 ∈ S) {q : ℕ}
    (hq : q ∈ S) (fresh : q ∉ Extended) : 737915 ≤ q :=
  cut (b:=737914) C (Finset.insert_subset_iff.mpr ⟨extra,C.inc⟩) hq fresh
    (by norm_num [weight,Anchors,Finset.prod_insert])

lemma twoMem (C : Data n S) (hm : padicValNat 2 n % 32 = 16) : 2 ∈ n.primeFactors := by
  have hd : 0 < n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos hd.ne',C.perfect.2.ne'⟩

lemma force5441 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 17 ∣ padicValNat 2 n) : 5441 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=5441) (d:=1360) (k:=11) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force12161 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 19 ∣ padicValNat 2 n) : 12161 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=12161) (d:=1520) (k:=11) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force5953 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 31 ∣ padicValNat 2 n) : 5953 ∈ S := by
  apply repeatLow C (r:=13) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=5953) (d:=2480) (k:=12) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force7873 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 41 ∣ padicValNat 2 n) : 7873 ∈ S := by
  apply repeatLow C (r:=127) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=7873) (d:=3280) (k:=12) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force15937 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 83 ∣ padicValNat 2 n) : 15937 ∈ S := by
  apply repeatLow C (r:=13) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=15937) (d:=6640) (k:=13) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force6977 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 109 ∣ padicValNat 2 n) : 6977 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=6977) (d:=8720) (k:=14) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force36161 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 113 ∣ padicValNat 2 n) : 36161 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=36161) (d:=9040) (k:=14) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force14657 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 229 ∣ padicValNat 2 n) : 14657 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=14657) (d:=18320) (k:=15) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force44417 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 347 ∣ padicValNat 2 n) : 44417 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=44417) (d:=27760) (k:=15) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force28097 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 439 ∣ padicValNat 2 n) : 28097 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=28097) (d:=35120) (k:=16) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force29633 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 463 ∣ padicValNat 2 n) : 29633 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=29633) (d:=37040) (k:=16) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force36929 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 577 ∣ padicValNat 2 n) : 36929 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=36929) (d:=46160) (k:=16) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force42689 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 667 ∣ padicValNat 2 n) : 42689 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=42689) (d:=53360) (k:=16) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force48449 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 757 ∣ padicValNat 2 n) : 48449 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=48449) (d:=60560) (k:=16) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force581377 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 757 ∣ padicValNat 2 n) : 581377 ∈ S := by
  apply repeatLow C (r:=131) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=581377) (d:=60560) (k:=16) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force47681 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 149 ∣ padicValNat 2 n) : 47681 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=47681) (d:=11920) (k:=14) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force619841 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 1937 ∣ padicValNat 2 n) : 619841 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=619841) (d:=154960) (k:=18) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force448193 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 7003 ∣ padicValNat 2 n) : 448193 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=448193) (d:=560240) (k:=20) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force505409 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 7897 ∣ padicValNat 2 n) : 505409 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=505409) (d:=631760) (k:=20) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force677057 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 10579 ∣ padicValNat 2 n) : 677057 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (twoMem C hm) (by norm_num) (by decide)
    (cert (x:=2) (m:=677057) (d:=846320) (k:=20) (by decide) (by decide))
    (binary hm h5 (by decide) hd)

lemma force17921 (C : Data n S) (ht : n.factorization 414721 % 2560 = 1280) : 17921 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=17921) (d:=1280) (k:=11) (by decide) (by decide))
    ht

lemma force40961 (C : Data n S) (ht : n.factorization 414721 % 4096 = 2048) : 40961 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=40961) (d:=2048) (k:=12) (by decide) (by decide))
    ht

lemma force18433 (C : Data n S) (ht : n.factorization 414721 % 6144 = 3072) : 18433 ∈ S := by
  apply repeatLow C (r:=13) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=18433) (d:=3072) (k:=12) (by decide) (by decide))
    ht

lemma force26113 (C : Data n S) (ht : n.factorization 414721 % 8704 = 4352) : 26113 ∈ S := by
  apply repeatLow C (r:=11) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=26113) (d:=4352) (k:=13) (by decide) (by decide))
    ht

lemma force32257 (C : Data n S) (ht : n.factorization 414721 % 10752 = 5376) : 32257 ∈ S := by
  apply repeatLow C (r:=127) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=32257) (d:=5376) (k:=13) (by decide) (by decide))
    ht

lemma force11777 (C : Data n S) (ht : n.factorization 414721 % 11776 = 5888) : 11777 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=11777) (d:=5888) (k:=13) (by decide) (by decide))
    ht

lemma force37889 (C : Data n S) (ht : n.factorization 414721 % 18944 = 9472) : 37889 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=37889) (d:=9472) (k:=14) (by decide) (by decide))
    ht

lemma force25601 (C : Data n S) (ht : n.factorization 414721 % 25600 = 12800) : 25601 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=25601) (d:=12800) (k:=14) (by decide) (by decide))
    ht

lemma force39937 (C : Data n S) (ht : n.factorization 414721 % 39936 = 19968) : 39937 ∈ S := by
  apply repeatLow C (r:=1051) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=39937) (d:=19968) (k:=15) (by decide) (by decide))
    ht

lemma force13537 (C : Data n S) (ht : n.factorization 44479210368001 % 4 = 2) : 13537 ∈ S := by
  apply repeatLow C (r:=967) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=44479210368001) (by decide)) (by norm_num) (by decide)
    (cert (x:=44479210368001) (m:=13537) (d:=2) (k:=2) (by decide) (by decide))
    ht

lemma force6529 (C : Data n S) (ht : n.factorization 44479210368001 % 128 = 64) : 6529 ∈ S := by
  apply repeatLow C (r:=653) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=44479210368001) (by decide)) (by norm_num) (by decide)
    (cert (x:=44479210368001) (m:=6529) (d:=64) (k:=7) (by decide) (by decide))
    ht

lemma force619009 (C : Data n S) (ht : n.factorization 44479210368001 % 64 = 32) : 619009 ∈ S := by
  apply repeatLow C (r:=37) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=44479210368001) (by decide)) (by norm_num) (by decide)
    (cert (x:=44479210368001) (m:=619009) (d:=32) (k:=6) (by decide) (by decide))
    ht

lemma force163841 (C : Data n S) (ht : n.factorization 414721 % 8192 = 4096) : 163841 ∈ S := by
  apply repeatThree C (by norm_num) (by decide) (by decide) (by decide)
  exact phase C (anchorMem C (x:=414721) (by decide)) (by norm_num) (by decide)
    (cert (x:=414721) (m:=163841) (d:=4096) (k:=13) (by decide) (by decide))
    ht

lemma forbidFour (C : Data n S) (extra : 47681 ∈ S)
    (ht : n.factorization 44479210368001 % 8 = 4) : False := by
  have absent (p : ℕ) (lt : p < 737915) (fresh : p ∉ Extended) : p ∉ S :=
    fun h => (Nat.not_le_of_lt lt) (extraFloor C extra h fresh)
  have hd : 584281 ∣ n := phase C (anchorMem C (x:=44479210368001) (by decide))
    (by norm_num) (by decide) (cert (k:=3) (d:=4) (by decide) (by decide)) ht
  have hs := successor C (p:=584281) (r:=292141) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) hd (absent _ (by decide) (by decide))
  exact absent _ (by decide) (by decide) (repeatLow C (p:=292141) (r:=43) (by norm_num)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) hs)

lemma doubleDvd {d t : ℕ} (hd : d ∣ t) (hne : t % (2*d) ≠ d) : (2*d) ∣ t := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k % 2 ≠ 1 := by
    intro h
    apply hne
    rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, h, Nat.mul_one]
  exact ⟨k/2, by calc
    d*k = d*(2*(k/2)) := congrArg (d*·) (by omega)
    _ = _ := by ring⟩

end Packet1052

open Packet1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3.H1 := by
  intro n S
  dsimp only
  intro hn hS inc cap low fixed _ hm h5 hf8 hf16 hf128 floor evenF
  have C : Data n S := ⟨hn,hS,inc,cap,low,fixed 5 (by decide),floor⟩
  have small {q : ℕ} (lt : q < 44787) (h : q ∈ S) : False :=
    Nat.not_le_of_lt lt (baseFloor C h)
  have extra := force47681 C hm h5
  have large {q : ℕ} (lt : q < 737915) (fresh : q ∉ Extended)
      (h149 : 149 ∣ padicValNat 2 n) (h : q ∈ S) : False :=
    Nat.not_le_of_lt lt (extraFloor C (extra h149) h fresh)
  refine ⟨fun _ => baseFloor C, ?_, ?_, ?_, ?_, ?_⟩
  · intro d member hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small (by decide) (force5441 C hm h5 hd)
    · exact small (by decide) (force12161 C hm h5 hd)
    · exact small (by decide) (force5953 C hm h5 hd)
    · exact small (by decide) (force7873 C hm h5 hd)
    · exact small (by decide) (force15937 C hm h5 hd)
    · exact small (by decide) (force6977 C hm h5 hd)
    · exact small (by decide) (force36161 C hm h5 hd)
    · exact small (by decide) (force14657 C hm h5 hd)
    · exact small (by decide) (force44417 C hm h5 hd)
    · exact small (by decide) (force28097 C hm h5 hd)
    · exact small (by decide) (force29633 C hm h5 hd)
    · exact small (by decide) (force36929 C hm h5 hd)
    · exact small (by decide) (force42689 C hm h5 hd)
    · have first := force48449 C hm h5 hd
      have second := force581377 C hm h5 hd
      have sub : insert 48449 Anchors ⊆ S := Finset.insert_subset_iff.mpr ⟨first,inc⟩
      have impossible := cut (b:=581377) C sub second (by decide)
        (by norm_num [weight,Anchors,Finset.prod_insert])
      exact (Nat.lt_irrefl _) impossible
    · exact large (q:=619841) (by decide) (by decide) ((by decide : 149 ∣ 1937).trans hd) (force619841 C hm h5 hd)
    · exact large (q:=448193) (by decide) (by decide) ((by decide : 149 ∣ 7003).trans hd) (force448193 C hm h5 hd)
    · exact large (q:=505409) (by decide) (by decide) ((by decide : 149 ∣ 7897).trans hd) (force505409 C hm h5 hd)
    · exact large (q:=677057) (by decide) (by decide) ((by decide : 149 ∣ 10579).trans hd) (force677057 C hm h5 hd)
  · intro d member ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small (by decide) (force17921 C ht)
    · exact small (by decide) (force40961 C ht)
    · exact small (by decide) (force18433 C ht)
    · exact small (by decide) (force26113 C ht)
    · exact small (by decide) (force32257 C ht)
    · exact small (by decide) (force11777 C ht)
    · exact small (by decide) (force37889 C ht)
    · exact small (by decide) (force25601 C ht)
    · exact small (by decide) (force39937 C ht)
  · have h2 : n.factorization 44479210368001 % 4 ≠ 2 := fun ht =>
      small (by decide) (force13537 C ht)
    obtain ⟨k,hk⟩ := evenF
    omega
  · exact fun ht => small (by decide) (force6529 C ht)
  · intro hd
    have hX := extra hd
    refine ⟨hX, fun _ h fresh => extraFloor C hX h fresh, ?_, ?_⟩
    · have h2 : n.factorization 44479210368001 % 4 ≠ 2 := fun ht =>
        small (by decide) (force13537 C ht)
      have h4 := forbidFour C hX
      have h32 : n.factorization 44479210368001 % 64 ≠ 32 := fun ht =>
        large (q:=619009) (by decide) (by decide) hd (force619009 C ht)
      have h64 : n.factorization 44479210368001 % 128 ≠ 64 := fun ht =>
        small (by decide) (force6529 C ht)
      have two : 2 ∣ n.factorization 44479210368001 := even_iff_two_dvd.mp evenF
      exact doubleDvd (doubleDvd (doubleDvd (doubleDvd (doubleDvd
        (doubleDvd (doubleDvd two h2) h4) hf8) hf16) h32) h64) hf128
    · exact fun ht => large (q:=163841) (by decide) (by decide) hd (force163841 C ht)

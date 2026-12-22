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

lemma repeatLow (C : Data n S) {p r : ℕ} (h : p ∣ n) (hp : p.Prime := by norm_num) (hp2 : p ≠ 2 := by decide)
    (hr : r.Prime := by norm_num) (hr2 : r ≠ 2 := by decide) (hrp : r ∣ p+1 := by decide) (hl : r < 5057 := by decide)
    (bad : r ∉ Allowed := by decide) : p ∈ S := by
  by_contra absent
  exact bad (C.low _ hr (successor C hp hp2 hr hr2 hrp h absent) hl)

lemma repeatThree (C : Data n S) {p : ℕ} (h : p ∣ n) (hp : p.Prime := by norm_num) (hp2 : p ≠ 2 := by decide)
    (hp5 : p ≠ 5 := by decide) (h3 : 3 ∣ 1+p := by decide) : p ∈ S := by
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

lemma phase (C : Data n S) {p x d k : ℕ} (hx : x ∈ n.primeFactors)
    (ht : n.factorization x % (2*d) = d) (hp : p.Prime := by norm_num) (hne : p ≠ 2 := by decide)
    (hk : d < 2^k := by decide) (hc : (residue x p k d + 1)%p = 0 := by decide) : p ∣ n := by
  exact oddCancel hp hne ((liftDvd (cert hk hc) ht).trans (by simpa [add_comm] using component C hx))

lemma anchorMem (C : Data n S) {x : ℕ} (hx : x ∈ Anchors := by decide) : x ∈ n.primeFactors := by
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
    (h5 : 5 ∣ padicValNat 2 n) (hd : d ∣ padicValNat 2 n) (hc : Nat.Coprime 80 d := by decide) :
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

lemma force47681 (C : Data n S) (hm : padicValNat 2 n % 32 = 16)
    (h5 : 5 ∣ padicValNat 2 n) (hd : 149 ∣ padicValNat 2 n) : 47681 ∈ S :=
  repeatThree C (p:=47681) (phase C (twoMem C hm) (binary hm h5 hd) (k:=14))

lemma sm (C : Data n S) {q : ℕ} (h : q ∈ S) (lt : q < 44787 := by decide) : False :=
  Nat.not_le_of_lt lt (baseFloor C h)

lemma lg (C : Data n S) (extra : 47681 ∈ S) {q : ℕ} (h : q ∈ S) (lt : q < 737915 := by decide)
    (fresh : q ∉ Extended := by decide) : False :=
  Nat.not_le_of_lt lt (extraFloor C extra h fresh)

lemma forbidFour (C : Data n S) (extra : 47681 ∈ S)
    (ht : n.factorization 44479210368001 % 8 = 4) : False := by
  have absent (p : ℕ) (lt : p < 737915) (fresh : p ∉ Extended) : p ∉ S :=
    fun h => (Nat.not_le_of_lt lt) (extraFloor C extra h fresh)
  have hd : 584281 ∣ n := phase C (anchorMem C) (d:=4) ht (k:=3)
  have hs := successor C (p:=584281) (r:=292141) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) hd (absent _ (by decide) (by decide))
  exact absent _ (by decide) (by decide) (repeatLow C (r:=43) hs)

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
  have extra := force47681 C hm h5
  refine ⟨fun _ => baseFloor C, ?_, ?_, ?_, ?_, ?_⟩
  · intro d member hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sm C (repeatThree C (p:=5441) (phase C (twoMem C hm) (binary hm h5 hd) (k:=11)))
    · exact sm C (repeatThree C (p:=12161) (phase C (twoMem C hm) (binary hm h5 hd) (k:=11)))
    · exact sm C (repeatLow C (r:=13) (p:=5953) (phase C (twoMem C hm) (binary hm h5 hd) (k:=12)))
    · exact sm C (repeatLow C (r:=127) (p:=7873) (phase C (twoMem C hm) (binary hm h5 hd) (k:=12)))
    · exact sm C (repeatLow C (r:=13) (p:=15937) (phase C (twoMem C hm) (binary hm h5 hd) (k:=13)))
    · exact sm C (repeatThree C (p:=6977) (phase C (twoMem C hm) (binary hm h5 hd) (k:=14)))
    · exact sm C (repeatThree C (p:=36161) (phase C (twoMem C hm) (binary hm h5 hd) (k:=14)))
    · exact sm C (repeatThree C (p:=14657) (phase C (twoMem C hm) (binary hm h5 hd) (k:=15)))
    · exact sm C (repeatThree C (p:=44417) (phase C (twoMem C hm) (binary hm h5 hd) (k:=15)))
    · exact sm C (repeatThree C (p:=28097) (phase C (twoMem C hm) (binary hm h5 hd) (k:=16)))
    · exact sm C (repeatThree C (p:=29633) (phase C (twoMem C hm) (binary hm h5 hd) (k:=16)))
    · exact sm C (repeatThree C (p:=36929) (phase C (twoMem C hm) (binary hm h5 hd) (k:=16)))
    · exact sm C (repeatThree C (p:=42689) (phase C (twoMem C hm) (binary hm h5 hd) (k:=16)))
    · have first := repeatThree C (p:=48449) (phase C (twoMem C hm) (binary hm h5 hd) (k:=16))
      have second := repeatLow C (r:=131) (p:=581377) (phase C (twoMem C hm) (binary hm h5 hd) (k:=16))
      have sub : insert 48449 Anchors ⊆ S := Finset.insert_subset_iff.mpr ⟨first,inc⟩
      have impossible := cut (b:=581377) C sub second (by decide)
        (by norm_num [weight,Anchors,Finset.prod_insert])
      exact (Nat.lt_irrefl _) impossible
    · exact lg C (extra ((by decide : 149 ∣ 1937).trans hd)) (repeatThree C (p:=619841) (phase C (twoMem C hm) (binary hm h5 hd) (k:=18)))
    · exact lg C (extra ((by decide : 149 ∣ 7003).trans hd)) (repeatThree C (p:=448193) (phase C (twoMem C hm) (binary hm h5 hd) (k:=20)))
    · exact lg C (extra ((by decide : 149 ∣ 7897).trans hd)) (repeatThree C (p:=505409) (phase C (twoMem C hm) (binary hm h5 hd) (k:=20)))
    · exact lg C (extra ((by decide : 149 ∣ 10579).trans hd)) (repeatThree C (p:=677057) (phase C (twoMem C hm) (binary hm h5 hd) (k:=20)))
  · intro d member ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sm C (repeatThree C (p:=17921) (phase C (anchorMem C) (d:=1280) ht (k:=11)))
    · exact sm C (repeatThree C (p:=40961) (phase C (anchorMem C) (d:=2048) ht (k:=12)))
    · exact sm C (repeatLow C (r:=13) (p:=18433) (phase C (anchorMem C) (d:=3072) ht (k:=12)))
    · exact sm C (repeatLow C (r:=11) (p:=26113) (phase C (anchorMem C) (d:=4352) ht (k:=13)))
    · exact sm C (repeatLow C (r:=127) (p:=32257) (phase C (anchorMem C) (d:=5376) ht (k:=13)))
    · exact sm C (repeatThree C (p:=11777) (phase C (anchorMem C) (d:=5888) ht (k:=13)))
    · exact sm C (repeatThree C (p:=37889) (phase C (anchorMem C) (d:=9472) ht (k:=14)))
    · exact sm C (repeatThree C (p:=25601) (phase C (anchorMem C) (d:=12800) ht (k:=14)))
    · exact sm C (repeatLow C (r:=1051) (p:=39937) (phase C (anchorMem C) (d:=19968) ht (k:=15)))
  · have h2 : n.factorization 44479210368001 % 4 ≠ 2 := fun ht =>
      sm C (repeatLow C (r:=967) (p:=13537) (phase C (anchorMem C) (d:=2) ht (k:=2)))
    obtain ⟨k,hk⟩ := evenF
    omega
  · exact fun ht => sm C (repeatLow C (r:=653) (p:=6529) (phase C (anchorMem C) (d:=64) ht (k:=7)))
  · intro hd
    have hX := extra hd
    refine ⟨hX, fun _ h fresh => extraFloor C hX h fresh, ?_, ?_⟩
    · have h2 : n.factorization 44479210368001 % 4 ≠ 2 := fun ht =>
        sm C (repeatLow C (r:=967) (p:=13537) (phase C (anchorMem C) (d:=2) ht (k:=2)))
      have h4 := forbidFour C hX
      have h32 : n.factorization 44479210368001 % 64 ≠ 32 := fun ht =>
        lg C (extra hd) (repeatLow C (r:=37) (p:=619009) (phase C (anchorMem C) (d:=32) ht (k:=6)))
      have h64 : n.factorization 44479210368001 % 128 ≠ 64 := fun ht =>
        sm C (repeatLow C (r:=653) (p:=6529) (phase C (anchorMem C) (d:=64) ht (k:=7)))
      have two : 2 ∣ n.factorization 44479210368001 := even_iff_two_dvd.mp evenF
      exact doubleDvd (doubleDvd (doubleDvd (doubleDvd (doubleDvd
        (doubleDvd (doubleDvd two h2) h4) hf8) hf16) h32) h64) hf128
    · exact fun ht => lg C (extra hd) (repeatThree C (p:=163841) (phase C (anchorMem C) (d:=4096) ht (k:=13)))

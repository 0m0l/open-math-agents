import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1

namespace S067

open Finset






def R (N y : ℕ) : Prop := ∃ s ⊆ N.divisors, ∑ i ∈ s, i = y
def X : List ℕ := [2,7,11,22,26,34,38,67,71,79,83]
def Good (N T : ℕ) : Prop := ∀ y ≤ T, y ∉ X → R N y
def Cov (A p W : ℕ) : Prop := ∀ r < p, ∃ a, a + p ≤ W ∧ a % p = r ∧ R A a ∧ R A (a + p)
def build : List ℕ → ℕ
  | [] => 1
  | d :: L => build L ||| (build L <<< d)

theorem build_sound : ∀ L : List ℕ, L.Nodup → ∀ y, (build L).testBit y = true →
    ∃ s ⊆ L.toFinset, ∑ i ∈ s, i = y := by
  intro L
  induction L with
  | nil =>
    intro _ y hy
    have hy0 : y = 0 := by
      simp only [build] at hy
      by_contra h
      have hlt : 1 < 2 ^ y := Nat.one_lt_two_pow h
      rw [Nat.testBit_eq_false_of_lt hlt] at hy
      exact Bool.false_ne_true hy
    exact ⟨∅, by simp, by simp [hy0]⟩
  | cons d L ih =>
    intro hnd y hy
    rw [List.nodup_cons] at hnd
    simp only [build, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hy
    rcases hy with h | ⟨hle, h⟩
    · obtain ⟨s, hs, hsum⟩ := ih hnd.2 y h
      refine ⟨s, hs.trans ?_, hsum⟩
      rw [List.toFinset_cons]
      exact Finset.subset_insert _ _
    · obtain ⟨s, hs, hsum⟩ := ih hnd.2 (y - d) h
      have hd : d ∉ s := fun h => hnd.1 (List.mem_toFinset.1 (hs h))
      refine ⟨insert d s, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert _ hs
      · rw [Finset.sum_insert hd, hsum]
        omega

theorem R_of_build (N : ℕ) (L : List ℕ) (hN : N ≠ 0) (hnd : L.Nodup)
    (hdiv : ∀ d ∈ L, d ∣ N) (y : ℕ) (hy : (build L).testBit y = true) : R N y := by
  obtain ⟨s, hs, hsum⟩ := build_sound L hnd y hy
  refine ⟨s, fun x hx => ?_, hsum⟩
  have := List.mem_toFinset.1 (hs hx)
  exact Nat.mem_divisors.2 ⟨hdiv x this, hN⟩

def upto (B : ℕ) : ℕ → Bool
  | 0 => B.testBit 0 || decide (0 ∈ X)
  | n + 1 => (B.testBit (n + 1) || decide (n + 1 ∈ X)) && upto B n

theorem upto_sound (B : ℕ) : ∀ n, upto B n = true → ∀ y ≤ n, y ∉ X → B.testBit y = true := by
  intro n
  induction n with
  | zero =>
    intro h y hy hX
    have : y = 0 := by omega
    subst this
    simp only [upto, Bool.or_eq_true, decide_eq_true_eq] at h
    tauto
  | succ n ih =>
    intro h y hy hX
    simp only [upto, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge y (n + 1) with hlt | hge
    · exact ih h.2 y (by omega) hX
    · have : y = n + 1 := by omega
      subst this
      tauto

def D : List ℕ := [1,3,5,9,15,27,45,81,135,405]

def LL (p : ℕ) : List ℕ := D ++ D.map (fun d => p * d)

theorem good_of (N T : ℕ) (L : List ℕ) (hN : N ≠ 0) (hnd : L.Nodup) (hdiv : ∀ d ∈ L, d ∣ N)
    (hc : upto (build L) T = true) : Good N T := by
  intro y hy hX
  exact R_of_build N L hN hnd hdiv y (upto_sound _ T hc y hy hX)

def chk (p : ℕ) : Bool :=
  decide (LL p).Nodup && decide (∀ d ∈ LL p, d ∣ 405 * p) && upto (build (LL p)) (100 * p)

theorem chk_all : ∀ p ∈ [29,31,37,41,43,47,53,59,61], chk p = true := by
  decide +kernel

theorem base_good (p : ℕ) (hp : p ∈ [29,31,37,41,43,47,53,59,61]) : Good (405 * p) (100 * p) := by
  have h := chk_all p hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact good_of _ _ (LL p) (by positivity) h.1.1 h.1.2 h.2

def findA (B p W r : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (decide (r + k * p + p ≤ W) && B.testBit (r + k * p) && B.testBit (r + k * p + p))
      || findA B p W r k

theorem findA_sound (B p W r : ℕ) (hr : r < p) : ∀ k, findA B p W r k = true →
    ∃ a, a + p ≤ W ∧ a % p = r ∧ B.testBit a = true ∧ B.testBit (a + p) = true := by
  intro k
  induction k with
  | zero => intro h; simp [findA] at h
  | succ k ih =>
    intro h
    simp only [findA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · refine ⟨r + k * p, h1, ?_, h2, h3⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · exact ih h

def covAll (B p W : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => findA B p W n (W / p + 1) && covAll B p W n

theorem covAll_sound (B p W : ℕ) : ∀ n, n ≤ p → covAll B p W n = true → ∀ r < n,
    ∃ a, a + p ≤ W ∧ a % p = r ∧ B.testBit a = true ∧ B.testBit (a + p) = true := by
  intro n
  induction n with
  | zero => intro _ _ r hr; omega
  | succ n ih =>
    intro hn h r hr
    simp only [covAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge r n with hlt | hge
    · exact ih (by omega) h.2 r hlt
    · have : r = n := by omega
      subst this
      exact findA_sound B p W r (by omega) _ h.1

theorem cov_all : ∀ p ∈ [29,31,37,41,43,47,53,59,61], covAll (build D) p 726 p = true := by
  decide +kernel

theorem base_cov (p : ℕ) (hp : p ∈ [29,31,37,41,43,47,53,59,61]) : Cov 405 p 726 := by
  intro r hr
  obtain ⟨a, h1, h2, h3, h4⟩ := covAll_sound _ p 726 p le_rfl (cov_all p hp) r hr
  have hnd : D.Nodup := by decide
  have hdiv : ∀ d ∈ D, d ∣ 405 := by decide
  exact ⟨a, h1, h2, R_of_build 405 D (by norm_num) hnd hdiv a h3,
    R_of_build 405 D (by norm_num) hnd hdiv _ h4⟩









theorem R_mono {B N y : ℕ} (hN : N ≠ 0) (h : B ∣ N) (hy : R B y) : R N y := by
  obtain ⟨s, hs, rfl⟩ := hy
  exact ⟨s, hs.trans (Nat.divisors_subset_of_dvd hN h), rfl⟩

theorem R_comb {A p k a b : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A) (hA : A ≠ 0)
    (ha : R A a) (hb : R (A * p ^ k) b) : R (A * p ^ (k + 1)) (a + p * b) := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have hp0 : p ≠ 0 := hp.ne_zero
  have hN : A * p ^ (k + 1) ≠ 0 := by positivity
  let f : ℕ ↪ ℕ := ⟨fun x => p * x, fun x y h => Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  have hdisj : Disjoint s (t.map f) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hd'
    have h1 := (Nat.mem_divisors.mp (hs hd)).1
    exact hpA ((Dvd.intro e rfl).trans h1)
  refine ⟨s ∪ t.map f, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · have := Nat.mem_divisors.mp (hs h)
      exact Nat.mem_divisors.mpr ⟨this.1.trans (dvd_mul_right _ _), hN⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp h
      have := Nat.mem_divisors.mp (ht he)
      refine Nat.mem_divisors.mpr ⟨?_, hN⟩
      obtain ⟨c, hc⟩ := this.1
      refine ⟨c, ?_⟩
      show A * p ^ (k + 1) = p * e * c
      rw [pow_succ, ← mul_assoc, hc]; ring
  · rw [Finset.sum_union hdisj, Finset.sum_map, Finset.mul_sum]
    rfl

theorem X_no_consec : ∀ b, b ∈ X → b - 1 ∉ X := by decide

/-- core step -/
theorem step {A p k T W : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A) (hA : A ≠ 0)
    (hB : Good (A * p ^ k) T) (hcov : Cov A p W) (hW : W ≤ T) :
    Good (A * p ^ (k + 1)) (p * T) := by
  intro y hy hyX
  have hN : A * p ^ (k + 1) ≠ 0 := by have := hp.ne_zero; positivity
  by_cases hyT : y ≤ T
  · exact R_mono hN ⟨p, by ring⟩ (hB y hyT hyX)
  push Not at hyT
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨a, haW, har, ha, hap⟩ := hcov (y % p) (Nat.mod_lt _ hp.pos)
  -- y = a + p * b
  have hya : a + p ≤ y := by omega
  have hdvd : p ∣ y - a := by
    apply (Nat.modEq_iff_dvd' (by omega)).mp
    exact har
  obtain ⟨b, hb⟩ := hdvd
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  have hbT : b ≤ T := by
    have : p * b ≤ p * T := by omega
    exact Nat.le_of_mul_le_mul_left this hp.pos
  have hyeq : y = a + p * b := by omega
  by_cases hbX : b ∈ X
  · have hb' : b - 1 ∉ X := X_no_consec b hbX
    have := R_comb hp hpA hA hap (hB (b - 1) (by omega) hb')
    have e : a + p + p * (b - 1) = y := by
      rw [hyeq]
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rwa [e] at this
  · have := R_comb hp hpA hA ha (hB b hbT hbX)
    rwa [← hyeq] at this

/-- repeated steps with fixed cover -/
theorem ext1 {A p T1 W : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A) (hA : A ≠ 0)
    (h1 : Good (A * p) T1) (hcov : Cov A p W) (hW : W ≤ T1) :
    ∀ k, Good (A * p ^ (k + 1)) (p ^ k * T1) := by
  intro k
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    have hp1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    have := step (k := k + 1) hp hpA hA ih hcov (hW.trans (by nlinarith))
    rw [show p ^ (k + 1) * T1 = p * (p ^ k * T1) by ring]
    exact this

/-- cover from Good -/
theorem notX {y : ℕ} (h : 84 ≤ y) : y ∉ X := by
  intro hm
  have hall : ∀ z ∈ X, z < 84 := by decide
  exact absurd (hall y hm) (by omega)

theorem cov_of_good {A p T : ℕ} (hp : 0 < p) (hG : Good A T) (hT : 84 + 3 * p ≤ T) :
    Cov A p (84 + 3 * p) := by
  intro r hr
  have h1 : 84 < p * (84 / p + 1) := Nat.lt_mul_div_succ 84 hp
  have h2 : p * (84 / p) ≤ 84 := Nat.mul_div_le 84 p
  have h3 : p * (84 / p + 1) = p * (84 / p) + p := by ring
  refine ⟨r + p * (84 / p + 1), ?_, ?_, ?_, ?_⟩
  · omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · exact hG _ (by omega) (notX (by omega))
  · exact hG _ (by omega) (notX (by omega))

/-- adding a new prime -/
theorem ext2 {A p T : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A) (hA : A ≠ 0)
    (hG : Good A T) (hT : 84 + 3 * p ≤ T) :
    ∀ k, Good (A * p ^ (k + 1)) (p ^ (k + 1) * T) := by
  have hcov := cov_of_good hp.pos hG hT
  have h1 : Good (A * p) (p * T) := by
    have := step (k := 0) hp hpA hA (by simpa using hG) hcov hT
    simpa using this
  intro k
  have := ext1 hp hpA hA h1 hcov (hT.trans (Nat.le_mul_of_pos_left _ hp.pos)) k
  rw [show p ^ (k + 1) * T = p ^ k * (p * T) by ring]
  exact this






theorem sig_mul (a b : ℕ) (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) :=
  Nat.Coprime.sum_divisors_mul h

theorem sig_pp (p e : ℕ) (hp : p.Prime) (h67 : 67 ≤ p) :
    66 * ∑ d ∈ (p ^ e).divisors, d < 67 * p ^ e := by
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have h1 : 67 * p ^ n ≤ p ^ n * p := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ h67
    have h2 : 66 * (p ^ n * p) + p ^ n * p ≤ 67 * (p ^ n * p) := by omega
    omega

theorem prod_step (A a B b k : ℕ) (h1 : 66 * A < 67 * a) (h2 : 66 ^ k * B < 67 ^ k * b) :
    66 ^ (k + 1) * (A * B) < 67 ^ (k + 1) * (a * b) := by
  have := Nat.mul_lt_mul'' h1 h2
  calc 66 ^ (k + 1) * (A * B) = (66 * A) * (66 ^ k * B) := by ring
    _ < (67 * a) * (67 ^ k * b) := this
    _ = 67 ^ (k + 1) * (a * b) := by ring

theorem cop (x p c a : ℕ) (hx : x.Prime) (hp : p.Prime) (h : x ≠ p) :
    Nat.Coprime (x ^ c) (p ^ a) :=
  Nat.Coprime.pow _ _ ((Nat.coprime_primes hx hp).2 h)

theorem x_le_61 (x p q r s t u c a b g k w v : ℕ)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (h1 : x < p) (h2 : p < q) (h3 : q < r) (h4 : r < s) (h5 : s < t) (h6 : t < u)
    (hab : 810 * (x^c * (p^a * (q^b * (r^g * (s^k * (t^w * u^v)))))) <
           726 * ∑ d ∈ (x^c * (p^a * (q^b * (r^g * (s^k * (t^w * u^v)))))).divisors, d) :
    x ≤ 61 := by
  by_contra hcon
  have hx67 : 67 ≤ x := by
    by_contra h'
    interval_cases x <;> norm_num at hx
  -- coprimality
  have c6 : Nat.Coprime (t ^ w) (u ^ v) := cop _ _ _ _ ht hu (by omega)
  have c5 : Nat.Coprime (s ^ k) (t ^ w * u ^ v) :=
    Nat.Coprime.mul_right (cop _ _ _ _ hs ht (by omega)) (cop _ _ _ _ hs hu (by omega))
  have c4 : Nat.Coprime (r ^ g) (s ^ k * (t ^ w * u ^ v)) :=
    Nat.Coprime.mul_right (cop _ _ _ _ hr hs (by omega))
      (Nat.Coprime.mul_right (cop _ _ _ _ hr ht (by omega)) (cop _ _ _ _ hr hu (by omega)))
  have c3 : Nat.Coprime (q ^ b) (r ^ g * (s ^ k * (t ^ w * u ^ v))) :=
    Nat.Coprime.mul_right (cop _ _ _ _ hq hr (by omega))
      (Nat.Coprime.mul_right (cop _ _ _ _ hq hs (by omega))
        (Nat.Coprime.mul_right (cop _ _ _ _ hq ht (by omega)) (cop _ _ _ _ hq hu (by omega))))
  have c2 : Nat.Coprime (p ^ a) (q ^ b * (r ^ g * (s ^ k * (t ^ w * u ^ v)))) :=
    Nat.Coprime.mul_right (cop _ _ _ _ hp hq (by omega))
      (Nat.Coprime.mul_right (cop _ _ _ _ hp hr (by omega))
        (Nat.Coprime.mul_right (cop _ _ _ _ hp hs (by omega))
          (Nat.Coprime.mul_right (cop _ _ _ _ hp ht (by omega)) (cop _ _ _ _ hp hu (by omega)))))
  have c1 : Nat.Coprime (x ^ c) (p ^ a * (q ^ b * (r ^ g * (s ^ k * (t ^ w * u ^ v))))) :=
    Nat.Coprime.mul_right (cop _ _ _ _ hx hp (by omega))
      (Nat.Coprime.mul_right (cop _ _ _ _ hx hq (by omega))
        (Nat.Coprime.mul_right (cop _ _ _ _ hx hr (by omega))
          (Nat.Coprime.mul_right (cop _ _ _ _ hx hs (by omega))
            (Nat.Coprime.mul_right (cop _ _ _ _ hx ht (by omega)) (cop _ _ _ _ hx hu (by omega))))))
  rw [sig_mul _ _ c1, sig_mul _ _ c2, sig_mul _ _ c3, sig_mul _ _ c4, sig_mul _ _ c5,
    sig_mul _ _ c6] at hab
  have e7 := sig_pp u v hu (by omega)
  have e6 := prod_step _ _ _ _ 1 (sig_pp t w ht (by omega)) (by simpa using e7)
  have e5 := prod_step _ _ _ _ 2 (sig_pp s k hs (by omega)) e6
  have e4 := prod_step _ _ _ _ 3 (sig_pp r g hr (by omega)) e5
  have e3 := prod_step _ _ _ _ 4 (sig_pp q b hq (by omega)) e4
  have e2 := prod_step _ _ _ _ 5 (sig_pp p a hp (by omega)) e3
  have e1 := prod_step _ _ _ _ 6 (sig_pp x c hx (by omega)) e2
  norm_num at e1
  generalize (x ^ c * (p ^ a * (q ^ b * (r ^ g * (s ^ k * (t ^ w * u ^ v)))))) = M at hab e1
  generalize (∑ d ∈ (x ^ c).divisors, d) * ((∑ d ∈ (p ^ a).divisors, d) *
    ((∑ d ∈ (q ^ b).divisors, d) * ((∑ d ∈ (r ^ g).divisors, d) *
    ((∑ d ∈ (s ^ k).divisors, d) * ((∑ d ∈ (t ^ w).divisors, d) *
    ∑ d ∈ (u ^ v).divisors, d))))) = S at hab e1
  omega






theorem prod_ge_pow (P e : ℕ) (hP : 1 ≤ P) (he : 1 ≤ e) : P ≤ P ^ e := by
  calc P = P ^ 1 := (pow_one P).symm
    _ ≤ P ^ e := Nat.pow_le_pow_right hP he

theorem pow_ge_of_lt (P Q e : ℕ) (hPQ : P < Q) (he : 1 ≤ e) : P ≤ Q ^ e := by
  have hQ : 1 ≤ Q := by omega
  calc P ≤ Q := hPQ.le
    _ ≤ Q ^ e := prod_ge_pow Q e hQ he

theorem size_ok (M P k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hM : 29 ^ (7 - k) ≤ M)
    (h : 405 * M * P ^ k < 10 ^ 21) : 84 + 3 * P ≤ 100 * M := by
  by_contra hc
  have h29 : 29 ≤ M := le_trans (Nat.le_self_pow (by omega) 29) hM
  have hP : 32 * M ≤ P := by omega
  have key : 405 * M * (32 * M) ^ k ≤ 405 * M * P ^ k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP k)
  have key2 : 405 * 29 ^ (7 - k) * (32 * 29 ^ (7 - k)) ^ k ≤ 405 * M * (32 * M) ^ k := by
    gcongr
  have hnum : 405 * 29 ^ (7 - k) * (32 * 29 ^ (7 - k)) ^ k < 10 ^ 21 :=
    lt_of_le_of_lt (le_trans key2 key) h
  clear key key2 h hP hc h29 hM
  interval_cases k <;> norm_num at hnum



theorem cop_small (z m0 : ℕ) (hz : z.Prime) (hm : m0.Prime) (h : z < m0) (e : ℕ) :
    Nat.Coprime z (m0 ^ e) :=
  Nat.Coprime.pow_right _ ((Nat.coprime_primes hz hm).2 (by omega))

theorem ndvd_of_cop {x A : ℕ} (hc : Nat.Coprime x A) (h1 : 1 < x) : ¬ x ∣ A := by
  intro hd
  have := Nat.Coprime.eq_one_of_dvd hc hd
  omega

theorem copA (z : ℕ) (hz : z.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ y ∈ L, y.1.Prime ∧ z < y.1) :
    Nat.Coprime z (L.map fun y => y.1 ^ y.2).prod := by
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.map_cons, List.prod_cons]
    have hy := hL y (by simp)
    exact Nat.Coprime.mul_right (cop_small z y.1 hz hy.1 hy.2 y.2)
      (ih (fun w hw => hL w (by simp [hw])))

theorem caseH : let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,4,true),(5,1,true)] 25 7 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain rfl := List.forall₂_nil_left_iff.mp hs2
  obtain ⟨⟨x,c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p,a⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q,b⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨r,g⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨t,w⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain ⟨⟨u,v⟩, _, rfl, hl7⟩ := List.length_eq_succ_iff.mp hl6
  obtain rfl := List.length_eq_zero_iff.mp hl7
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx,_,XP,_,hc,hp,_,PP,_,ha,hq,_,QP,_,hb,hr,_,RP,_,hg,hs,_,SP,_,hk,ht6,_,TP,_,hw,
    hu,_,UP,_,hv,_⟩
  dsimp only at he1 hx hp hq hr hs ht6 hu
  have eq0 : 4 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  subst e0 e1
  intro n top hwe hdd
  -- m and n
  set m := x^c * (p^a * (q^b * (r^g * (s^k * (t^w * u^v))))) with hmdef
  have en : n = 405 * m := by simp only [n, hmdef]; simp; ring
  have hm0 : 0 < m := by positivity
  -- coprimality of 3, 5 with m
  have hcop : ∀ z, z.Prime → z ≤ 5 → Nat.Coprime z m := by
    intro z hz hz5
    have := copA z hz [(x,c),(p,a),(q,b),(r,g),(s,k),(t,w),(u,v)] (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by assumption, by simp only; omega⟩)
    simpa [hmdef] using this
  have c405 : Nat.Coprime 405 m := by
    have := Nat.Coprime.mul_left (Nat.Coprime.pow_left 4 (hcop 3 Nat.prime_three (by norm_num)))
      (hcop 5 Nat.prime_five (by norm_num))
    simpa using this
  have c135 : Nat.Coprime 135 m := by
    have := Nat.Coprime.mul_left (Nat.Coprime.pow_left 3 (hcop 3 Nat.prime_three (by norm_num)))
      (hcop 5 Nat.prime_five (by norm_num))
    simpa using this
  have s405 : ∑ d ∈ (405 : ℕ).divisors, d = 726 := by decide
  have s135 : ∑ d ∈ (135 : ℕ).divisors, d = 240 := by decide
  have sn : ∑ d ∈ n.divisors, d = 726 * ∑ d ∈ m.divisors, d := by
    rw [en, sig_mul _ _ c405, s405]
  have s135m : ∑ d ∈ (135 * m).divisors, d = 240 * ∑ d ∈ m.divisors, d := by
    rw [sig_mul _ _ c135, s135]
  -- abundance and deficiency
  have hpdn := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hab : 810 * m < 726 * ∑ d ∈ m.divisors, d := by
    have := hwe.1
    unfold Nat.Abundant at this
    omega
  have hdef : 240 * ∑ d ∈ m.divisors, d < 270 * m := by
    have hmem : 135 * m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, en]
      exact ⟨⟨3, by ring⟩, by omega⟩
    have := hdd _ hmem
    unfold Nat.Deficient at this
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 135 * m)
    omega
  -- smallest prime ≤ 61
  have hx61 : x ≤ 61 := x_le_61 x p q r s t u c a b g k w v XP PP QP RP SP TP UP
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hab
  have hxL : x ∈ [29,31,37,41,43,47,53,59,61] := by
    clear hmdef
    interval_cases x <;> first | (simp; done) | (exfalso; norm_num at XP)
  -- Good chain
  have nd : ∀ z A, z.Prime → Nat.Coprime z A → ¬ z ∣ A := fun z A hz hc =>
    ndvd_of_cop hc hz.one_lt
  have cxp : ∀ y z e, y.Prime → z.Prime → y < z → Nat.Coprime z (y ^ e) := by
    intro y z e hy hz hyz
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hz hy).2 (by omega))
  have c405z : ∀ z, z.Prime → 25 ≤ z → Nat.Coprime z 405 := by
    intro z hz hz25
    have h3 : Nat.Coprime z 3 := (Nat.coprime_primes hz Nat.prime_three).2 (by omega)
    have h5 : Nat.Coprime z 5 := (Nat.coprime_primes hz Nat.prime_five).2 (by omega)
    have := Nat.Coprime.mul_right (Nat.Coprime.pow_right 4 h3) h5
    simpa using this
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have G1 : Good (405 * x ^ (c' + 1)) (x ^ c' * (100 * x)) :=
    ext1 XP (nd _ _ XP (c405z x XP hx)) (by norm_num) (base_good x hxL) (base_cov x hxL)
      (by have := List.mem_cons.mp hxL; omega) c'
  -- size facts: lower bounds for n
  have ntop : n < 10 ^ 21 := top
  rw [en, hmdef] at ntop
  have px : 29 ≤ x := by
    have := List.mem_cons.mp hxL; simp at hxL; omega
  have lx : x ≤ x ^ (c' + 1) := prod_ge_pow x _ (by omega) (by omega)
  have lp : p ≤ p ^ (a' + 1) := prod_ge_pow p _ (by omega) (by omega)
  have lq : p ≤ q ^ (b' + 1) := pow_ge_of_lt p q _ (by omega) (by omega)
  have lr : p ≤ r ^ (g' + 1) := pow_ge_of_lt p r _ (by omega) (by omega)
  have ls : p ≤ s ^ (k' + 1) := pow_ge_of_lt p s _ (by omega) (by omega)
  have lt' : p ≤ t ^ (w' + 1) := pow_ge_of_lt p t _ (by omega) (by omega)
  have lu : p ≤ u ^ (v' + 1) := pow_ge_of_lt p u _ (by omega) (by omega)
  -- step 2 (prime p)
  have T2 : 84 + 3 * p ≤ x ^ c' * (100 * x) := by
    have h := size_ok (x ^ (c' + 1)) p 6 (by norm_num) (by norm_num) (by simpa using px.trans lx)
      (by
        calc 405 * x ^ (c' + 1) * p ^ 6
            = 405 * x ^ (c' + 1) * (p * (p * (p * (p * (p * p))))) := by ring
          _ ≤ 405 * x ^ (c' + 1) * (p ^ (a' + 1) * (q ^ (b' + 1) * (r ^ (g' + 1) *
              (s ^ (k' + 1) * (t ^ (w' + 1) * u ^ (v' + 1)))))) := by gcongr
          _ < 10 ^ 21 := lt_of_eq_of_lt (by ring) ntop)
    calc 84 + 3 * p ≤ 100 * x ^ (c' + 1) := h
      _ = x ^ c' * (100 * x) := by ring
  have G2 := ext2 PP (nd _ _ PP (Nat.Coprime.mul_right (c405z p PP (by omega))
      (cxp x p _ XP PP (by omega)))) (by positivity) G1 T2 a'
  have p29 : 29 ≤ p := by omega
  have lq' : q ≤ q ^ (b' + 1) := prod_ge_pow q _ (by omega) (by omega)
  have lr' : q ≤ r ^ (g' + 1) := pow_ge_of_lt q r _ (by omega) (by omega)
  have ls' : q ≤ s ^ (k' + 1) := pow_ge_of_lt q s _ (by omega) (by omega)
  have lt'' : q ≤ t ^ (w' + 1) := pow_ge_of_lt q t _ (by omega) (by omega)
  have lu' : q ≤ u ^ (v' + 1) := pow_ge_of_lt q u _ (by omega) (by omega)
  have lr2 : r ≤ r ^ (g' + 1) := prod_ge_pow r _ (by omega) (by omega)
  have ls2 : r ≤ s ^ (k' + 1) := pow_ge_of_lt r s _ (by omega) (by omega)
  have lt2 : r ≤ t ^ (w' + 1) := pow_ge_of_lt r t _ (by omega) (by omega)
  have lu2 : r ≤ u ^ (v' + 1) := pow_ge_of_lt r u _ (by omega) (by omega)
  have ls3 : s ≤ s ^ (k' + 1) := prod_ge_pow s _ (by omega) (by omega)
  have lt3 : s ≤ t ^ (w' + 1) := pow_ge_of_lt s t _ (by omega) (by omega)
  have lu3 : s ≤ u ^ (v' + 1) := pow_ge_of_lt s u _ (by omega) (by omega)
  have lt4 : t ≤ t ^ (w' + 1) := prod_ge_pow t _ (by omega) (by omega)
  have lu4 : t ≤ u ^ (v' + 1) := pow_ge_of_lt t u _ (by omega) (by omega)
  have lu5 : u ≤ u ^ (v' + 1) := prod_ge_pow u _ (by omega) (by omega)
  have q29 : 29 ≤ q := by omega
  have r29 : 29 ≤ r := by omega
  have s29 : 29 ≤ s := by omega
  have t29 : 29 ≤ t := by omega
  have X1 : 29 ≤ x ^ (c' + 1) := px.trans lx
  have X2 : 29 ≤ p ^ (a' + 1) := p29.trans lp
  have X3 : 29 ≤ q ^ (b' + 1) := q29.trans lq'
  have X4 : 29 ≤ r ^ (g' + 1) := r29.trans lr2
  have X5 : 29 ≤ s ^ (k' + 1) := s29.trans ls3
  have X6 : 29 ≤ t ^ (w' + 1) := t29.trans lt4
  -- step 3 (prime q)
  have T3 : 84 + 3 * q ≤ p ^ (a' + 1) * (x ^ c' * (100 * x)) := by
    have h := size_ok (x ^ (c' + 1) * p ^ (a' + 1)) q 5 (by norm_num) (by norm_num)
      (by have := Nat.mul_le_mul X1 X2; norm_num at this ⊢; exact this)
      (by
        calc 405 * (x ^ (c' + 1) * p ^ (a' + 1)) * q ^ 5
            = 405 * x ^ (c' + 1) * p ^ (a' + 1) * (q * (q * (q * (q * q)))) := by ring
          _ ≤ 405 * x ^ (c' + 1) * p ^ (a' + 1) * (q ^ (b' + 1) * (r ^ (g' + 1) *
              (s ^ (k' + 1) * (t ^ (w' + 1) * u ^ (v' + 1))))) := by gcongr
          _ < 10 ^ 21 := lt_of_eq_of_lt (by ring) ntop)
    calc 84 + 3 * q ≤ 100 * (x ^ (c' + 1) * p ^ (a' + 1)) := h
      _ = p ^ (a' + 1) * (x ^ c' * (100 * x)) := by ring
  have G3 := ext2 QP (nd _ _ QP (Nat.Coprime.mul_right (Nat.Coprime.mul_right (c405z q QP (by omega))
      (cxp x q _ XP QP (by omega))) (cxp p q _ PP QP (by omega)))) (by positivity) G2 T3 b'
  -- step 4 (prime r)
  have T4 : 84 + 3 * r ≤ q ^ (b' + 1) * (p ^ (a' + 1) * (x ^ c' * (100 * x))) := by
    have h := size_ok (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1)) r 4 (by norm_num) (by norm_num)
      (by
        have := Nat.mul_le_mul (Nat.mul_le_mul X1 X2) X3
        norm_num at this ⊢; exact this)
      (by
        calc 405 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1)) * r ^ 4
            = 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * (r * (r * (r * r))) := by ring
          _ ≤ 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * (r ^ (g' + 1) *
              (s ^ (k' + 1) * (t ^ (w' + 1) * u ^ (v' + 1)))) := by gcongr
          _ < 10 ^ 21 := lt_of_eq_of_lt (by ring) ntop)
    calc 84 + 3 * r ≤ 100 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1)) := h
      _ = q ^ (b' + 1) * (p ^ (a' + 1) * (x ^ c' * (100 * x))) := by ring
  have G4 := ext2 RP (nd _ _ RP (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (c405z r RP (by omega))
      (cxp x r _ XP RP (by omega))) (cxp p r _ PP RP (by omega))) (cxp q r _ QP RP (by omega))))
      (by positivity) G3 T4 g'
  -- step 5 (prime s)
  have T5 : 84 + 3 * s ≤ r ^ (g' + 1) * (q ^ (b' + 1) * (p ^ (a' + 1) * (x ^ c' * (100 * x)))) := by
    have h := size_ok (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1)) s 3
      (by norm_num) (by norm_num)
      (by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul X1 X2) X3) X4
        norm_num at this ⊢; exact this)
      (by
        calc 405 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1)) * s ^ 3
            = 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * (s * (s * s)) := by
              ring
          _ ≤ 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) *
              (s ^ (k' + 1) * (t ^ (w' + 1) * u ^ (v' + 1))) := by gcongr
          _ < 10 ^ 21 := lt_of_eq_of_lt (by ring) ntop)
    calc 84 + 3 * s ≤ 100 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1)) := h
      _ = r ^ (g' + 1) * (q ^ (b' + 1) * (p ^ (a' + 1) * (x ^ c' * (100 * x)))) := by ring
  have G5 := ext2 SP (nd _ _ SP (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (c405z s SP (by omega))
      (cxp x s _ XP SP (by omega))) (cxp p s _ PP SP (by omega))) (cxp q s _ QP SP (by omega)))
      (cxp r s _ RP SP (by omega))))
      (by positivity) G4 T5 k'
  -- step 6 (prime t)
  have T6 : 84 + 3 * t ≤ s ^ (k' + 1) * (r ^ (g' + 1) * (q ^ (b' + 1) * (p ^ (a' + 1) *
      (x ^ c' * (100 * x))))) := by
    have h := size_ok (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1))
      t 2 (by norm_num) (by norm_num)
      (by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul X1 X2) X3) X4) X5
        norm_num at this ⊢; exact this)
      (by
        calc 405 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1)) * t ^ 2
            = 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1) *
              (t * t) := by ring
          _ ≤ 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1) *
              (t ^ (w' + 1) * u ^ (v' + 1)) := by gcongr
          _ < 10 ^ 21 := lt_of_eq_of_lt (by ring) ntop)
    calc 84 + 3 * t ≤ 100 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) *
        s ^ (k' + 1)) := h
      _ = s ^ (k' + 1) * (r ^ (g' + 1) * (q ^ (b' + 1) * (p ^ (a' + 1) *
          (x ^ c' * (100 * x))))) := by ring
  have G6 := ext2 TP (nd _ _ TP (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (c405z t TP (by omega))
      (cxp x t _ XP TP (by omega))) (cxp p t _ PP TP (by omega))) (cxp q t _ QP TP (by omega)))
      (cxp r t _ RP TP (by omega))) (cxp s t _ SP TP (by omega))))
      (by positivity) G5 T6 w'
  -- step 7 (prime u)
  have T7 : 84 + 3 * u ≤ t ^ (w' + 1) * (s ^ (k' + 1) * (r ^ (g' + 1) * (q ^ (b' + 1) *
      (p ^ (a' + 1) * (x ^ c' * (100 * x)))))) := by
    have h := size_ok (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1) *
      t ^ (w' + 1)) u 1 (by norm_num) (by norm_num)
      (by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul X1 X2) X3) X4) X5) X6
        norm_num at this ⊢; exact this)
      (by
        calc 405 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1) *
              t ^ (w' + 1)) * u ^ 1
            = 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1) *
              t ^ (w' + 1) * u := by ring
          _ ≤ 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1) *
              t ^ (w' + 1) * u ^ (v' + 1) := by gcongr
          _ < 10 ^ 21 := lt_of_eq_of_lt (by ring) ntop)
    calc 84 + 3 * u ≤ 100 * (x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) *
        s ^ (k' + 1) * t ^ (w' + 1)) := h
      _ = t ^ (w' + 1) * (s ^ (k' + 1) * (r ^ (g' + 1) * (q ^ (b' + 1) *
          (p ^ (a' + 1) * (x ^ c' * (100 * x)))))) := by ring
  have G7 := ext2 UP (nd _ _ UP (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (c405z u UP (by omega))
      (cxp x u _ XP UP (by omega))) (cxp p u _ PP UP (by omega))) (cxp q u _ QP UP (by omega)))
      (cxp r u _ RP UP (by omega))) (cxp s u _ SP UP (by omega))) (cxp t u _ TP UP (by omega))))
      (by positivity) G6 T7 v'
  -- final
  have Gn : Good n (100 * m) := by
    have e1 : n = 405 * x ^ (c' + 1) * p ^ (a' + 1) * q ^ (b' + 1) * r ^ (g' + 1) * s ^ (k' + 1) *
        t ^ (w' + 1) * u ^ (v' + 1) := by rw [en, hmdef]; ring
    have e2 : 100 * m = u ^ (v' + 1) * (t ^ (w' + 1) * (s ^ (k' + 1) * (r ^ (g' + 1) *
        (q ^ (b' + 1) * (p ^ (a' + 1) * (x ^ c' * (100 * x))))))) := by rw [hmdef]; ring
    rw [e1, e2]; exact G7
  set S := ∑ d ∈ m.divisors, d with hS
  set E := 726 * S - 810 * m with hE
  have hE6 : E % 6 = 0 := by omega
  have hEX : E ∉ X := by
    intro hm
    have hall : ∀ z ∈ X, z % 6 ≠ 0 := by decide
    exact hall E hm hE6
  have hEle : E ≤ 100 * m := by omega
  obtain ⟨sE, hsE, hsum⟩ := Gn E hEle hEX
  have hEn : E < n := by omega
  have hsub : sE ⊆ n.properDivisors := by
    intro d hd
    have hdn := Nat.mem_divisors.mp (hsE hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hdn.1, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn.1) ?_⟩
    rintro rfl
    have := Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hd
    omega
  have hsd := Finset.sum_sdiff hsub (f := fun i => i)
  apply hwe.2
  refine ⟨by omega, n.properDivisors \ sE, Finset.sdiff_subset, ?_⟩
  omega


end S067

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1.H1 := S067.caseH

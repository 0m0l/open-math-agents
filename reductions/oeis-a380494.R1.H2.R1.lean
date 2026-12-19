import OMAReductions.R_oeis_a380494_R1

-- uses note #565194
-- uses note #791936
-- uses note #848496
/-!
# Finite windows for inversions of primes in A380494

For every integer p at least 101, a missing p bounds the size and index of
the first term that could introduce a larger prime q. The proof combines
an explicit decimal multiple of given digit sum with a count of the
distinct successors of smaller multiples of the current divisor.

The sequence and decimal-complement lemmas in the first namespace are
from Brean0's permutation proof, as adapted by intellicoins1. The
two-coefficient construction sharpens the threshold argument in Brean0's
PrimeOrder.md. The first subproblem covers the remaining small adjacent
pairs, including the unresolved comparisons around 101.
-/

namespace OMA.T81Permutation
open OMA.S_oeis_a380494


lemma terms_length (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+1) :
    (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]; omega

lemma x0 : (fun i : ℕ => a (i+1)) 0 = 1 := by change a 1 = 1; rw [a,if_neg (by decide),stable (k:=0) (by decide) (by decide)]; rfl

lemma termStep (k : ℕ) : (fun i : ℕ => a (i+1)) (k+1) = next (terms k) := by
  change a (k+1+1) = _
  rw [a,if_neg (by omega),stable (k := k+1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length,List.getD]
  · simp [terms_length]

lemma memTerms (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k, (fun i : ℕ => a (i+1)) i = m := by
  induction k with
  | zero => simp [terms,x0,eq_comm]
  | succ k ih =>
    rw [terms,List.mem_cons,← termStep,ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨k+1,le_rfl,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases le_or_gt i k with h|h
      · exact Or.inr ⟨i,h,he⟩
      · exact Or.inl (by simpa [show i=k+1 by omega] using he.symm)

private lemma head (k : ℕ) : (terms k).headD 0 = (fun i : ℕ => a (i+1)) k := by
  cases k with
  | zero => exact x0.symm
  | succ k => exact (termStep k).symm


lemma stepEq (k : ℕ) : (fun i : ℕ => a (i+1)) (k+1) = sInf {m | (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k m} := by
  rw [termStep,next,head]
  congr 1
  ext m
  simp [memTerms]

lemma greedyLe {k m : ℕ} (h : (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k m) : (fun i : ℕ => a (i+1)) (k+1) ≤ m := by rw [stepEq]; exact Nat.sInf_le h


lemma lePrefix {i k : ℕ} (h : k ≤ i) : (fun i : ℕ => a (i+1)) k ≤ (fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) i :=
  Finset.le_sup (f := (fun i : ℕ => a (i+1))) (Finset.mem_range.mpr (by omega))

lemma step (k : ℕ) : (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k ((fun i : ℕ => a (i+1)) (k+1)) := by
  rw [stepEq]; apply Nat.sInf_mem (s:={m | (fun k m : ℕ => 0 < m ∧ (∀ i ≤ k, a (i+1) ≠ m) ∧ ((Nat.digits 10 (a (k+1))).sum + 1) ∣ m) k m})
  have hd : 0 < (fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) k) := Nat.succ_pos _
  have hle := Nat.le_mul_of_pos_left ((fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) k+1) hd
  exact ⟨(fun n : ℕ => (Nat.digits 10 n).sum + 1) ((fun i : ℕ => a (i+1)) k)*((fun i : ℕ => (Finset.range (i+1)).sup (fun j : ℕ => a (j+1))) k+1),Nat.mul_pos hd (by omega),
    fun j hj he => by
      have hjle := lePrefix hj
      dsimp only at hjle hle he ⊢
      rw [he] at hjle
      omega,dvd_mul_right _ _⟩

lemma xpos (k : ℕ) : 0 < (fun i : ℕ => a (i+1)) k := by
  cases k with
  | zero => rw [x0]; decide
  | succ k => exact (step k).1

lemma xinj : Function.Injective (fun i : ℕ => a (i+1)) := by
  have before (i j : ℕ) (h : i < j) : (fun i : ℕ => a (i+1)) i ≠ (fun i : ℕ => a (i+1)) j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step j).2.1 i (by omega)
  exact fun i j he => le_antisymm (le_of_not_gt (fun h => before j i h he.symm))
    (le_of_not_gt (fun h => before i j h he))

lemma sum_low {b : ℕ} (hb : b < 10) (u : ℕ) : (fun n : ℕ => (Nat.digits 10 n).sum) (b+10*u) = b+(fun n : ℕ => (Nat.digits 10 n).sum) u := by
  by_cases nz : b ≠ 0 ∨ u ≠ 0
  · simp [Nat.digits_add 10 (by decide) b u hb nz]
  · push Not at nz
    simp [nz.1,nz.2]

lemma splitDigits {k lo hi : ℕ} (h : lo < 10^k) : (fun n : ℕ => (Nat.digits 10 n).sum) (lo + 10^k*hi) = (fun n : ℕ => (Nat.digits 10 n).sum) lo + (fun n : ℕ => (Nat.digits 10 n).sum) hi := by
  induction k generalizing lo hi with
  | zero => simp_all
  | succ k ih =>
    have hl : lo/10 < 10^k := by rw [pow_succ] at h; omega
    have re : lo = lo%10 + 10*(lo/10) := (Nat.mod_add_div _ _).symm
    calc (fun n : ℕ => (Nat.digits 10 n).sum) (lo+10^(k+1)*hi) = (fun n : ℕ => (Nat.digits 10 n).sum) (lo%10 + 10*(lo/10+10^k*hi)) := by congr 1; rw [pow_succ]; nlinarith
         _ = lo%10 + ((fun n : ℕ => (Nat.digits 10 n).sum) (lo/10) + (fun n : ℕ => (Nat.digits 10 n).sum) hi) := by rw [sum_low (Nat.mod_lt _ (by decide)),ih hl]
         _ = (fun n : ℕ => (Nat.digits 10 n).sum) lo + (fun n : ℕ => (Nat.digits 10 n).sum) hi := by
           conv_rhs => rw [re,sum_low (Nat.mod_lt _ (by decide))]
           omega

lemma complement {k u v : ℕ} (h : u+v+1=10^k) : (fun n : ℕ => (Nat.digits 10 n).sum) u + (fun n : ℕ => (Nat.digits 10 n).sum) v = 9*k := by
  induction k generalizing u v with
  | zero => simp_all
  | succ k ih =>
    rw [pow_succ] at h
    have hlow : u%10+v%10 = 9 := by omega
    have hhi : u/10+v/10+1 = 10^k := by omega
    have low (n : ℕ) : (fun n : ℕ => (Nat.digits 10 n).sum) n = n%10+(fun n : ℕ => (Nat.digits 10 n).sum) (n/10) := by
      calc (fun n : ℕ => (Nat.digits 10 n).sum) n = (fun n : ℕ => (Nat.digits 10 n).sum) (n%10+10*(n/10)) := congrArg (fun n : ℕ => (Nat.digits 10 n).sum) (Nat.mod_add_div n 10).symm
           _ = _ := sum_low (Nat.mod_lt _ (by decide)) _
    have := ih hhi
    rw [low u,low v]
    omega

lemma sum_bound {k n : ℕ} (hn : n < 10^k) : (fun n : ℕ => (Nat.digits 10 n).sum) n ≤ 9*k := by
  have h := complement (k:=k) (u:=n) (v:=10^k-n-1) (by omega)
  omega


end OMA.T81Permutation

namespace OMA.A380494

private theorem digits_vs_pow (n : ℕ) (hn : 2 ≤ n) : 18 * (n + 3) ≤ 10 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem numeric_bounds (s : ℕ) (hs : 100 ≤ s) :
    let h := Nat.log 10 s + 1
    let k := s / 9 + 2 * h + 2
    let C := 9 * k + 1
    let U := 9 * 10 ^ (s / 9)
    9 * C < 10 ^ (h + 2) ∧
      18 * (h + 2) ≤ s ∧ C * (C * U + 1) < 10 ^ k := by
  dsimp only
  let h := Nat.log 10 s + 1
  let C := 9 * (s / 9 + 2 * h + 2) + 1
  let A := 10 ^ h
  let B := 10 ^ (s / 9)
  have hl : 2 ≤ Nat.log 10 s :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have h₁ : 18 * (h + 2) ≤ s :=
    (digits_vs_pow (Nat.log 10 s) hl).trans (Nat.pow_log_le_self _ (by omega))
  have hsA : s < A := Nat.lt_pow_succ_log_self (by decide) s
  have hC : C ≤ 2 * A := by dsimp [C]; omega
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  change 9 * C < 10 ^ (h + 2) ∧ 18 * (h + 2) ≤ s ∧
    C * (C * (9 * B) + 1) < 10 ^ (s / 9 + 2 * h + 2)
  refine ⟨?_, h₁, ?_⟩
  · rw [pow_add]
    change 9 * C < A * 100
    omega
  have hAB : 1 ≤ A * B := Nat.mul_pos hA hB
  have hsquare : 0 < B * A ^ 2 := by positivity
  have hsmall : (2 * A) * (9 * B) + 1 ≤ 19 * (A * B) := by
    nlinarith only [hAB]
  calc
    C * (C * (9 * B) + 1) ≤ (2 * A) * ((2 * A) * (9 * B) + 1) := by gcongr
    _ ≤ (2 * A) * (19 * (A * B)) := Nat.mul_le_mul_left _ hsmall
    _ < B * A ^ 2 * 100 := by nlinarith only [hsquare]
    _ = 10 ^ (s / 9 + 2 * h + 2) := by
      rw [pow_add, pow_add, mul_comm 2 h, pow_mul]
      rfl

end OMA.A380494

namespace A380494Crossing

theorem crossing_bound (x D : ℕ → ℕ) (xinj : Function.Injective x)
    (xp : ∀ j, 0 < x j) (dp : ∀ z, 0 < D z)
    (hdiv : ∀ j, D (x j) ∣ x (j+1))
    (sat : ∀ i m, 0 < m → D (x i) ∣ m → m < x (i+1) → ∃ j ≤ i, x j = m)
    (hmod : ∀ z, 3 ∣ z → ¬ 3 ∣ D z)
    {i C M : ℕ} (drivers : ∀ j ≤ i, D (x j) ≤ C)
    (cap : ∀ j ≤ i, ¬ 3 ∣ D (x j) → x (j+1) ≤ D (x j)*M) :
    x (i+1) ≤ D (x i)*(C*M+1) := by
  classical
  let d := D (x i)
  have hd : 0 < d := dp _
  have hc := drivers i le_rfl
  change d ≤ C at hc
  by_cases bad : 3 ∣ d
  · by_contra! hlarge
    change d*(C*M+1) < x (i+1) at hlarge
    have visited (t : Fin (C*M+1)) : ∃ j ≤ i, x j = d*(t.val+1) := by
      apply sat
      · exact Nat.mul_pos hd (by omega)
      · exact dvd_mul_right _ _
      · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hlarge
    choose j hj he using visited
    have good (t : Fin (C*M+1)) : ¬3 ∣ D (x (j t)) := by
      apply hmod
      rw [he t]
      exact dvd_mul_of_dvd_left bad _
    let e := fun t => D (x (j t))
    let y := fun t => x (j t + 1)
    have epos (t) : 0 < e t := dp _
    have ypos (t) : 0 < y t := xp _
    have ediv (t) : e t ∣ y t := hdiv _
    have eqy (t) : e t * (y t / e t) = y t := Nat.mul_div_cancel' (ediv t)
    have qpos (t) : 0 < y t / e t :=
      Nat.div_pos (Nat.le_of_dvd (ypos t) (ediv t)) (epos t)
    have qbound (t) : y t / e t ≤ M := by
      apply Nat.le_of_mul_le_mul_left _ (epos t)
      rw [eqy]
      exact cap _ (hj t) (good t)
    let f : Fin (C*M+1) → Fin C × Fin M := fun t =>
      (⟨e t - 1, by
         have hi : e t ≤ C := drivers _ (hj t)
         have hp := epos t
         omega⟩,
       ⟨y t / e t - 1, by
         have hi := qbound t
         have hp := qpos t
         omega⟩)
    have hf : Function.Injective f := by
      intro t u h
      have h1 : e t - 1 = e u - 1 := congrArg (fun v : Fin C × Fin M => v.1.val) h
      have h2 : y t / e t - 1 = y u / e u - 1 := congrArg (fun v : Fin C × Fin M => v.2.val) h
      have heq : e t = e u := by have := epos t; have := epos u; omega
      have hq : y t / e t = y u / e u := by have := qpos t; have := qpos u; omega
      have hy : y t = y u := by rw [← eqy t, ← eqy u, hq, heq]
      have hj' : j t + 1 = j u + 1 := xinj hy
      have hj'' : j t = j u := by omega
      have hmul := (he t).symm.trans ((congrArg x hj'').trans (he u))
      have := Nat.eq_of_mul_eq_mul_left hd hmul
      exact Fin.ext (by omega)
    have := Fintype.card_le_of_injective f hf
    simp at this
  · have h := cap i le_rfl bad
    apply h.trans
    apply Nat.mul_le_mul_left
    have hm := Nat.mul_le_mul_right M (show 1 ≤ C by omega)
    simpa using hm.trans (Nat.le_succ _)

theorem prefix_bound_of_witness (x D : ℕ → ℕ) (xinj : Function.Injective x)
    (xp : ∀ j, 0 < x j) (dp : ∀ z, 0 < D z)
    (hdiv : ∀ j, D (x j) ∣ x (j+1))
    (sat : ∀ i m, 0 < m → D (x i) ∣ m → m < x (i+1) → ∃ j ≤ i, x j = m)
    (hmod : ∀ z, 3 ∣ z → ¬ 3 ∣ D z)
    {n C M T p : ℕ} (first : x 0 < T) (digits : ∀ z < T, D z ≤ C)
    (scale : C*(C*M+1) < T)
    (witness : ∀ b, 0 < b → b ≤ C → ¬3 ∣ b →
      ∃ w, 0 < w ∧ b ∣ w ∧ w ≤ b*M ∧ D w = p)
    (absent : ∀ j < n, D (x j) ≠ p) : x n < T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact first
    | succ i =>
      have small (j : ℕ) (hj : j ≤ i) : x j < T :=
        ih j (by omega) (fun k hk => absent k (by omega))
      have drivers (j : ℕ) (hj : j ≤ i) : D (x j) ≤ C := digits _ (small j hj)
      have cap (j : ℕ) (hj : j ≤ i) (good : ¬3 ∣ D (x j)) :
          x (j+1) ≤ D (x j)*M := by
        obtain ⟨w, hp, hd, hl, he⟩ := witness _ (dp _) (drivers j hj) good
        by_contra! h
        obtain ⟨k, hk, eq⟩ := sat j w hp hd (by omega)
        exact absent k (by omega) (eq ▸ he)
      have upper := crossing_bound x D xinj xp dp hdiv sat hmod drivers cap
      exact upper.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (drivers i le_rfl)) scale)

open OMA.S_oeis_a380494 OMA.T81Permutation

theorem prefix_bound {n K M p : ℕ} (hK : 0 < K)
    (scale : (9*K+1)*((9*K+1)*M+1) < 10^K)
    (witness : ∀ b, 0 < b → b ≤ 9*K+1 → ¬3 ∣ b →
      ∃ w, 0 < w ∧ b ∣ w ∧ w ≤ b*M ∧ (Nat.digits 10 w).sum + 1 = p)
    (absent : ∀ j < n, (Nat.digits 10 (a (j+1))).sum + 1 ≠ p) : a (n+1) < 10^K := by
  let x := fun i : ℕ => a (i+1)
  let D := fun z : ℕ => (Nat.digits 10 z).sum + 1
  apply prefix_bound_of_witness x D xinj xpos (fun _ => Nat.succ_pos _)
    (fun i => (step i).2.2) _ _ (C := 9*K+1) (M := M) _ _ scale witness absent
  · intro i m hm hd hlt
    by_contra! missing
    exact hlt.not_ge (greedyLe ⟨hm, missing, hd⟩)
  · intro z hz
    have h := Nat.modEq_three_digits_sum z
    change z % 3 = (Nat.digits 10 z).sum % 3 at h
    change ¬ 3 ∣ (Nat.digits 10 z).sum + 1
    omega
  · have hfirst : x 0 = 1 := x0
    rw [hfirst]
    exact one_lt_pow₀ (by decide) hK.ne'
  · intro z hz
    have h := sum_bound hz
    change (Nat.digits 10 z).sum + 1 ≤ _
    exact Nat.add_le_add_right h _

end A380494Crossing

namespace OMA.A380494
open OMA.S_oeis_a380494 OMA.T81Permutation

theorem index_lt_of_bounded_prefix (x : ℕ → ℕ) (hi : Function.Injective x)
    {n T : ℕ} (hb : ∀ j ≤ n, x j < T) : n < T := by
  let f : Fin (n+1) → Fin T := fun j => ⟨x j.val, hb _ (by omega)⟩
  have hf : Function.Injective f := fun _ _ he =>
    Fin.ext (hi (congrArg Fin.val he))
  have h := Fintype.card_le_of_injective f hf
  simpa using h

theorem driver_of_prime {i : ℕ} (hp : (a (i+1+1)).Prime) :
    (Nat.digits 10 (a (i+1))).sum + 1 = a (i+1+1) := by
  apply (Nat.dvd_prime_two_le hp _).mp (step i).2.2
  suffices h : (Nat.digits 10 (a (i+1))).sum ≠ 0 by omega
  intro hs
  have hlast := Nat.getLast_digit_ne_zero 10 (xpos i).ne'
  exact hlast (List.sum_eq_zero_iff.mp hs _ (List.getLast_mem _))

theorem absent_driver {p n : ℕ} (hmiss : ∀ j ≤ n, a (j+1) ≠ p) :
    ∀ j < n, (Nat.digits 10 (a (j+1))).sum + 1 ≠ p := by
  intro j hj he
  have hp : 0 < p := by omega
  have hle := greedyLe (k := j) (m := p) ⟨hp, fun k hk => hmiss k (by omega), he ▸ dvd_rfl⟩
  have hd : p ∣ a (j+1+1) := he ▸ (step j).2.2
  have hge := Nat.le_of_dvd (xpos (j+1)) hd
  exact hmiss (j+1) (by omega) (le_antisymm hle hge)

end OMA.A380494

namespace OMA.A380494

private theorem small_residue_solution :
    ∀ b s j : Fin 9, Nat.gcd b.val 9 ∣ s.val →
      ∃ i : Fin 9, (i.val + 1) * b.val ≡ j.val * b.val + s.val [MOD 9] := by
  decide

theorem balanced_pair_gcd (b s : ℕ) (hb : 0 < b) (hc : Nat.gcd b 9 ∣ s) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ j ∧ j ≤ 9 ∧
      (Nat.digits 10 (j * b - 1)).sum ≤ (Nat.digits 10 (i * b - 1)).sum ∧
      ((Nat.digits 10 (i * b - 1)).sum - (Nat.digits 10 (j * b - 1)).sum) ≡ s [MOD 9] := by
  obtain ⟨j, hj, hmin⟩ := (Finset.Icc 1 9).exists_min_image
    (fun t : ℕ => (Nat.digits 10 (t * b - 1)).sum) ⟨1, by decide⟩
  obtain ⟨hj₁, hj₉⟩ := Finset.mem_Icc.mp hj
  have hg : Nat.gcd (b % 9) 9 = Nat.gcd b 9 := by
    exact (Nat.gcd_rec 9 b).symm.trans (Nat.gcd_comm 9 b)
  have hd : Nat.gcd (b % 9) 9 ∣ s % 9 := by
    rw [hg, Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)]
    exact hc
  obtain ⟨i, hi⟩ := small_residue_solution ⟨b % 9, by omega⟩ ⟨s % 9, by omega⟩
    ⟨j % 9, by omega⟩ hd
  change (i.val+1)*(b%9) ≡ (j%9)*(b%9)+(s%9) [MOD 9] at hi
  have hmul : (i.val+1)*b ≡ j*b+s [MOD 9] :=
    ((Nat.mod_modEq _ _).symm.mul_left _).trans (hi.trans
      (((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).add (Nat.mod_modEq _ _)))
  have hi₁ : 1 ≤ i.val+1 := by omega
  have hi₉ : i.val+1 ≤ 9 := by omega
  have hmin' := hmin (i.val+1) (Finset.mem_Icc.mpr ⟨hi₁, hi₉⟩)
  refine ⟨i.val+1,j,hi₁,hi₉,hj₁,hj₉,hmin',?_⟩
  have hip := Nat.mul_pos hi₁ hb
  have hjp := Nat.mul_pos hj₁ hb
  have hiD := Nat.modEq_nine_digits_sum ((i.val+1)*b-1)
  have hjD := Nat.modEq_nine_digits_sum (j*b-1)
  change (Nat.digits 10 (j*b-1)).sum ≤ (Nat.digits 10 ((i.val+1)*b-1)).sum at hmin'
  unfold Nat.ModEq at *
  omega

open OMA.T81Permutation

/-- A complement construction with independent upper and lower block coefficients. -/
theorem bounded_witness_gcd {s b L : ℕ} (hb : 0 < b) (hc : Nat.gcd b 9 ∣ s)
    (hL : 9 * b < 10^L) (hs : 18*L ≤ s) :
    ∃ w : ℕ, 0 < w ∧ b ∣ w ∧ w ≤ b * (9 * 10^(s/9)) ∧ (Nat.digits 10 w).sum = s := by
  obtain ⟨i, j, hi, hi9, hj, hj9, hle, hmod⟩ := balanced_pair_gcd b s hb hc
  let u := i*b
  let v := j*b
  let du := (Nat.digits 10 (u-1)).sum
  let dv := (Nat.digits 10 (v-1)).sum
  let k := (s - (du - dv))/9
  have hu : 0 < u := Nat.mul_pos hi hb
  have hv : 0 < v := Nat.mul_pos hj hb
  have hu9 : u ≤ 9*b := Nat.mul_le_mul_right _ hi9
  have hv9 : v ≤ 9*b := Nat.mul_le_mul_right _ hj9
  change dv ≤ du at hle
  change (du - dv) % 9 = s % 9 at hmod
  have hub : du ≤ 9*L := sum_bound (k:=L) (by omega)
  have hk : 9*k + (du-dv) = s := by dsimp only [k]; omega
  have hLk : L ≤ k := by omega
  have hks : k ≤ s/9 := by omega
  have hvT : v < 10^k := (lt_of_le_of_lt hv9 hL).trans_le (Nat.pow_le_pow_right (by decide) hLk)
  have hpos : 0 < i*10^k-j := by
    have hvj : j ≤ v := by dsimp [v]; exact Nat.le_mul_of_pos_right _ hb
    have hpow : 10^k ≤ i*10^k := Nat.le_mul_of_pos_left _ hi
    omega
  refine ⟨b * (i*10^k-j), Nat.mul_pos hb hpos, dvd_mul_right _ _, ?_, ?_⟩
  · apply Nat.mul_le_mul_left
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hi9 (Nat.pow_le_pow_right (by decide) hks))
  · have eq : b * (i*10^k-j) = (10^k-v)+10^k*(u-1) := by
      rw [Nat.mul_sub]
      have hu1 : u - 1 + 1 = u := by omega
      have hv1 : 10^k - v + v = 10^k := by omega
      have hu0 : u = i*b := rfl
      have hv0 : v = j*b := rfl
      have hh : b * (i*10^k) = 10^k*u := by rw [hu0]; ring
      have hh' : b*j = v := by rw [hv0]; ring
      rw [hh, hh']
      have ht : 10^k*u = 10^k*(u-1)+10^k := by conv_lhs => rw [←hu1]; rw [Nat.mul_add, Nat.mul_one]
      rw [ht]; omega
    have hcomp := complement (k:=k) (u:=10^k-v) (v:=v-1) (by omega)
    have hsplit := splitDigits (hi:=u-1) (show 10^k-v < 10^k by omega)
    dsimp only at hsplit
    rw [eq, hsplit]
    change (Nat.digits 10 (10 ^ k - v)).sum + dv = 9*k at hcomp
    change (Nat.digits 10 (10 ^ k - v)).sum + du = s
    omega

end OMA.A380494

namespace A380494Crossing
open OMA.S_oeis_a380494 OMA.T81Permutation

theorem compatible_last_driver_bound {n C M p q : ℕ}
    (initial : 1 ≤ C*M)
    (drivers : ∀ j < n, (Nat.digits 10 (a (j+1))).sum + 1 ≤ C)
    (witness : ∀ b, 0 < b → b ≤ C → Nat.gcd b 9 ∣ (p-1) →
      ∃ w, 0 < w ∧ b ∣ w ∧ w ≤ b*M ∧ (Nat.digits 10 w).sum + 1 = p)
    (absent : ∀ j < n, (Nat.digits 10 (a (j+1))).sum + 1 ≠ p)
    (last : (Nat.digits 10 (a (n+1))).sum + 1 = q)
    (hq : Nat.gcd (q-1) 9 ∣ p-1) : a (n+1) ≤ C*M := by
  cases n with
  | zero => exact x0.trans_le initial
  | succ k =>
    let b := (Nat.digits 10 (a (k+1))).sum + 1
    have hb : b ≤ C := drivers k (by omega)
    have hd : b ∣ a (k+1+1) := (step k).2.2
    have hmod := Nat.modEq_nine_digits_sum (a (k+1+1))
    have hg9 := Nat.gcd_dvd_right b 9
    have hgv := (Nat.gcd_dvd_left b 9).trans hd
    have hgs := (hmod.dvd_iff hg9).mp hgv
    have he : q - 1 = (Nat.digits 10 (a (k+1+1))).sum := by omega
    have hg : Nat.gcd b 9 ∣ Nat.gcd (q-1) 9 :=
      Nat.dvd_gcd (he ▸ hgs) hg9
    obtain ⟨w, hp, hw, hl, he⟩ := witness b (Nat.succ_pos _) hb (hg.trans hq)
    have hgreedy : a (k+1+1) ≤ w := by
      apply greedyLe (k := k)
      refine ⟨hp, ?_, hw⟩
      intro j hj eq
      exact absent j (by omega) (eq ▸ he)
    exact hgreedy.trans (hl.trans (Nat.mul_le_mul_right M hb))

end A380494Crossing

namespace OMA.A380494

private theorem enough_decimal_padding {h : ℕ} (hh : 3 ≤ h) :
    9*(18*h+19) ≤ 10^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem good_numeric_scale {s : ℕ} (hs : 100 ≤ s) :
    let h := Nat.log 10 s + 1
    let K := s / 9 + 2*h + 2
    let C := 9*K+1
    C*(9*10^(s/9)) < 10^(s/9+h+1) := by
  let h := Nat.log 10 s + 1
  let C := 9*(s/9+2*h+2)+1
  have hlen : 3 ≤ h := by
    have q : 2 ≤ Nat.log 10 s := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    dsimp only [h]
    omega
  have hp := enough_decimal_padding hlen
  have hdigits : s < 10^h := Nat.lt_pow_succ_log_self (by decide) _
  have hC : 9*C < 10^(h+1) := by
    rw [pow_succ]
    dsimp only [C]
    omega
  change C*(9*10^(s/9)) < 10^(s/9+h+1)
  rw [show s/9+h+1 = (h+1)+s/9 by omega, pow_add]
  have bound := Nat.mul_lt_mul_of_pos_right hC (pow_pos (by decide : 0 < 10) (s/9))
  simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using bound

end OMA.A380494

namespace OMA.A380494
open OMA.S_oeis_a380494 OMA.T81Permutation A380494Crossing

/-- A missing number puts the first possible larger prime inside a finite window
in both prime value and sequence index. -/
theorem missing_window {p q n : ℕ} (hp : 100 ≤ p - 1)
    (missing : ∀ j ≤ n, a (j+1) ≠ p)
    (last : (Nat.digits 10 (a (n+1))).sum + 1 = q) :
    let s := p-1
    let h := Nat.log 10 s + 1
    let K := s/9 + 2*h + 2
    n < 10^K ∧ q ≤ 9 * (if Nat.gcd (q-1) 9 ∣ s then s/9+h+1 else K) + 1 := by
  let s := p-1
  let h := Nat.log 10 s + 1
  let K := s/9 + 2*h + 2
  let C := 9*K + 1
  let M := 9*10^(s/9)
  obtain ⟨hsz, hlen, hscale⟩ := numeric_bounds s hp
  change 9*C < 10^(h+2) at hsz
  change 18*(h+2) ≤ s at hlen
  change C*(C*M+1) < 10^K at hscale
  have hK : 0 < K := by dsimp only [K]; omega
  have hwG (b : ℕ) (hb : 0 < b) (hle : b ≤ C) (hg : Nat.gcd b 9 ∣ s) :
      ∃ w, 0 < w ∧ b ∣ w ∧ w ≤ b*M ∧ (Nat.digits 10 w).sum + 1 = p := by
    have hsize := (Nat.mul_le_mul_left 9 hle).trans_lt hsz
    obtain ⟨w, hwpos, hbdiv, hwle, hws⟩ := bounded_witness_gcd hb hg hsize hlen
    exact ⟨w, hwpos, hbdiv, hwle, by dsimp [s] at hws; omega⟩
  have hw (b : ℕ) (hb : 0 < b) (hle : b ≤ C) (hthree : ¬3 ∣ b) :=
    hwG b hb hle (by
      have hc : b.Coprime 9 := by
        rw [show (9:ℕ) = 3^2 by decide]
        exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hthree).symm).pow_right 2
      simp [hc.gcd_eq_one])
  have ha := absent_driver missing
  have hl (j : ℕ) (hj : j ≤ n) : a (j+1) < 10^K :=
    prefix_bound hK hscale hw (fun t ht => ha t (by omega))
  change n < 10^K ∧ q ≤ 9*(if Nat.gcd (q-1) 9 ∣ s then s/9+h+1 else K)+1
  refine ⟨index_lt_of_bounded_prefix _ xinj hl, ?_⟩
  split
  · next hq =>
      have hm : 0 < M := by dsimp [M]; positivity
      have hC : 0 < C := Nat.succ_pos _
      have hy := compatible_last_driver_bound (Nat.mul_pos hC hm)
        (fun j hj => Nat.add_le_add_right (sum_bound (hl j hj.le)) 1) hwG ha last hq
      have hy' := hy.trans_lt (good_numeric_scale (s:=s) hp)
      have hsum := sum_bound hy'
      dsimp only at hsum
      omega
  · have hsum := sum_bound (hl n le_rfl)
    dsimp only at hsum
    omega

end OMA.A380494

namespace OMA.R_oeis_a380494_R1_H2_R1
open OMA.S_oeis_a380494 OMA.A380494 OMA.T81Permutation

/-- A finite, increasing list of occurrence indices for the primes through 113. -/
def H1 : Prop :=
  ∃ t : ℕ → ℕ, (∀ p ≤ 113, p.Prime → a (t p + 1) = p) ∧
    (∀ p q, p.Prime → q.Prime → p < q → q ≤ 113 → t p < t q)

/-- For each remaining adjacent pair only a bounded prefix and a bounded prime
gap need be tested. The first occurrence of digit sum q-1 must have p in its
prefix. The tighter bound applies when gcd(q-1, 9) divides p-1. -/
def H2 : Prop :=
  ∀ p q : ℕ, 113 ≤ p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    let s := p-1
    let h := Nat.log 10 s + 1
    let K := s/9 + 2*h + 2
    q ≤ 9*(if Nat.gcd (q-1) 9 ∣ s then s/9+h+1 else K)+1 →
    ∀ n < 10^K, (Nat.digits 10 (a (n+1))).sum + 1 = q →
      (∀ j < n, (Nat.digits 10 (a (j+1))).sum + 1 ≠ q) →
      ∃ j ≤ n, a (j+1) = p

section

private theorem adjacent_before (h1 : H1) (h2 : H2) {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (adj : ∀ r : ℕ, p<r → r<q → ¬r.Prime) (hn : a (n+1)=q) :
    ∃ j<n, a (j+1)=p := by
  by_cases hs : p < 113
  · have hq' : q ≤ 113 := le_of_not_gt (fun h => adj 113 hs h (by decide))
    obtain ⟨t, ht, hlt⟩ := h1
    have he : t q = n := xinj ((ht q hq' hq).trans hn.symm)
    exact ⟨t p, (hlt p q hp hq hpq hq').trans_le he.le, ht p (by omega) hp⟩
  cases n with
  | zero =>
    have hx : a (0+1) = 1 := x0
    exact (hq.ne_one (hn.symm.trans hx)).elim
  | succ n =>
    by_contra! hmissing
    have hm : ∀ j ≤ n, a (j+1) ≠ p := fun j hj => hmissing j (by omega)
    have hlast := (driver_of_prime (i:=n) (hn ▸ hq)).trans hn
    have hwindow := missing_window (by omega : 100 ≤ p-1) hm hlast
    have hqmiss (j : ℕ) (hj : j ≤ n) : a (j+1) ≠ q := by
      intro he
      have := xinj (he.trans hn.symm)
      omega
    obtain ⟨j, hj, he⟩ := h2 p q (by omega) hp hq hpq adj hwindow.2 n hwindow.1 hlast
      (absent_driver hqmiss)
    exact hm j hj he

private theorem before (h1 : H1) (h2 : H2) {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p<q) (hn : a (n+1)=q) :
    ∃ j<n, a (j+1)=p := by
  generalize he : q-p = gap
  induction gap using Nat.strong_induction_on generalizing p q n with
  | h g ih =>
    by_cases hmid : ∃ r : ℕ, p<r ∧ r<q ∧ r.Prime
    · obtain ⟨r,hpr,hrq,hr⟩ := hmid
      obtain ⟨j,hj,hjr⟩ := ih (q-r) (by omega) hr hq hrq hn rfl
      obtain ⟨i,hi,hip⟩ := ih (r-p) (by omega) hp hr hpr hjr rfl
      exact ⟨i,hi.trans hj,hip⟩
    · exact adjacent_before h1 h2 hp hq hpq (fun r hpr hrq hr => hmid ⟨r,hpr,hrq,hr⟩) hn

theorem main : H1 → H2 → OMA.R_oeis_a380494_R1.H2 := by
  intro h1 h2 i j hi hij hpi hpj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  rcases lt_trichotomy (a (i+1)) (a (j+1)) with h | he | h
  · exact h
  · have := xinj he
    omega
  · obtain ⟨k,hk,hv⟩ := before h1 h2 hpj hpi h rfl
    have := xinj hv
    omega

end

end OMA.R_oeis_a380494_R1_H2_R1

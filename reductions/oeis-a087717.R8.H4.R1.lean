import OMAReductions.R_oeis_a087717_R8

/-!
# Four successive six-step returns in A087717

Credit: @William7743 with Codex. Based on @MBimrose's R8 and the
six-step formula and first-exit analysis in @ilpoli's desk note 1989141.
Source: https://oeis.org/A087717

All descents here are measured against the original p. For three returns
the new input x stays below 5p/4. If no descent occurs and the prime
chain of length four does not appear, the next block is forced.
Four blocks force p = 19 + 708750 t by the mod 7 sieve and the
successive factors of 15 in p - 19.
-/

namespace OMA.R_oeis_a087717_R8_H4_R1

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R8

/-- An exit at the first, second or third return into a four-prime chain. -/
def H1 : Prop :=
  ∀ p i : ℕ, 19 < p → 1 ≤ i → i ≤ 3 →
    (∀ j : ℕ, j < i →
      let y := step^[6*j] p
      y.Prime ∧ (2*y-1).Prime ∧ (4*y-3).Prime ∧ y % 5 = 4 ∧ ((8*y-7)/5).Prime) →
    let x := step^[6*i] p
    15^i * (x-19) = 16^i * (p-19) →
    x.Prime → (2*x-1).Prime → (4*x-3).Prime → (8*x-7).Prime → x % 5 = 1 →
    ∃ n : ℕ, step^[n] x < p

/-- Four full blocks. The entire prefix is determined by the positive parameter t. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t →
    (∀ j : ℕ, j < 4 →
      let y := 19 + 14 * 15^(4-j) * 16^j * t
      y.Prime ∧ (2*y-1).Prime ∧ (4*y-3).Prime ∧ y % 5 = 4 ∧ ((8*y-7)/5).Prime) →
    ∃ n : ℕ, step^[n] (19 + 917504*t) < 19 + 708750*t

lemma lower_factor {x : ℕ} (gt : 19 < x) (odd : x % 2 = 1) :
    3 ≤ x.minFac := by
  have := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  have := minFac_ne_two x odd
  omega

lemma six {x : ℕ} (gt : 19 < x) (a : x.Prime) (b : (2*x-1).Prime)
    (c : (4*x-3).Prime) (d : x % 5 = 4) (e : ((8*x-7)/5).Prime) :
    15 * (step^[6] x) + 19 = 16 * x := by
  have h3 := mod_three x a b c (Nat.odd_iff.mp (a.odd_of_ne_two (by omega)))
  have h4 := (four_steps x a b c d (by omega)).1
  let z := 2*((8*x-7)/5)-1
  have hz : 3 ∣ z := by unfold z; omega
  have gz : 19 < z := by unfold z; omega
  have lo := lower_factor gz (by unfold z; omega)
  have hi := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hz
  have hc : ¬ z.Prime := fun h => by
    have := prime_dvd_prime_eq Nat.prime_three h hz
    omega
  have hz' : step^[5] x = z := by
    rw [Function.iterate_succ_apply' step 4 x, h4, step_prime _ e]
  rw [Function.iterate_succ_apply' step 5 x, hz', step_comp z (by omega) hc,
    show z.minFac = 3 by omega]
  unfold z
  omega

lemma forced {p x d : ℕ} (g : 19 < x) (hd : d ≤ x.minFac)
    (bound : x < p*d) (survives : p ≤ step x) : x.Prime := by
  by_contra hc
  rw [step_comp x (by omega) hc] at survives
  exact (not_lt.mpr survives) ((Nat.div_lt_iff_lt_mul (Nat.minFac_pos x)).mpr
    (bound.trans_le (Nat.mul_le_mul_left p hd)))

lemma triple {p x : ℕ} (g : 19 < x) (u : 4*x < 5*p) (odd : x % 2 = 1)
    (h : ∀ j : ℕ, p ≤ step^[j] x) :
    x.Prime ∧ (2*x-1).Prime ∧ (4*x-3).Prime := by
  have a := forced g (lower_factor g odd) (by omega : x < p*3) (h 1)
  have s := h 2
  rw [Function.iterate_succ_apply step 1 x, step_prime _ a] at s
  have b := forced (by omega : 19 < 2*x-1) (lower_factor (by omega) (by omega))
    (by omega : 2*x-1 < p*3) s
  have ht : (2*x-1) % 3 ≠ 0 := by
    intro he
    have := prime_dvd_prime_eq Nat.prime_three b (Nat.dvd_of_mod_eq_zero he)
    omega
  have hx : x % 3 ≠ 0 := by
    intro he
    have := prime_dvd_prime_eq Nat.prime_three a (Nat.dvd_of_mod_eq_zero he)
    omega
  have hm : 5 ≤ (4*x-3).minFac := by
    have lo := lower_factor (by omega : 19 < 4*x-3) (by omega)
    have pr := Nat.minFac_prime (by omega : 4*x-3 ≠ 1)
    have no4 : (4*x-3).minFac ≠ 4 := by
      intro he
      rw [he] at pr
      exact (by decide : ¬ Nat.Prime 4) pr
    have no3 : (4*x-3).minFac ≠ 3 := by
      intro he
      have hd := Nat.minFac_dvd (4*x-3)
      rw [he] at hd
      omega
    omega
  have t := h 3
  rw [Function.iterate_succ_apply step 2 x, step_prime _ a,
    Function.iterate_succ_apply step 1, step_prime _ b,
    show 2*(2*x-1)-1 = 4*x-3 by omega] at t
  exact ⟨a, b, forced (by omega) hm (by omega) t⟩

lemma three_residues {p x y : ℕ}
    (a : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 5)
    (b : x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 5)
    (c : y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 5)
    (u : 15*x + 19 = 16*p) (v : 15*y + 19 = 16*x) : p % 7 = 5 := by
  have tr (m n : ℕ) (e : 15*n + 19 = 16*m) : (n%7 + 5)%7 = (2*(m%7))%7 := by
    have h := congrArg (fun z : ℕ => z % 7) e
    change (15*n + 19)%7 = (16*m)%7 at h
    rw [Nat.add_mod, Nat.mul_mod 15, Nat.mul_mod 16] at h
    norm_num at h ⊢
    exact h
  have f := tr p x u
  have g := tr x y v
  rcases a with ha | ha | ha | ha <;> rcases b with hb | hb | hb | hb <;>
    simp [ha, hb] at f g ⊢
  omega

lemma divisible {p : ℕ} (gt : 19 < p) (m2 : p % 2 = 1) (m7 : p % 7 = 5) :
    14 ∣ p-19 := by omega

lemma evaluate {p x t j : ℕ} (lt : j ≤ 4) (g : p ≤ x) (gt : 19 < p)
    (ht : p - 19 = 708750*t) (e : 15^j * (x-19) = 16^j * (p-19)) :
    x = 19 + 14 * 15^(4-j) * 16^j * t := by
  interval_cases j <;> norm_num at e ⊢ <;> omega

lemma parameter {p t : ℕ} (gt : 19 < p) (ht : p - 19 = 708750*t) :
    0 < t ∧ p = 19 + 708750*t := by omega

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_oeis_a087717_R8.H4 := by
  intro exits long p hp hb hc hd gt he
  by_contra bad
  let X (i : ℕ) := step^[6*i] p
  let ready (y : ℕ) := y.Prime ∧ (2*y-1).Prime ∧ (4*y-3).Prime ∧
    y % 5 = 4 ∧ ((8*y-7)/5).Prime
  have surv (i j : ℕ) : p ≤ step^[j] (X i) := by
    unfold X
    rw [← Function.iterate_add_apply]
    exact le_of_not_gt (fun h => bad ⟨_, h⟩)
  have advance (i : ℕ) (r : ready (X i)) : 15 * X (i+1) + 19 = 16 * X i := by
    have g := surv i 0
    change p ≤ X i at g
    obtain ⟨a,b,c,d,e⟩ := r
    have eq : X (i+1) = step^[6] (X i) := by
      unfold X
      rw [show 6*(i+1) = 6+6*i by omega, Function.iterate_add_apply]
    rw [eq]
    exact six (by omega) a b c d e
  have blocks (i : ℕ) (hi : i ≤ 4) :
      (∀ j : ℕ, j < i → ready (X j)) ∧
      15^i * (X i - 19) = 16^i * (p - 19) := by
    induction i with
    | zero => exact ⟨fun j hj => by omega, rfl⟩
    | succ i ih =>
      obtain ⟨prev, eq⟩ := ih (by omega)
      have gl : p ≤ X i := surv i 0
      have g : 19 < X i := by omega
      have r : ready (X i) := by
        by_cases hi0 : i = 0
        · subst i
          exact ⟨hp,hb,hc,hd,he⟩
        have odd : X i % 2 = 1 := by
          have f := advance (i-1) (prev (i-1) (by omega))
          rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at f
          omega
        have ub : 4 * X i < 5 * p := by
          have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases hi' with rfl | rfl | rfl <;> norm_num at eq <;> omega
        obtain ⟨a,b,c⟩ := triple g ub odd (surv i)
        rcases mod_five (X i) a b c (by omega) with d | d
        · have lo := minFac_eight_mul_sub_seven_ge_eleven (X i) a b c d (by omega)
          have h := surv i 4
          rw [Function.iterate_succ_apply' step 3, three_steps _ a b c] at h
          have pr := forced (by omega) lo (by omega) h
          obtain ⟨n, hn⟩ := exits p i gt (by omega) (by omega) prev eq a b c pr d
          exact False.elim ((not_lt.mpr (surv i n)) hn)
        · have h := surv i 5
          rw [Function.iterate_succ_apply' step 4, (four_steps _ a b c d (by omega)).1] at h
          have lo := lower_factor (by omega : 19 < (8*X i-7)/5) (by omega)
          exact ⟨a,b,c,d,forced (by omega) lo (by omega) h⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact prev _ lt
        · exact r
      · have f := advance i r
        have k : 15 * (X (i+1) - 19) = 16 * (X i - 19) := by omega
        rw [pow_succ, mul_assoc, k, pow_succ, mul_assoc]
        calc
          _ = 16 * (15^i * (X i - 19)) := by ring
          _ = _ := by rw [eq]; ring
  obtain ⟨rs,eq⟩ := blocks 4 le_rfl
  have se (j : ℕ) (hj : j < 4) :
      X j % 7 = 1 ∨ X j % 7 = 2 ∨ X j % 7 = 3 ∨ X j % 7 = 5 := by
    obtain ⟨a,b,c,_⟩ := rs j hj
    have g : p ≤ X j := surv j 0
    exact mod_seven _ a b c (by omega)
  have m7 : p % 7 = 5 := three_residues (se 0 (by decide)) (se 1 (by decide))
    (se 2 (by decide)) (advance 0 (rs 0 (by decide))) (advance 1 (rs 1 (by decide)))
  have m2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have d15 : 15^4 ∣ p-19 := by
    apply (show Nat.Coprime (15^4) (16^4) by decide).dvd_of_dvd_mul_left
    exact ⟨X 4 - 19, eq.symm⟩
  have d14 := divisible gt m2 m7
  obtain ⟨t,ht⟩ := (show Nat.Coprime 14 (15^4) by decide).mul_dvd_of_dvd_of_dvd d14 d15
  norm_num at ht
  obtain ⟨tp, pform⟩ := parameter gt ht
  have at_j (j : ℕ) (lt : j ≤ 4) :
      X j = 19 + 14 * 15^(4-j) * 16^j * t := by
    exact evaluate lt (surv j 0) gt ht (blocks j lt).2
  have last := at_j 4 le_rfl
  norm_num at last
  obtain ⟨n,hn⟩ := long t tp (fun j hj => by
    have z := rs j hj
    rw [at_j j hj.le] at z
    exact z)
  have h := surv 4 n
  rw [last, pform] at h
  exact (not_lt.mpr h) hn

end OMA.R_oeis_a087717_R8_H4_R1

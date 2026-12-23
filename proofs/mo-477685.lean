import OMAStatements.S_mo_477685
import Mathlib

-- Problem: mo-477685
-- Upstream: https://mathoverflow.net/questions/477685
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux477685

open OMA.S_mo_477685

theorem div_mul_div' {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (hb : 0 < b) :
    c / b * (b / a) = c / a := by
  obtain ⟨s, rfl⟩ := hab
  obtain ⟨t, rfl⟩ := hbc
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hb
    · exact h
  have h1 : a * s * t / (a * s) = t := Nat.mul_div_cancel_left _ hb
  have h2 : a * s / a = s := Nat.mul_div_cancel_left _ ha
  have h3 : a * s * t / a = s * t := by rw [mul_assoc]; exact Nat.mul_div_cancel_left _ ha
  rw [h1, h2, h3, mul_comm]

theorem pm1_pos (p : ℕ) (hp : 2 ≤ p) (m : ℕ+) : 0 < p ^ (m : ℕ) - 1 := by
  have : 1 < p ^ (m : ℕ) := Nat.one_lt_pow m.pos.ne' hp
  omega

theorem pm1_dvd (p m n : ℕ) (h : m ∣ n) : p ^ m - 1 ∣ p ^ n - 1 := by
  exact Nat.pow_sub_one_dvd_pow_sub_one _ h

theorem pm1_coprime (p : ℕ) [hp : Fact p.Prime] (n : ℕ+) : Nat.Coprime (p ^ (n : ℕ) - 1) p := by
  have hpos := pm1_pos p hp.out.two_le n
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hdvd
  have h1 : p ∣ p ^ (n : ℕ) - 1 + 1 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact dvd_pow_self p n.pos.ne'
  have h2 : p ∣ 1 := (Nat.dvd_add_right hdvd).1 h1
  have := Nat.le_of_dvd one_pos h2
  have := hp.out.two_le
  omega

def nn (d : ℕ) (hd : 0 < d) : ℕ+ := ⟨Nat.totient d, Nat.totient_pos.2 hd⟩

theorem nn_dvd (p d : ℕ) (hd : 0 < d) (hc : Nat.Coprime d p) (hp : 1 ≤ p) :
    d ∣ p ^ (nn d hd : ℕ) - 1 := by
  have h := Nat.ModEq.pow_totient hc.symm
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp)).1 h.symm

def qq (p : ℕ) [hp : Fact p.Prime] (n : ℕ+) : {d : ℕ // 0 < d ∧ Nat.Coprime d p} :=
  ⟨p ^ (n : ℕ) - 1, pm1_pos p hp.out.two_le n, pm1_coprime p n⟩

theorem nl2 (p : ℕ) [Fact p.Prime] {x : ∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ}
    (hx : x ∈ normLimit p) (m n : ℕ+) (h : (m : ℕ) ∣ n) :
    x n ^ ((p ^ (n : ℕ) - 1) / (p ^ (m : ℕ) - 1)) = x m :=
  (hx : (∀ n : ℕ+, x n ∈ Fq p n) ∧
    ∀ m n : ℕ+, (m : ℕ) ∣ n → normMap p m n (x n) = x m).2 m n h

theorem nl1 (p : ℕ) [hp : Fact p.Prime] {x : ∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ}
    (hx : x ∈ normLimit p) (n : ℕ+) : x n ^ (p ^ (n : ℕ) - 1) = 1 := by
  have h : x n ^ (p ^ (n : ℕ)) = x n :=
    (hx : (∀ n : ℕ+, x n ∈ Fq p n) ∧
      ∀ m n : ℕ+, (m : ℕ) ∣ n → normMap p m n (x n) = x m).1 n
  have hpos := pm1_pos p hp.out.two_le n
  have h3 : x n ^ (p ^ (n : ℕ) - 1) * x n = 1 * x n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul]; exact h
  exact mul_right_cancel h3

theorem L1 (p : ℕ) [hp : Fact p.Prime] {x : ∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ}
    (hx : x ∈ normLimit p) (m n : ℕ+) (h : (m : ℕ) ∣ n) (d : ℕ) (hd : d ∣ p ^ (m : ℕ) - 1) :
    x n ^ ((p ^ (n : ℕ) - 1) / d) = x m ^ ((p ^ (m : ℕ) - 1) / d) := by
  rw [← nl2 p hx m n h, ← pow_mul,
    div_mul_div' hd (pm1_dvd p m n h) (pm1_pos p hp.out.two_le m)]

theorem L2 (p : ℕ) [hp : Fact p.Prime] {x : ∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ}
    (hx : x ∈ normLimit p) (m n : ℕ+) (d : ℕ) (hm : d ∣ p ^ (m : ℕ) - 1)
    (hn : d ∣ p ^ (n : ℕ) - 1) :
    x n ^ ((p ^ (n : ℕ) - 1) / d) = x m ^ ((p ^ (m : ℕ) - 1) / d) := by
  rw [← L1 p hx n (m * n) (by simp) d hn, ← L1 p hx m (m * n) (by simp) d hm]

theorem rl (p : ℕ) [Fact p.Prime]
    {y : ∀ _ : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (AlgebraicClosure (ZMod p))ˣ}
    (hy : y ∈ rootLimit p) : (∀ d, y d ^ (d : ℕ) = 1) ∧
    ∀ d d' : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (d : ℕ) ∣ d' → y d' ^ ((d' : ℕ) / d) = y d :=
  hy

end OMA.Aux477685

open OMA.S_mo_477685 OMA.Aux477685 in
theorem OMA.solution : type_of% @OMA.S_mo_477685.main := by
  intro p hp
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : 1 ≤ p := by omega
  refine ⟨?_, ?_⟩
  · intro l m n hlm hmn x _
    unfold normMap
    rw [← pow_mul]
    congr 1
    exact div_mul_div' (pm1_dvd p l m hlm) (pm1_dvd p m n hmn) (pm1_pos p hp2 m)
  · refine ⟨{
      toFun := fun x => ⟨fun d => x.1 (nn d.1 d.2.1) ^
        ((p ^ ((nn d.1 d.2.1 : ℕ+) : ℕ) - 1) / d.1), ?_⟩
      invFun := fun y => ⟨fun n => y.1 (qq p n), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }⟩
    · refine And.intro (fun d => ?_) (fun d d' h => ?_)
      · beta_reduce
        rw [← pow_mul, Nat.div_mul_cancel (nn_dvd p d.1 d.2.1 d.2.2 hp1)]
        exact nl1 p x.2 _
      · beta_reduce
        rw [← pow_mul, div_mul_div' h (nn_dvd p d'.1 d'.2.1 d'.2.2 hp1) d'.2.1]
        exact L2 p x.2 (nn d.1 d.2.1) (nn d'.1 d'.2.1) d.1 (nn_dvd p d.1 d.2.1 d.2.2 hp1)
          (dvd_trans h (nn_dvd p d'.1 d'.2.1 d'.2.2 hp1))
    · refine And.intro (fun n => ?_) (fun m n h => ?_)
      · change y.1 (qq p n) ^ (p ^ (n : ℕ)) = y.1 (qq p n)
        have h1 : y.1 (qq p n) ^ (p ^ (n : ℕ) - 1) = 1 := (rl p y.2).1 (qq p n)
        have hpos := pm1_pos p hp2 n
        calc y.1 (qq p n) ^ (p ^ (n : ℕ)) = y.1 (qq p n) ^ (p ^ (n : ℕ) - 1 + 1) := by
              rw [Nat.sub_add_cancel (by omega)]
          _ = y.1 (qq p n) := by rw [pow_succ, h1, one_mul]
      · exact (rl p y.2).2 (qq p m) (qq p n) (pm1_dvd p m n h)
    · intro x
      apply Subtype.ext
      funext n
      change x.1 (nn (p ^ (n : ℕ) - 1) _) ^
        ((p ^ ((nn (p ^ (n : ℕ) - 1) _ : ℕ+) : ℕ) - 1) / (p ^ (n : ℕ) - 1)) = x.1 n
      refine (L2 p x.2 n (nn (p ^ (n : ℕ) - 1) (pm1_pos p hp2 n)) (p ^ (n : ℕ) - 1) dvd_rfl
        (nn_dvd p _ (pm1_pos p hp2 n) (pm1_coprime p n) hp1)).trans ?_
      rw [Nat.div_self (pm1_pos p hp2 n), pow_one]
    · intro y
      apply Subtype.ext
      funext d
      exact (rl p y.2).2 d (qq p (nn d.1 d.2.1)) (nn_dvd p d.1 d.2.1 d.2.2 hp1)
    · intro x x'
      apply Subtype.ext
      funext d
      exact mul_pow _ _ _

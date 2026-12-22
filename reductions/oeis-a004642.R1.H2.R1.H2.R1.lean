import OMAReductions.R_oeis_a004642_R1_H2_R1

-- Reduction oeis-a004642.R1.H2.R1.H2.R1 of step oeis-a004642.R1.H2.R1.H2
-- Credit: @Deldor14

namespace OMA.R_oeis_a004642_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da08ab19f6e3bce1d135ce246a56454c87b01c93/reductions/oeis-a004642.R2.H2.R1.lean#L25-L75 (via LTS Wiki)
-- Reuse the digit and period lemmas of @LRC07, including the digit argument of @Haruzame0.
private theorem zeroDigit (i : ℕ) : ∀ N : ℕ, 3^i ≤ N → N/3^i%3=0 → 0 ∈ Nat.digits 3 N := by
  induction i with
  | zero =>
    intro N hN hz
    rw [Nat.digits_def' (by decide) (by simp only [pow_zero] at hN; omega)]
    simp only [pow_zero, Nat.div_one] at hz
    rw [hz]
    exact List.mem_cons_self
  | succ i ih =>
    intro N hN hz
    have hn : 0 < N := (Nat.pow_pos (by decide) : 0 < (3:ℕ)^(i+1)).trans_le hN
    rw [pow_succ] at hN hz
    rw [Nat.mul_comm (3^i) 3, ← Nat.div_div_eq_div_mul] at hz
    rw [Nat.digits_def' (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (N/3)
      ((Nat.le_div_iff_mul_le (by decide)).mpr hN) hz)

-- Lifting from 3^k to 3^(k+1) changes the high digit by a unit.
private theorem lift3 (k : ℕ) : ∃ u : ℕ,
    2^(2*3^k) = 1 + 3*3^k*(1+3*u) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+3^k*(1+3*u)^2+(3^k)^2*(1+3*u)^3,?_⟩
    rw [pow_succ,← mul_assoc,pow_mul,hu]
    ring

private theorem many (k t : ℕ) : ∃ v : ℕ,
    2^(2*3^k*t) = 1 + 3*3^k*(t+3*v) := by
  obtain ⟨u,hu⟩ := lift3 k
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+u+3^k*(t+3*v)*(1+3*u),?_⟩
    rw [Nat.mul_succ,pow_add,hv,hu]
    ring

private theorem period (k a t : ℕ) :
    2^(a+2*3^k*t) ≡ 2^a [MOD 3^(k+1)] := by
  obtain ⟨v,hv⟩ := many k t
  rw [pow_add 2 a,hv,pow_succ']
  have small : 1+3*3^k*(t+3*v) ≡ 1 [MOD 3*3^k] := by
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add
  simpa only [mul_one] using small.mul_left (2^a)

private theorem readDigit {a b k : ℕ} (h : a ≡ b [MOD 3^(k+1)]) :
    a/3^k%3 = b/3^k%3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  rw [pow_succ] at h
  exact congrArg (· / 3^k) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da08ab19f6e3bce1d135ce246a56454c87b01c93/reductions/oeis-a004642.R2.H2.R1.lean#L130-L214 (via LTS Wiki)
-- Adapt the search of @LRC07. Start directly at the selected depth-six roots.
-- Three more levels than lowWindow give a factor of 27 in the exponent bound.
set_option maxHeartbeats 3500000 in
private theorem searchSound (D E : ℕ) (cap : D+6+E ≤ 51) (rows : List ℕ) :
    let scan := Nat.rec (motive := fun _ => ℕ → Bool)
      (fun _ => false) (fun _ prev z => Nat.beq (z%3) 0 || prev (z/3))
    let run := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun a m x _ => Nat.ble a 1457 || scan E (x/m))
      (fun _ prev a m x u =>
        let U := u*u*u % 3^51
        Nat.beq (x/m%3) 0 ||
          (prev a (m*3) x U &&
           prev (a+2*m) (m*3) (x*u % 3^51) U &&
           prev (a+4*m) (m*3) (x*u*u % 3^51) U))
    (rows.all (fun r => run D r (3^6) (2^r%3^51) (2^(2*3^6)%3^51)) = true) →
      ∀ n : ℕ, 1457 < n → n < 2*3^(D+6) → n%1458 ∈ rows → ∃ i < 51, 2^n/3^i%3 = 0 := by
  intro scan run result n lo hi mem
  by_contra! none
  have skip (k a b : ℕ) (hk : k < 51) (he : n = a+2*3^k*b) :
      Nat.beq (2^a%3^51 / 3^k%3) 0 = false := by
    have hm : 2^n ≡ 2^a%3^51 [MOD 3^(k+1)] := by
      rw [he]
      apply (period k a b).trans
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : k+1 ≤ 51))).symm
    rw [← readDigit hm]
    exact Bool.eq_false_iff.mpr (fun h => none k hk (Nat.beq_eq.mp h))
  have clearTail (e k : ℕ) (h : k+e ≤ 51) :
      scan e (2^n%3^51/3^k) = false := by
    induction e generalizing k with
    | zero => rfl
    | succ e ih =>
      change (Nat.beq (2^n%3^51/3^k%3) 0 || scan e (2^n%3^51/3^k/3)) = false
      rw [skip k n 0 (by omega) (by simp), Nat.div_div_eq_div_mul,← pow_succ,
        ih (k+1) (by omega)]
      rfl
  have prod3 (a b c : ℕ) :
      (a%3^51 * (b%3^51) * (c%3^51))%3^51 = a*b*c%3^51 := by
    rw [Nat.mul_mod_mod,← Nat.mod_mul_mod (a%3^51*(b%3^51)),
      Nat.mul_mod_mod,Nat.mod_mul_mod a b,Nat.mod_mul_mod]
  have go (d k a b : ℕ) (depth : d+k = D+6) (ht : b < 3^d)
      (he : n = a+2*3^k*b)
      (yes : run d a (3^k) (2^a%3^51) (2^(2*3^k)%3^51) = true) : False := by
    induction d generalizing k a b with
    | zero =>
      have hb : b = 0 := by simpa using ht
      rw [hb,mul_zero,add_zero] at he
      have hk : k = D+6 := by omega
      subst a k
      change (Nat.ble n 1457 || scan E (2^n%3^51/3^(D+6))) = true at yes
      rw [clearTail E (D+6) cap, Bool.or_false, Nat.ble_eq] at yes
      omega
    | succ d ih =>
      let m := 3^k
      let x := 2^a%3^51
      let u := 2^(2*3^k)%3^51
      let U := u*u*u%3^51
      change (Nat.beq (x/m%3) 0 ||
        (run d a (m*3) x U && run d (a+2*m) (m*3) (x*u%3^51) U &&
         run d (a+4*m) (m*3) (x*u*u%3^51) U)) = true at yes
      have eu : U = 2^(2*3^(k+1))%3^51 := by
        unfold U u
        rw [prod3,pow_succ 3 k,← mul_assoc 2 (3^k),pow_mul 2 (2*3^k),pow_succ (2^(2*3^k)) 2, pow_two]
      have e1 : x*u%3^51 = 2^(a+2*m)%3^51 := by
        unfold x u m
        rw [Nat.mul_mod_mod,Nat.mod_mul_mod,pow_add]
      have e2 : x*u*u%3^51 = 2^(a+4*m)%3^51 := by
        unfold x u m
        rw [prod3,← pow_add,← pow_add,show a+2*3^k+2*3^k = a+4*3^k by omega]
      have skip' : Nat.beq (x/m%3) 0 = false := skip k a b (by omega) he
      rw [skip',Bool.false_or,Bool.and_eq_true,Bool.and_eq_true,eu,e1,e2] at yes
      dsimp only [x,m] at yes
      rw [← pow_succ] at yes
      rw [pow_succ] at ht
      have eq : b = 3*(b/3) ∨ b = 1+3*(b/3) ∨ b = 2+3*(b/3) := by omega
      rcases eq with h|h|h
      · exact ih (k+1) a (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.1.1
      · exact ih (k+1) (a+2*3^k) (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.1.2
      · exact ih (k+1) (a+4*3^k) (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.2
  have le : n/1458 < 3^D := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1458)).mpr
    rw [pow_add] at hi
    norm_num at hi
    omega
  exact go D 6 (n%1458) (n/1458) rfl le (by norm_num; omega)
    (List.all_eq_true.mp result _ mem)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 45000000 in
theorem window (n : ℕ) (lo : 1457 < n) (hi : n < 2*3^19)
    (row : n%1458 ∈ [405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753]) : 0 ∈ Nat.digits 3 (2^n) := by
  obtain ⟨i,hi',hz⟩ := searchSound 13 32 (by decide) [405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753] (by decide +kernel) n lo hi row
  apply zeroDigit i (2^n) _ hz
  exact (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hi'.le).trans
    ((by decide : (3:ℕ)^51 ≤ 2^100).trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- If the units digit is two, every nonzero digit propagates a carry
    when the number is doubled, including the most significant digit. -/
lemma carry (m : ℕ) (two : m%3 = 2) (bad : 0 ∉ Nat.digits 3 m)
    (j : ℕ) (hj : 3^j ≤ m) :
    3^(j+1) ≤ m%3^(j+1) + m%3^(j+1) := by
  induction j with
  | zero => norm_num [two]
  | succ j ih =>
    have prev := ih ((Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (Nat.le_succ j)).trans hj)
    have nz : m/3^(j+1)%3 ≠ 0 := fun h => bad (zeroDigit _ m hj h)
    have h := Nat.mod_add_div (m%(3^(j+1)*3)) (3^(j+1))
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at h
    have le := Nat.mul_le_mul_left (3^(j+1)) (show 1 ≤ m/3^(j+1)%3 by omega)
    rw [pow_succ 3 (j+1)]
    omega

lemma wide (m : ℕ) (pos : 0 < m) (two : m%3 = 2) (bad : 0 ∉ Nat.digits 3 m) :
    3^(Nat.log 3 m + 1) ≤ m+m :=
  (carry m two bad _ (Nat.pow_log_le_self 3 pos.ne')).trans
    (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))

/-- The conclusion holds simultaneously for the central coefficient and
    shifts t for which adding t to m causes no wrap of the low digits.
    Borrowing in m-t can only increase the sum of remainders. -/
lemma allCarries (m t : ℕ) (pos : 0 < m) (two : m%3 = 2) (bad : 0 ∉ Nat.digits 3 m)
    (ht : t ≤ m)
    (free : ∀ j : ℕ, 3^j ≤ m → m % 3^(j+1) + t % 3^(j+1) < 3^(j+1)) :
    Nat.log 3 m < (Nat.choose (m+m) (m+t)).factorization 3 := by
  let b := Nat.log 3 (m+m) + 1
  have large := (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : m+m ≠ 0)).mpr
    (wide m pos two bad)
  have size : Nat.log 3 ((m-t)+(m+t)) < b := by
    rw [show (m-t)+(m+t) = m+m by omega]
    exact Nat.lt_succ_self _
  have kum := Nat.factorization_choose' (by decide : Nat.Prime 3) size
  rw [show (m-t)+(m+t) = m+m by omega] at kum
  rw [kum]
  have sub : Finset.Ico 1 (Nat.log 3 m+2) ⊆
      (Finset.Ico 1 b).filter (fun i => 3^i ≤ (m+t)%3^i + (m-t)%3^i) := by
    intro i hi
    obtain ⟨il,iu⟩ := Finset.mem_Ico.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨il,by dsimp [b]; omega⟩, ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj : 3^j ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < 3) pos.ne').mp (by omega)
    have lo := carry m two bad j hj
    have back : m%3^(j+1) ≤ (m-t)%3^(j+1) + t%3^(j+1) := by
      have h := Nat.mod_le ((m-t)%3^(j+1) + t%3^(j+1)) (3^(j+1))
      rwa [← Nat.add_mod, Nat.sub_add_cancel ht] at h
    change 3^(j+1) ≤ (m+t)%3^(j+1) + (m-t)%3^(j+1)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (free j hj)]
    omega
  have h := Finset.card_le_card sub
  rw [Nat.card_Ico] at h
  omega


def H1 : Prop := ∀ n : ℕ, 2*3^19 ≤ n →
    n%1458 ∈ [405, 431, 459, 461, 501, 531, 575, 587] →
    3^(Nat.log 3 (2^n)+1) ≤ 2^n+2^n →
    ∃ t ≤ 2^n, (∀ j : ℕ, 3^j ≤ 2^n → 2^n % 3^(j+1) + t % 3^(j+1) < 3^(j+1)) ∧
      (Nat.choose (2^n+2^n) (2^n+t)).factorization 3 ≤ Nat.log 3 (2^n)

def H2 : Prop := ∀ n : ℕ, 2*3^19 ≤ n →
    n%1458 ∈ [645, 663, 717, 729, 731, 737, 749, 753] →
    3^(Nat.log 3 (2^n)+1) ≤ 2^n+2^n →
    ∃ t ≤ 2^n, (∀ j : ℕ, 3^j ≤ 2^n → 2^n % 3^(j+1) + t % 3^(j+1) < 3^(j+1)) ∧
      (Nat.choose (2^n+2^n) (2^n+t)).factorization 3 ≤ Nat.log 3 (2^n)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H2_R1.H2 := by
  intro left right n lo row
  by_cases hi : n < 2*3^19
  · exact window n lo hi row
  by_contra bad
  have two : 2^n % 3 = 2 := by
    have h : n%1458%2 = 1 := by
      have check : ∀ a ∈ Finset.range 1458, a ∈ [405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753] → a%2 = 1 := by decide +kernel
      exact check _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) row
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 1458)] at h
    have e : (2:ℕ)^n ≡ 2 [MOD 3] := by
      rw [show n = 2*(n/2)+1 by omega, pow_succ, pow_mul]
      simpa using (((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (n/2)).mul_right 2)
    exact e
  have pos : 0 < (2:ℕ)^n := by positivity
  have size := wide (2^n) pos two bad
  change n%1458 ∈ ([405, 431, 459, 461, 501, 531, 575, 587] ++ [645, 663, 717, 729, 731, 737, 749, 753] : List ℕ) at row
  have witness := (List.mem_append.mp row).elim
    (fun h => left n (by omega) h size) (fun h => right n (by omega) h size)
  obtain ⟨t,ht,free,small⟩ := witness
  exact (allCarries (2^n) t pos two bad ht free).not_ge small

end OMA.R_oeis_a004642_R1_H2_R1_H2_R1

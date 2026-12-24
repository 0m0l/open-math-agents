import OMAReductions.R_oeis_a281789_R1

open OMA.S_oeis_a281789

private theorem sum_test {x y n : ℕ} (hit : x^3+y^3+1=n^3) :
    (x+y)*((x+y)^2+3*((x-y)+(y-x))^2)+4 = 4*n^3 := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, ← hit]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, ← hit]
    ring

private theorem diff_test {x y n : ℕ} (lt : y < x) (hit : x^3+1 = y^3+n^3) :
    (x-y)*((x-y)^2+3*(x+y)^2)+4 = 4*n^3 := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [Nat.add_sub_cancel_left]
  nlinarith only [hit]

private theorem unique_r {k r s n : ℕ} (hk : 0 < k)
    (x : k * (k^2+3*r^2)+4 = 4*n^3) (y : k * (k^2+3*s^2)+4 = 4*n^3) :
    r = s := by
  have eq := Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel (x.trans y.symm))
  have ee : r^2=s^2 := by omega
  nlinarith

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_oeis_a281789_R1.H2 := by
  intro u up n check
  let a := n-3*u
  let b := 9*u^3-1
  let c := n+3*u
  let d := 9*u^3+1
  have mono : u ≤ u^3 := by
    simpa using Nat.pow_le_pow_right up (show 1 ≤ 3 by decide)
  have size : 9*u^3 ≤ n := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right up (by decide : 3 ≤ 4))
  have ap : 0 < a := by dsimp [a]; omega
  have bp : 0 < b := by dsimp [b]; omega
  have nt : 1 < n := by omega
  have aa : a+3*u = n := by dsimp [a]; omega
  have bb : b+1 = 9*u^3 := by dsimp [b]; omega
  have cd : d < c := by dsimp [c,d]; omega
  have dp : 0 < d := by dsimp [d]; omega
  have pair : a^3+b^3+1=n^3 := by
    have e : (a:ℤ) = 9*(u:ℤ)^4-3*u := by
      apply eq_sub_of_add_eq
      exact_mod_cast aa
    have f : (b:ℤ) = 9*(u:ℤ)^3-1 := by
      apply eq_sub_of_add_eq
      exact_mod_cast bb
    have t : (a:ℤ)^3+(b:ℤ)^3+1=(9*(u:ℤ)^4)^3 := by rw [e,f]; ring
    exact_mod_cast t
  have second : c^3+1=d^3+n^3 := by dsimp [c,d,n]; ring
  have options (k r : ℕ) (pos : 0 < k) (parity : k%2=r%2)
      (test : k*(k^2+3*r^2)+4=4*n^3) :
      (k=n-1 ∧ r=n+1) ∨ (k=a+b ∧ r=(a-b)+(b-a)) ∨ (k=c-d ∧ r=c+d) := by
    rcases check k r pos parity test with t|t|t
    · have h : k=n-1 := by omega
      subst k
      exact Or.inl ⟨rfl, unique_r pos test (diff_test nt (by simp [add_comm]))⟩
    · have h : k=a+b := by omega
      subst k
      exact Or.inr (Or.inl ⟨rfl, unique_r pos test (sum_test pair)⟩)
    · have h : k=c-d := by dsimp [c,d]; omega
      subst k
      exact Or.inr (Or.inr ⟨rfl, unique_r pos test (diff_test cd second)⟩)
  have npos : 0<n^3 := by positivity
  have sums : {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1^3+p.2^3=n^3-1} =
      {(min a b, max a b)} := by
    ext ⟨x,y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨xp,xy,h⟩
      have t := options (x+y) (x-y+(y-x)) (by omega) (by omega)
        (sum_test (show x^3+y^3+1=n^3 by omega))
      omega
    · rintro ⟨rfl,rfl⟩
      rcases le_total a b with h|h
      · rw [min_eq_left h,max_eq_right h]
        omega
      · rw [min_eq_right h,max_eq_left h]
        omega
  have diffs : {p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1^3=p.2^3+(n^3-1)} =
      {(n,1),(c,d)} := by
    ext ⟨x,y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨yp,yx,h⟩
      have t := options (x-y) (x+y) (by omega) (by omega)
        (diff_test yx (show x^3+1=y^3+n^3 by omega))
      omega
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · norm_num
        omega
      · omega
  have ne : (n,1) ≠ (c,d) := by
    intro he
    have same := congrArg Prod.fst he
    change n=c at same
    dsimp [c] at same
    omega
  unfold IsTerm
  rw [sums,diffs]
  exact ⟨by omega, Set.ncard_singleton _, Set.ncard_pair ne⟩

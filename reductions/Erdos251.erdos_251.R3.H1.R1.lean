import OMAReductions.R_Erdos251_erdos_251_R3

/-!
A single finite continued fraction test per dyad. H1 (open) asks that the
3N-gap binary fraction starting at N avoid small denominators. H2 is proved
below. A missed lag forces a consistent integer carry for 2N doublings,
giving an approximation with denominator 2^h - 1.
-/
namespace OMA.R_Erdos251_erdos_251_R3_H1_R1

def H1 : Prop := ∀ s : ℕ, ∃ j ≥ s,
  let N := 2^j
  ∀ T : ℕ → ℝ, T (4*N) = 0 →
  (∀ i : ℕ, N ≤ i → i < 4*N → T (i+1) = 2*T i -
    ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i : ℕ):ℝ)) →
  ∀ q : ℕ, 0 < q → q ≤ 2^(N/2) → ∀ p : ℤ,
    1 ≤ 3 * (2:ℝ)^(2*N) * |q * T N - p|

def H2 : Prop := ∀ j : ℕ, 8 ≤ j →
  let N := 2^j
  let g (i : ℕ) := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
  2*(6+(((Finset.Ico N (4*N)).sup g).log2+1)) ≤ N

lemma room (j:ℕ) (hj:8≤j) : 8*j+62≤2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

theorem window_size : H2 := by
  intro j hj
  let N := 2^j
  let gap (i : ℕ) := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
  let D := (Finset.Ico N (4*N)).sup gap
  let T := 2*j+12
  have poly : 17*((4*(N:ℝ))+2)^2 ≤ (2:ℝ)^T := by
    dsimp [N,T]; push_cast
    rw [pow_add,Nat.mul_comm 2 j,pow_mul]
    norm_num
    have h : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    nlinarith only [sq_nonneg ((2:ℝ)^j-1),h]
  have Dbound : D≤2^T := by
    apply Finset.sup_le
    intro i hi
    have hi' : i+1 ≤ 4*N := (Finset.mem_Ico.mp hi).2
    apply (Nat.sub_le _ _).trans
    have ub := OMA.R_Erdos251_erdos_251_R3.nth_prime_le (i+1)
    have h : ((i+1:ℕ):ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast hi'
    exact_mod_cast (ub.trans (le_trans (by gcongr) poly))
  have lg : D.log2≤T := by
    by_contra! ht
    by_cases z:D=0
    · simp [z] at ht
    · have p := Nat.log2_self_le z
      have bad := Nat.pow_lt_pow_right (by decide : 1<2) ht
      omega
  have space := room j hj
  change 2*(6+(D.log2+1)) ≤ 2^j
  omega

lemma fold_identity (G : ℕ→ℝ) (g : ℕ→ℕ) (n b : ℕ)
    (st : ∀ i, G (i+1)=2*G i-(g i:ℝ)) :
    (2:ℝ)^b*G n-G (n+b)=((∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i):ℕ):ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have split : (∑ i ∈ Finset.range (b+1), 2^(b+1-1-i)*g (n+i)) =
        2*(∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i))+g (n+b) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [show b+1-1-b=0 by omega, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show b+1-1-i=(b-1-i)+1 by omega,pow_succ]
      ring
    rw [split,←Nat.add_assoc,st,pow_succ]
    push_cast at ih ⊢
    linear_combination 2*ih

lemma construct (g : ℕ → ℕ) (m : ℕ) :
    ∃ T : ℕ → ℝ, T m = 0 ∧ ∀ i, T (i+1)=2*T i-(g i:ℝ) := by
  let x := ((∑ i ∈ Finset.range m, 2^(m-1-i)*g (0+i):ℕ):ℝ) / 2^m
  let T : ℕ → ℝ := Nat.rec x (fun i y => 2*y-(g i:ℝ))
  have st : ∀ i, T (i+1)=2*T i-(g i:ℝ) := fun _ => rfl
  refine ⟨T,?_,st⟩
  have h := fold_identity T g 0 m st
  rw [Nat.zero_add, show T 0 = x from rfl] at h
  unfold x at h
  rw [mul_div_cancel₀ _ (by positivity)] at h
  linarith

lemma bounded (T : ℕ → ℝ) (g : ℕ → ℕ) (N : ℕ)
    (st : ∀ i, T (i+1)=2*T i-(g i:ℝ)) (last : T (4*N)=0)
    (n : ℕ) (lo : N ≤ n) (hi : n ≤ 4*N) :
    0 ≤ T n ∧ T n ≤ ((Finset.Ico N (4*N)).sup g : ℕ) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [last]
  | of_succ i hi ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have c : (g i:ℝ) ≤ ((Finset.Ico N (4*N)).sup g : ℕ) := by
      exact_mod_cast (Finset.le_sup (f := g) (Finset.mem_Ico.mpr
        (show N ≤ i ∧ i < 4*N by omega)))
    constructor <;> linarith [st i, Nat.cast_nonneg (α := ℝ) (g i)]

lemma amplify (x : ℝ) (m : ℕ)
    (near : ∀ k : ℕ, k ≤ m → ∃ z : ℤ, |2^k*x-z| < 1/3) :
    ∃ z : ℤ, 3*2^m*|x-z| < 1 := by
  obtain ⟨z,hz⟩ := near 0 (by omega)
  refine ⟨z,?_⟩
  have run (k : ℕ) (hk : k ≤ m) : |2^k*(x-z)| < 1/3 := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      obtain ⟨p,hp⟩ := near (k+1) hk
      have a := abs_lt.mp (ih (by omega))
      have b := abs_lt.mp hp
      rw [pow_succ] at b
      have small : (-1:ℝ) < ((p-2^(k+1)*z:ℤ):ℝ) ∧
          ((p-2^(k+1)*z:ℤ):ℝ) < 1 := by
        push_cast
        rw [pow_succ]
        constructor <;> linarith
      have e : (-1:ℤ) < p-2^(k+1)*z ∧ p-2^(k+1)*z < 1 := by exact_mod_cast small
      rw [show p = 2^(k+1)*z by omega] at hp
      push_cast at hp
      rwa [mul_sub]
  have a := run m le_rfl
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^m)] at a
  linarith

lemma residue (v Q : ℤ) (pos : 0 < Q)
    (bad : 4*min (v%Q) (Q-v%Q) ≤ Q) :
    ∃ z : ℤ, -(Q:ℝ) ≤ 4*((v:ℝ)-Q*z) ∧ 4*((v:ℝ)-Q*z) ≤ Q := by
  have e := Int.emod_add_mul_ediv v Q
  have a := Int.emod_nonneg v pos.ne'
  have b := Int.emod_lt_of_pos v pos
  suffices ∃ z : ℤ, -Q ≤ 4*(v-Q*z) ∧ 4*(v-Q*z) ≤ Q by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,by exact_mod_cast hz⟩
  by_cases h : v%Q ≤ Q-v%Q
  · rw [min_eq_left h] at bad
    exact ⟨v/Q,by omega⟩
  · rw [min_eq_right (by omega)] at bad
    refine ⟨v/Q+1,?_⟩
    rw [mul_add,mul_one]
    omega

theorem main : H1 → H2 → OMA.R_Erdos251_erdos_251_R3.H1 := by
  intro sep size s
  obtain ⟨j,hj,test⟩ := sep (max s 8)
  refine ⟨j,by omega,?_⟩
  intro N g b Q w h hh lim
  have space : 2*b ≤ N := size j (by omega)
  obtain ⟨T,last,st⟩ := construct g (4*N)
  have check := test T last (fun i _ _ => st i)
  by_contra! miss
  let x := T (N+h)-T N
  have near (k : ℕ) (hk : k ≤ 2*N) : ∃ z : ℤ, |2^k*x-z| < 1/3 := by
    let n := N+k
    have bad := miss n (by omega) (by omega)
    let v : ℤ := (w n:ℤ)-w (n+h)
    have qp : 0 < (Q:ℤ) := by dsimp [Q]; positivity
    obtain ⟨p,hp⟩ := residue v Q qp (le_of_not_gt bad)
    let D := (Finset.Ico N (4*N)).sup g
    have db : D+1 ≤ (2:ℕ)^(D.log2+1) := Nat.lt_log2_self
    have budget : (64:ℝ)*(D+1) ≤ Q := by
      change (64:ℝ)*(D+1) ≤ ((2^(6+(D.log2+1)):ℕ):ℝ)
      rw [pow_add]
      norm_num
      exact_mod_cast db
    have a := bounded T g N st last (n+b) (by omega) (by omega)
    have c := bounded T g N st last (n+h+b) (by omega) (by omega)
    have me (i : ℕ) : (Q:ℝ)*T i-T (i+b)=(w i:ℝ) := by
      simpa [Q,w] using fold_identity T g i b st
    have err : |T (n+h)-T n+p| < 1/3 := by
      dsimp only [v] at hp
      push_cast at hp
      have q : (0:ℝ)<Q := by exact_mod_cast qp
      apply abs_lt.mpr
      constructor <;> apply lt_of_mul_lt_mul_left _ q.le <;>
        linarith only [a.1,a.2,c.1,c.2,budget,hp.1,hp.2,me n,me (n+h)]
    let u (i : ℕ) := ∑ t ∈ Finset.range k, 2^(k-1-t)*g (i+t)
    refine ⟨(u (N+h):ℤ)-u N-p,?_⟩
    have f (i : ℕ) : (2:ℝ)^k*T i-T (i+k)=u i := fold_identity T g i k st
    push_cast
    rw [show 2^k*x-((u (N+h):ℝ)-u N-p) = T (n+h)-T n+p by
          rw [show n+h=N+h+k by omega]
          unfold x n
          linear_combination f (N+h) - f N]
    exact err
  obtain ⟨z,hz⟩ := amplify x (2*N) near
  let u := ∑ t ∈ Finset.range h, 2^(h-1-t)*g (N+t)
  have gt : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) hh.ne'
  have small : 2^h-1 ≤ (2:ℕ)^(N/2) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have lower := check (2^h-1) (by omega) small ((u:ℤ)+z)
  rw [Nat.cast_sub gt.le] at lower
  push_cast at lower
  have f : (2:ℝ)^h*T N-T (N+h)=u := fold_identity T g N h st
  rw [show ((2:ℝ)^h-1)*T N-(u+z)=x-z by unfold x; linear_combination f] at lower
  exact (not_lt_of_ge lower) hz

end OMA.R_Erdos251_erdos_251_R3_H1_R1

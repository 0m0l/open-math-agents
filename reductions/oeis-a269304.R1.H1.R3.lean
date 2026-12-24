import OMAReductions.R_oeis_a269304_R1
import Mathlib

/-! Escape from 5 modulo 6 reduces to two kinds of local minima of the
largest prime factor. Arbitrary finite initial segments can be discarded.
A nondecreasing tail is excluded by a power bound across constant runs. -/
namespace OMA.R_oeis_a269304_R1_H1_R3
open OMA.S_oeis_a269304

/-- Strict rebound after a fall, with four consecutive terms still in class 5. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ x y z : ℕ, N < x → y = step x → z = step y →
    x % 6 = 5 → y % 6 = 5 → z % 6 = 5 → step z % 6 = 5 →
    let p := max 1 (x.primeFactors.sup id)
    let q := max 1 (y.primeFactors.sup id)
    let r := max 1 (z.primeFactors.sup id)
    q < p → (q < r) → ∃ j : ℕ, step^[j] x % 6 ≠ 5

/-- Repeated minimum after a fall, with four consecutive terms still in class 5. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ x y z : ℕ, N < x → y = step x → z = step y →
    x % 6 = 5 → y % 6 = 5 → z % 6 = 5 → step z % 6 = 5 →
    let p := max 1 (x.primeFactors.sup id)
    let q := max 1 (y.primeFactors.sup id)
    let r := max 1 (z.primeFactors.sup id)
    q < p → (q = r ∧ q ∣ y / q + 1) → ∃ j : ℕ, step^[j] x % 6 ≠ 5

lemma blockBound {p q a b r t c : ℕ} (hp : 1 < p) (jump : p+6 ≤ q)
    (pa : 0 < a) (a0 : a = p^r*t) (b0 : b < (p+1)^r*t)
    (cap : a < p^(c+1)) :
    b < q^(c+1) ∧ b^2 * p^c ≤ a^2 * q^c ∧ (c = 0 → b < a) := by
  have ht : 0 < t := by by_contra! h; rw [show t = 0 by omega,mul_zero] at a0; omega
  have rc : r ≤ c := by
    have le : p^r ≤ a := a0.symm ▸ Nat.le_mul_of_pos_right (p^r) ht
    have := (Nat.pow_lt_pow_iff_right hp).mp (le.trans_lt cap)
    omega
  have pr : 0 < p^r := by positivity
  have cr : p^(c+1) = p^r * p^(c+1-r) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ c+1)]
  have tl : t < p^(c+1-r) := by
    rw [a0,cr] at cap
    exact Nat.lt_of_mul_lt_mul_left cap
  refine ⟨?_,?_,?_⟩
  · apply b0.trans_le
    calc
      _ ≤ q^r * q^(c+1-r) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (tl.le.trans (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ c+1)]
  · have key : (p+1)^2 ≤ p*q := by nlinarith
    have bound := Nat.pow_le_pow_left key r
    have tail := Nat.pow_le_pow_left (show p ≤ q by omega) (c-r)
    have pc : p^c = p^r * p^(c-r) := by rw [← pow_add,Nat.add_sub_of_le rc]
    have qc : q^c = q^r * q^(c-r) := by rw [← pow_add,Nat.add_sub_of_le rc]
    calc
      b^2 * p^c ≤ ((p+1)^r*t)^2 * p^c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b0.le _)
      _ = ((p+1)^2)^r * p^(c-r) * (t^2 * p^r) := by rw [pc, ← pow_mul (p+1) 2 r, Nat.mul_comm 2 r, pow_mul]; ring
      _ ≤ (p*q)^r * q^(c-r) * (t^2 * p^r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul bound tail)
      _ = a^2*q^c := by rw [a0,qc]; ring
  · intro h
    rw [show r = 0 by omega] at a0 b0
    simpa [a0] using b0

lemma valley (P W : ℕ → ℕ) (hp : ∀ i, 1 < P i) (hr : ∀ i, P i % 6 = 1)
    (hw : ∀ i, 0 < W i)
    (eq : ∀ i, P (i+1) = P i → P i * W (i+1) = (P i+1)*W i)
    (drop : ∀ i, P i < P (i+1) → W (i+1) < W i) :
    ∃ i, P (i+1) < P i ∧ P (i+1) ≤ P (i+2) := by
  classical
  by_cases fall : ∃ b, ∃ i, P (i+1) = b ∧ P (i+1) < P i
  · obtain ⟨i,e,d⟩ := Nat.find_spec fall
    refine ⟨i,d,?_⟩
    by_contra! h
    exact Nat.find_min fall (h.trans_eq e) ⟨i+1,rfl,h⟩
  exfalso
  have mono : Monotone P := monotone_nat_of_le_succ (fun i =>
    Nat.le_of_not_gt (fun h => fall ⟨_,i,rfl,h⟩))
  have run (s r : ℕ) (same : ∀ i ≤ r, P (s+i) = P s) :
      P s ^ r ∣ W s ∧ P s ^ r * W (s+r) = (P s+1)^r * W s := by
    have e : P s ^ r * W (s+r) = (P s+1)^r * W s := by
      induction r with
      | zero => simp
      | succ r ih =>
        have prev := same r (by omega)
        have last : P (s+r+1) = P s := same (r+1) le_rfl
        have h := eq (s+r) (last.trans prev.symm)
        rw [prev] at h
        calc
          _ = P s ^ r * (P s * W (s+r+1)) := by rw [pow_succ, mul_assoc, Nat.add_assoc]
          _ = (P s+1) * (P s ^ r * W (s+r)) := by rw [h]; ring
          _ = _ := by rw [ih (fun i hi => same i (by omega))]; ring
    have cp : Nat.Coprime (P s) (P s+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact ⟨(cp.pow r r).dvd_of_dvd_mul_left ⟨_,e.symm⟩,e⟩
  have nextBlock (s : ℕ) : ∃ y r t, P s + 6 ≤ P y ∧
      W s = P s^r*t ∧ W y < (P s+1)^r*t := by
    have ex : ∃ i, P s < P (s+i) := by
      by_contra! h
      have dv := (run s (W s) (fun i _ => le_antisymm (h i) (mono (by omega)))).1
      exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hp s) _)).not_ge
        (Nat.le_of_dvd (hw s) dv)
    have pos : 0 < Nat.find ex := Nat.pos_of_ne_zero (by
      intro h
      have e := Nat.find_spec ex
      simp [h] at e)
    let r := Nat.find ex - 1
    have same (i : ℕ) (hi : i ≤ r) : P (s+i) = P s :=
      le_antisymm (Nat.le_of_not_gt (Nat.find_min ex (show i < Nat.find ex by omega)))
        (mono (by omega))
    obtain ⟨⟨t,ht⟩,e⟩ := run s r same
    have jump : P s < P (s+r+1) := by
      rw [Nat.add_assoc,show r+1 = Nat.find ex by omega]
      exact Nat.find_spec ex
    have d := drop (s+r) ((same r le_rfl).trans_lt jump)
    have val : W (s+r) = (P s+1)^r*t := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (show 0 < P s by have := hp s; omega) r)
      rw [e,ht]
      ring
    exact ⟨s+r+1,r,t,by have := hr s; have := hr (s+r+1); omega,ht,d.trans_eq val⟩
  have blocks (n c : ℕ) (cap : W n < P n^(c+1))
      (N : ℕ) : ∃ z, N ≤ P z ∧ W z < P z^(c+1) ∧
      W z ^ 2 ≤ W n ^ 2 * P z ^ c ∧ (c = 0 → W z + N ≤ W n) := by
    induction N with
    | zero =>
      exact ⟨n,Nat.zero_le _,cap,Nat.le_mul_of_pos_right _ (pow_pos (by have := hp n; omega) _),
        fun _ => le_rfl⟩
    | succ N ih =>
      obtain ⟨x,le,cx,bx,dx⟩ := ih
      obtain ⟨y,r,t,jump,a,b⟩ := nextBlock x
      obtain ⟨cy,by',dy⟩ := blockBound (hp x) jump (hw _) a b cx
      refine ⟨y,by omega,cy,?_,fun e => by have := dx e; have := dy e; omega⟩
      apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < P x by have := hp x; omega) c)
      exact by'.trans ((Nat.mul_le_mul_right _ bx).trans (by rw [mul_right_comm]))

  let n := 0
  have finite : ∃ c : ℕ, ∃ a : ℕ, W a < P a^(c+1) := by
    refine ⟨W n,n,?_⟩
    exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left (hp n) _).trans
      (Nat.pow_le_pow_right (by have := hp n; omega) (Nat.le_succ _)))
  let c := Nat.find finite
  obtain ⟨a,cap⟩ := Nat.find_spec finite
  change W a < P a^(c+1) at cap
  obtain ⟨z,le,_,bound,desc⟩ := blocks a c cap (W a^2+W a+1)
  have cp : 0 < c := by
    by_contra! e
    have := desc (by omega)
    omega
  have large : W a^2 < P z^c := by
    have : P z^1 ≤ P z^c := Nat.pow_le_pow_right (by have := hp z; omega) cp
    rw [pow_one] at this
    omega
  have lt : W z < P z^c := by
    have := Nat.mul_lt_mul_of_pos_right large (show 0 < P z^c by omega)
    rw [← sq] at this
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (bound.trans_lt this)
  apply Nat.find_min finite (show c-1 < c by omega)
  exact ⟨z,by rwa [Nat.sub_add_cancel cp]⟩

lemma data {x : ℕ} (a : x % 6 = 5) (b : step x % 6 = 5) :
    let p := max 1 (x.primeFactors.sup id)
    let k := x / p
    1 < p ∧ p % 6 = 1 ∧ k % 6 = 5 ∧ p*k = x := by
  obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup x.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega : 1 < x)) id
  change x.primeFactors.sup id = p at e
  have pp := Nat.prime_of_mem_primeFactors hp
  unfold step at b
  rw [e,max_eq_right pp.one_le] at b ⊢
  have k : x / p % 6 = 5 := by omega
  have pr := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have m := congrArg (· % 6) pr
  rw [Nat.mul_mod,k] at m
  exact ⟨pp.one_lt,by omega,k,pr⟩

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ n hn
  by_contra no
  have stay (i : ℕ) : step^[i] n % 6 = 5 := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have odd := OMA.R_oeis_a269304_R1.odd_next (show 2 < step^[i] n by omega)
      have up : step^[i] n < step (step^[i] n) := Nat.lt_succ_of_le (Nat.le_add_right _ _)
      by_contra h
      apply no
      refine ⟨i+1,?_⟩
      rw [Function.iterate_succ_apply']
      dsimp only
      omega
  have size (i : ℕ) : i ≤ step^[i] n := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_succ (ih.trans (Nat.le_add_right _ _))
  let X (i : ℕ) := step^[A+B+1+i] n
  let P (i : ℕ) := max 1 ((X i).primeFactors.sup id)
  let K (i : ℕ) := X i / P i
  let W (i : ℕ) := K i + 1
  have f (i : ℕ) : X (i+1) = step (X i) := Function.iterate_succ_apply' step _ n
  have s (i : ℕ) : X i % 6 = 5 := stay _
  have t (i : ℕ) : step (X i) % 6 = 5 := by rw [← f]; exact s _
  have facts (i : ℕ) : 1 < P i ∧ P i % 6 = 1 ∧ K i % 6 = 5 ∧ P i*K i = X i :=
    data (s i) (t i)
  have rel (i : ℕ) : P (i+1)*K (i+1) = (P i+1)*K i+1 := by
    rw [(facts (i+1)).2.2.2,f,add_mul,one_mul,(facts i).2.2.2]
    rfl
  have eq (i : ℕ) (e : P (i+1) = P i) : P i * W (i+1) = (P i+1)*W i := by
    have r := rel i
    rw [e] at r
    unfold W
    nlinarith only [r]
  have drop (i : ℕ) (e : P i < P (i+1)) : W (i+1) < W i := by
    have a := (facts i).2.1
    have b := (facts (i+1)).2.1
    have k := (facts i).2.2.1
    unfold W
    by_contra! h
    have l := Nat.mul_le_mul (show P i+2 ≤ P (i+1) by omega)
      (show K i ≤ K (i+1) by omega)
    rw [rel,add_mul,add_mul] at l
    omega
  obtain ⟨i,d,u⟩ := valley P W (fun j => (facts j).1) (fun j => (facts j).2.1)
    (fun _ => Nat.succ_pos _) eq drop
  have big : A+B+1+i ≤ X i := size _
  have exit5 : ∃ j : ℕ, step^[j] (X i) % 6 ≠ 5 := by
    rcases u.eq_or_lt with e|e
    · have dv : P (i+1) ∣ W (i+1) := by
        have cp : Nat.Coprime (P (i+1)) (P (i+1)+1) :=
          Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        exact cp.dvd_of_dvd_mul_left ⟨_,(eq (i+1) e.symm).symm⟩
      exact hB _ _ _ (by show B < X i; omega) (f i) (f (i+1))
        (s i) (s _) (s _) (t _) d ⟨e,dv⟩
    · exact hA _ _ _ (by show A < X i; omega) (f i) (f (i+1))
        (s i) (s _) (s _) (t _) d e
  obtain ⟨j,hj⟩ := exit5
  unfold X at hj
  rw [← Function.iterate_add_apply] at hj
  exact hj (stay _)

end OMA.R_oeis_a269304_R1_H1_R3

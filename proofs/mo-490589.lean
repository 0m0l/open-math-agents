import OMAStatements.S_mo_490589
import Mathlib

open OMA.S_mo_490589 Finsupp Finset
namespace HallProof
noncomputable section
variable {K : Type} [Field K] {v : K}

lemma above (q : K) (n k : ℕ) (h : n < k) : qBinom q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [qBinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [qBinom, ih _ (by omega), ih k (by omega), mul_zero, zero_add]

lemma diag (q : K) (n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qBinom, above q n (n+1) (by omega), ih, mul_zero, zero_add]

lemma fac (q : K) (n k : ℕ) (h : k ≤ n) :
    qBinom q n k * qFact q k * qFact q (n-k) = qFact q n := by
  induction n generalizing k with
  | zero =>
            obtain rfl : k = 0 := by omega
            simp [qBinom, qFact]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom, qFact]
    | succ k =>
      by_cases e : k = n
      · subst k; rw [diag, Nat.sub_self, show qFact q 0 = 1 from rfl, one_mul, mul_one]
      have h₁ := ih (k+1) (by omega)
      have h₂ := ih k (by omega)
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
      have eq : qInt q (n+1) = qInt q (k+1) + q^(k+1) * qInt q (d+1) := by
        unfold qInt
        rw [show n+1 = k+1+(d+1) by omega, sum_range_add, Finset.mul_sum]
        simp [pow_add]
      rw [show n-(k+1) = d by omega] at h₁
      rw [show n-k = d+1 by omega] at h₂
      rw [qBinom, show n+1-(k+1) = d+1 by omega,
        show qFact q (n+1) = _ from qFact.eq_2 q n, eq]
      rw [qFact.eq_2 q k] at h₁ ⊢
      rw [qFact.eq_2 q d] at h₂ ⊢
      linear_combination q^(k+1) * qInt q (d+1) * h₁ + qInt q (k+1) * h₂

lemma nz (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) (n : ℕ) : qFact (v^2) n ≠ 0 := by
  induction n with
  | zero => simp [qFact]
  | succ n ih =>
    rw [qFact]
    refine mul_ne_zero ih fun h => hv (2*(n+1)) (by omega) ?_
    rw [pow_mul, ← sub_eq_zero, ← geom_sum_mul,
      show ∑ i ∈ range (n+1), (v^2)^i = 0 from h, zero_mul]

variable {I : Type} [AddMonoid I]
def M (w : I → I → K) (x y : I →₀ K) :=
  x.sum fun i a => y.sum fun j b => single (i+j) (w i j * a * b)

variable (w : I → I → K) (x y z : I →₀ K)
lemma ml : M w (x+y) z = M w x z + M w y z := by
  unfold M
  apply sum_add_index' <;> intros <;> simp [mul_add, add_mul, single_add, Finsupp.sum_add]

lemma mr : M w x (y+z) = M w x y + M w x z := by
  unfold M
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intros
  apply sum_add_index' <;> intros <;> simp [mul_add, single_add]

lemma mz : M w 0 x = 0 := by simp [M]

lemma zm : M w x 0 = 0 := by simp [M]

lemma ms (i j : I) (a b : K) :
    M w (single i a) (single j b) = single (i+j) (w i j * a * b) := by
  unfold M
  rw [sum_single_index, sum_single_index] <;> simp

lemma assocM (hw : ∀ i j k, w (i+j) k * w i j = w i (j+k) * w j k) :
    M w (M w x y) z = M w x (M w y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mz]
  | add _ _ h g => rw [ml, ml, ml, h, g]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [zm, mz]
    | add _ _ h g => rw [mr, ml, ml, mr, h, g]
    | single j b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [zm]
      | add _ _ h g => rw [mr, mr, mr, h, g]
      | single k c =>
        simp only [ms, add_assoc]
        congr 1
        linear_combination a*b*c * hw i j k

lemma unitM (hw : ∀ i, w 0 i = 1 ∧ w i 0 = 1) :
    M w (single 0 1) x = x ∧ M w x (single 0 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mz, zm]
  | add _ _ h g => simp [ml, mr, h, g]
  | single i a => simp [ms, (hw i).1, (hw i).2]

abbrev P := ℤ × ℕ
abbrev T := P × P

def U (v : K) (i j : P) := v ^ (-(2 * j.1 * (i.2 : ℤ)))
def O (v : K) (i j : P) := v ^ (-((i.2 : ℤ) * j.1))
def W (v : K) (i j : T) := v ^ (-((i.1.2 : ℤ) * j.1.1) - (i.2.2 : ℤ) * j.2.1)

lemma wa (h : v ≠ 0) (i j k : T) : W v (i+j) k * W v i j = W v i (j+k) * W v j k := by
  simp only [W, Prod.fst_add, Prod.snd_add, Nat.cast_add, ← zpow_add₀ h]
  congr 1
  ring

lemma msum {A : Type} (s : Finset A) (f : A → I →₀ K) :
    M w (∑ i ∈ s, f i) x = ∑ i ∈ s, M w (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mz]
  | insert a s h ih => rw [sum_insert h, sum_insert h, ml, ih]

def D (v : K) (s : ℤ) (n : ℕ) (c : K) (k : ℕ) : T →₀ K :=
  single ((s + (k : ℤ), n-k), (s - ((n-k : ℕ) : ℤ), k))
    (qBinom (v^2) n k * v ^ (-((k : ℤ) * ((n-k : ℕ) : ℤ))) * c)

lemma ds (v : K) (s : ℤ) (n : ℕ) (c : K) :
    obComul v (single (s,n) c) = ∑ k ∈ range (n+1), D v s n c k := by
  unfold obComul
  rw [sum_single_index] <;> simp [D]

lemma da (v : K) (f g : P →₀ K) : obComul v (f+g) = obComul v f + obComul v g := by
  unfold obComul
  apply sum_add_index' <;> intros <;> simp [mul_add, single_add, sum_add_distrib]

lemma dz (v : K) : obComul v 0 = 0 := by simp [obComul]

def B (v : K) := obComul v (single (0,1) 1)

lemma be (v : K) : B v = single ((0,1),(-1,0)) 1 + single ((1,0),(0,1)) 1 := by
  rw [B, ds, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  simp only [D, qBinom, mul_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.sub_self,
    Nat.sub_zero, zero_mul, neg_zero, zpow_zero, mul_one, sub_zero, zero_sub]

lemma tri (m n : ℕ) :
    (((m+n)*((m+n)-1)/2 : ℕ) : ℤ) =
    ((m*(m-1)/2 : ℕ) : ℤ) + ((n*(n-1)/2 : ℕ) : ℤ) + (m:ℤ)*n := by
  have aux (a : ℕ) : 2 * (a*(a-1)/2) + a = a*a := by
    have e : 2 ∣ a*(a-1) := (Nat.even_mul_pred_self a).two_dvd
    rw [Nat.mul_div_cancel' e]
    cases a <;> simp <;> ring
  exact_mod_cast (show (m+n)*((m+n)-1)/2 = m*(m-1)/2 + n*(n-1)/2 + m*n by
    nlinarith [aux m, aux n, aux (m+n)])

lemma stepD (h : v ≠ 0) (s : ℤ) (n : ℕ) (c : K) :
    obComul v (single (s,n+1) c) = M (W v) (obComul v (single (s,n) c)) (B v) := by
  let L : T →₀ K := single ((0,1),(-1,0)) 1
  let R : T →₀ K := single ((1,0),(0,1)) 1
  rw [ds, ds, be, mr, msum]
  -- split the two sums at opposite ends
  change _ = _ + M (W v) _ R
  rw [msum, sum_range_succ' (D v s (n+1) c), sum_range_succ' (fun k => M (W v) (D v s n c k) L),
      sum_range_succ (fun k => M (W v) (D v s n c k) R)]
  have first : D v s (n+1) c 0 = M (W v) (D v s n c 0) L := by
    have q0 : qBinom (v^2) n 0 = 1 := by cases n <;> rfl
    simp [L, D, ms, W, q0, qBinom]
    <;> congr 3 <;> ring
  have last : D v s (n+1) c (n+1) = M (W v) (D v s n c n) R := by
    simp [R, D, ms, W, diag, add_assoc]
  rw [sum_range_succ (fun k => D v s (n+1) c (k+1)), last, first]
  suffices eq : (∑ k ∈ range n, D v s (n+1) c (k+1)) =
      ∑ k ∈ range n, (M (W v) (D v s n c (k+1)) L + M (W v) (D v s n c k) R) by
    rw [eq, sum_add_distrib]
    abel
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simp only [L, R, D, ms, W, Prod.mk_add_mk, Nat.succ_sub_succ_eq_sub,
    show n-k = n-(k+1)+1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    add_zero, mul_zero, zero_mul, mul_neg, mul_one, sub_neg_eq_add, sub_zero,
    neg_zero, zero_sub, qBinom]
  rw [add_assoc s (k:ℤ), show s-((n-(k+1):ℕ):ℤ) + -1 = s-(((n-(k+1):ℕ):ℤ)+1) by ring, ← single_add]
  congr 1
  have p := show (v^2)^(k+1) = v^((2:ℤ)*(k+1:ℕ)) by
    rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
  rw [p, add_mul, add_mul]
  congr 1
  · have aux (a b d e : ℤ) (x : K) (he : a+b = d+e) :
        v^a*x*v^b*c = v^d*(x*v^e*c) := by
      calc
        _ = (v^a*v^b)*x*c := by ring
        _ = (v^d*v^e)*x*c := by rw [← zpow_add₀ h, ← zpow_add₀ h, he]
        _ = _ := by ring
    apply aux
    push_cast
    ring
  · rw [← mul_assoc, ← mul_assoc, mul_right_comm (v ^ _) (qBinom _ _ _), ← zpow_add₀ h]
    ring_nf

lemma compat (h : v ≠ 0) (f g : P →₀ K) :
    obComul v (M (O v) f g) = M (W v) (obComul v f) (obComul v g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mz, dz]
  | add _ _ p q => rw [ml, da, da, ml, p, q]
  | single i a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [zm, dz]
    | add _ _ p q => rw [mr, da, da, mr, p, q]
    | single j b =>
      obtain ⟨s,m⟩ := i
      obtain ⟨t,n⟩ := j
      simp only [ms, O, Prod.mk_add_mk]
      induction n with
      | succ n ih =>
        rw [← add_assoc, stepD h, ih, stepD h t, assocM _ _ _ _ (wa h)]
      | zero =>
        rw [add_zero, ds, ds, ds, sum_range_one, msum]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ m := by simpa using hk
        simp only [D, ms, W, qBinom, Prod.mk_add_mk, Nat.cast_zero, add_zero, Nat.sub_zero, sub_zero,
          zero_mul, neg_zero, zpow_zero, one_mul]
        rw [show s+t+(k:ℤ) = s+k+t by ring, show s+t-((m-k:ℕ):ℤ) = s-((m-k:ℕ):ℤ)+t by ring,
          show -(((m-k:ℕ):ℤ)*t) - (k:ℤ)*t = -((m:ℤ)*t) by rw [Nat.cast_sub hk']; ring]
        congr 1
        ring

lemma pa (v : K) (x y z : P →₀ K) :
    hopfPair v (x+y) z = hopfPair v x z + hopfPair v y z := by
  unfold hopfPair
  apply sum_add_index'
  · intros; simp
  · intros
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intros
    split <;> simp [add_mul]

lemma ps (v : K) (i j : P) (a b : K) :
    hopfPair v (single i a) (single j b) =
    if i.2 = j.2 then a*b*v^(i.1*j.1+i.1*(j.2:ℤ)+j.1*(j.2:ℤ)-((j.2*(j.2-1)/2:ℕ):ℤ)) *
      qFact (v^2) j.2 else 0 := by
  unfold hopfPair
  rw [sum_single_index, sum_single_index] <;> simp

lemma sym (v : K) (x y : P →₀ K) : hopfPair v x y = hopfPair v y x := by
  unfold hopfPair
  rw [Finsupp.sum_comm]
  apply Finsupp.sum_congr
  intro i _
  apply Finsupp.sum_congr
  intro j _
  by_cases e : j.2 = i.2
  · simp only [e, if_true]
    ring_nf
  · simp [e, Ne.symm e]

lemma ap (v : K) (x y z : P →₀ K) :
    hopfPair v x (y+z) = hopfPair v x y + hopfPair v x z := by
  rw [sym, pa, sym v y, sym v z]

lemma pz (v : K) (x : P →₀ K) : hopfPair v 0 x = 0 := by simp [hopfPair]

lemma zp (v : K) (x : P →₀ K) : hopfPair v x 0 = 0 := by rw [sym, pz]

lemma ua (v : K) (f g : P →₀ K) : ubComul v (f+g) = ubComul v f + ubComul v g := by
  unfold ubComul
  apply sum_add_index' <;> intros <;> simp [mul_add, single_add, sum_add_distrib]

lemma uz (v : K) : ubComul v 0 = 0 := by simp [ubComul]

def H (v : K) (x y : P →₀ K) (z : T →₀ K) :=
  z.sum fun p c => c * hopfPair v (single p.1 1) x * hopfPair v (single p.2 1) y

lemma extPair (w : P → P → K) (C : (P →₀ K) → T →₀ K)
    (ca : ∀ x y, C (x+y) = C x + C y) (cz : C 0 = 0)
    (base : ∀ (r s t : ℤ) (l m n : ℕ) (a b c : K),
      hopfPair v (single (r,l) a) (M w (single (s,m) b) (single (t,n) c)) =
        H v (single (s,m) b) (single (t,n) c) (C (single (r,l) a)))
    (x y z : P →₀ K) : hopfPair v x (M w y z) = H v y z (C x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [pz, H, cz]
  | add _ _ p q =>
    rw [pa, p, q, ca]
    unfold H
    symm
    apply sum_add_index' <;> intros <;> simp [add_mul]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [mz, zp, H]
    | add _ _ p q => rw [ml, ap, p, q]; simp only [H, ap, mul_add, add_mul, Finsupp.sum_add]
    | single j b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [zm, zp, H]
      | add _ _ p q => rw [mr, ap, p, q]; simp only [H, ap, mul_add, Finsupp.sum_add]
      | single k c => exact base i.1 j.1 k.1 i.2 j.2 k.2 a b c

lemma HS (v : K) (x y : P →₀ K) (l : ℕ) (p : ℕ → T) (d : ℕ → K) :
    H v x y (∑ k ∈ range (l+1), single (p k) (d k)) =
    ∑ k ∈ range (l+1), d k * hopfPair v (single (p k).1 1) x *
      hopfPair v (single (p k).2 1) y := by
  unfold H
  rw [← sum_finsetSum_index]
  · apply Finset.sum_congr rfl
    intros
    rw [sum_single_index]
    simp
  all_goals intros; simp [add_mul]

lemma coeff (h : v ≠ 0) (m n : ℕ) (a b c : K) (i j k l r : ℤ)
    (e : i+j = k+l+r) :
    a * (v^i*b*c) * v^j * qFact (v^2) (m+n) =
    qBinom (v^2) (m+n) n * v^k * a * (1*b*v^l*qFact (v^2) m) *
      (1*c*v^r*qFact (v^2) n) := by
  have f := fac (v^2) (m+n) n (by omega)
  rw [Nat.add_sub_cancel] at f
  calc
    _ = a*b*c*(v^i*v^j)*qFact (v^2) (m+n) := by ring
    _ = a*b*c*(v^k*v^l*v^r)*(qBinom (v^2) (m+n) n*qFact (v^2) n*qFact (v^2) m) := by
      rw [← zpow_add₀ h, ← zpow_add₀ h, ← zpow_add₀ h, e, f]
    _ = _ := by ring

lemma pairO (h : v ≠ 0) (x y z : P →₀ K) :
    hopfPair v x (M (O v) y z) = H v y z (ubComul v x) := by
  apply extPair _ _ (ua v) (uz v) _ x y z
  intro r s t l m n a b c
  rw [ms, ps, ubComul, sum_single_index]
  · simp only [Prod.mk_add_mk, O]
    rw [HS]
    simp only [ps]
    by_cases e : l = m+n
    · subst l
      rw [if_pos rfl, Finset.sum_eq_single n]
      · simp only [Nat.add_sub_cancel, if_true]
        apply coeff h
        rw [tri]
        push_cast
        ring
      · intro k _ hk
        simp [hk]
      · simp
    · rw [if_neg e]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have := mem_range.mp hk
      by_cases ek : k = n
      · subst k
        simp [show l-n ≠ m by omega]
      · simp [ek]
  · simp

lemma pairU (h : v ≠ 0) (x y z : P →₀ K) :
    hopfPair v x (M (U v) y z) = H v y z (obComul v x) := by
  apply extPair _ _ (da v) (dz v) _ x y z
  intro r s t l m n a b c
  rw [ms, ps, obComul, sum_single_index]
  · simp only [Prod.mk_add_mk, U]
    rw [HS]
    simp only [ps]
    by_cases e : l = m+n
    · subst l
      rw [if_pos rfl, Finset.sum_eq_single n]
      · simp only [Nat.add_sub_cancel, if_true]
        apply coeff h
        rw [tri]
        push_cast
        ring
      · intro k _ hk
        simp [hk]
      · simp
    · rw [if_neg e]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have := mem_range.mp hk
      by_cases ek : k = n
      · subst k
        simp [show l-n ≠ m by omega]
      · simp [ek]
  · simp

lemma inj (h : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    Function.Injective (fun i : ℤ => v^i) := by
  have aux (i j : ℤ) (lt : i < j) (eq : v^i = v^j) : False := by
    apply hv (j-i).toNat (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ h, eq,
      div_self (zpow_ne_zero _ h)]
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (aux i j l e).elim
  · exact l
  · exact (aux j i l e.symm).elim

lemma expInd (S : Finset P) (u d : P → K) (hu : Set.InjOn u S)
    (hd : ∀ k : ℕ, ∑ i ∈ S, d i * u i ^ k = 0) :
    ∀ i ∈ S, d i = 0 := by
  induction S using Finset.induction_on generalizing d with
  | empty => simp
  | insert p S hp ih =>
    have aux : ∀ i ∈ S, d i * (u i - u p) = 0 := by
      apply ih (fun i => d i * (u i - u p)) (hu.mono (by intro i hi; exact mem_insert_of_mem hi))
      intro k
      have e := hd (k+1)
      have f := hd k
      rw [sum_insert hp, pow_succ] at e
      rw [sum_insert hp] at f
      calc
        _ = (∑ i ∈ S, d i * u i ^ (k+1)) - (∑ i ∈ S, d i * u i ^ k)*u p := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intros; rw [pow_succ]; ring
        _ = 0 := by linear_combination e - u p * f
    have ds : ∀ i ∈ S, d i = 0 := by
      intro i hi
      apply (mul_eq_zero.mp (aux i hi)).resolve_right
      intro e
      have eq := hu (show i ∈ insert p S from mem_insert_of_mem hi)
        (show p ∈ insert p S from mem_insert_self _ _) (sub_eq_zero.mp e)
      exact hp (eq ▸ hi)
    intro i hi
    rcases mem_insert.mp hi with rfl|hs
    · have e := hd 0
      simpa [sum_insert hp, Finset.sum_eq_zero ds] using e
    · exact ds i hs

lemma nd (h : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1)
    (x : P →₀ K) (hx : ∀ y, hopfPair v x y = 0) : x = 0 := by
  ext ⟨r,n⟩
  by_contra hn
  let S := x.support.filter fun p => p.2 = n
  let u := fun p : P => v ^ (p.1 + (n:ℤ))
  let d := fun p : P => x p * v ^ (p.1*(n:ℤ)-((n*(n-1)/2:ℕ):ℤ)) * qFact (v^2) n
  have hu : Set.InjOn u S := by
    intro i hi j hj e
    exact Prod.ext (add_right_cancel (inj h hv e))
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hd (k : ℕ) : ∑ i ∈ S, d i * u i ^ k = 0 := by
    rw [← hx (single ((k:ℤ),n) 1)]
    unfold hopfPair Finsupp.sum
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton, single_eq_same]
    split
    · unfold d u
      rw [← zpow_natCast (v ^ _), ← zpow_mul]
      rw [show i.1*(k:ℤ)+i.1*(n:ℤ)+(k:ℤ)*n-((n*(n-1)/2:ℕ):ℤ) =
        (i.1*(n:ℤ)-((n*(n-1)/2:ℕ):ℤ)) + (i.1+n)*(k:ℤ) by ring, zpow_add₀ h]
      ring
    · rfl
  have hi : (r,n) ∈ S := mem_filter.mpr ⟨mem_support_iff.mpr hn, rfl⟩
  exact mul_ne_zero (mul_ne_zero (show x (r,n) ≠ 0 from hn) (zpow_ne_zero _ h))
    (nz hv n) (expInd S u d hu hd _ hi)

def scale (d : ℕ → K) (f : ℕ →₀ K) : ℕ →₀ K :=
  Finsupp.onFinset f.support (fun i => d i * f i)
    (by intro i hi; exact mem_support_iff.mpr fun e => hi (by rw [e, mul_zero]))

lemma sc (d : ℕ → K) (f : ℕ →₀ K) (n : ℕ) : scale d f n = d n * f n := rfl

def phi (d : ℕ → K) (hd : ∀ i, d i ≠ 0) : (ℕ →₀ K) ≃ (ℕ →₀ K) where
  toFun := scale d
  invFun := scale (fun i => (d i)⁻¹)
  left_inv f := by ext i; simp [sc, ← mul_assoc, hd]
  right_inv f := by ext i; simp [sc, ← mul_assoc, hd]

lemma ph (d : ℕ → K) (hd : ∀ i, d i ≠ 0) (n : ℕ) :
    phi d hd (single n 1) = single n (d n) := by
  ext i
  change d i * single n (1:K) i = _
  by_cases e : n = i <;> simp [single_apply, e]

def A (q : K) (i j : ℕ) := qBinom q (i+j) i

lemma af (q : K) (i j : ℕ) : A q i j * qFact q i * qFact q j = qFact q (i+j) := by
  simpa [A] using fac q (i+j) i (by omega)

lemma aa (q : K) (hn : ∀ i, qFact q i ≠ 0) (i j k : ℕ) :
    A q (i+j) k * A q i j = A q i (j+k) * A q j k := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hn i) (hn j)) (hn k))
  calc
    _ = A q (i+j) k * (A q i j * qFact q i * qFact q j) * qFact q k := by ring
    _ = A q i (j+k) * qFact q i * (A q j k * qFact q j * qFact q k) := by
      rw [af, af, af, af, add_assoc]
    _ = _ := by ring

lemma au (q : K) (i : ℕ) : A q 0 i = 1 ∧ A q i 0 = 1 := by
  simp only [A, zero_add, add_zero, diag, and_true]
  cases i <;> rfl

lemma uassoc (h : v ≠ 0) (i j k : P) :
    U v (i+j) k * U v i j = U v i (j+k) * U v j k := by
  simp only [U, Prod.fst_add, Prod.snd_add, Nat.cast_add, ← zpow_add₀ h]
  congr 1
  ring

lemma oassoc (h : v ≠ 0) (i j k : P) :
    O v (i+j) k * O v i j = O v i (j+k) * O v j k := by
  simp only [O, Prod.fst_add, Prod.snd_add, Nat.cast_add, ← zpow_add₀ h]
  congr 1
  ring

lemma relU (h : v ≠ 0) : M (U v) (single (1,0) 1) (single (0,1) 1) =
    (v^2) • M (U v) (single (0,1) 1) (single (1,0) 1) := by
  rw [ms, ms, Finsupp.smul_single]
  norm_num [U, smul_eq_mul, Prod.mk_add_mk, zpow_neg, h]

lemma relO (h : v ≠ 0) : M (O v) (single (1,0) 1) (single (0,1) 1) =
    v • M (O v) (single (0,1) 1) (single (1,0) 1) := by
  rw [ms, ms, Finsupp.smul_single]
  norm_num [O, smul_eq_mul, Prod.mk_add_mk, zpow_neg, h]

end
end HallProof
open HallProof

theorem OMA.solution : type_of% @OMA.S_mo_490589.main := by
  intro K inst v h hv
  have hn := nz hv
  refine ⟨⟨fac _, fun f g k => assocM _ f g k (aa _ hn),
    fun f => unitM _ f (au (v^2)), phi _ hn, ph _ hn, ?_, ?_, ?_⟩,
    ⟨fun x y z => assocM _ x y z (uassoc h), fun x => unitM (U v) x ?_, relU h,
      fun x y z => assocM _ x y z (oassoc h), fun x => unitM (O v) x ?_, relO h,
      compat h⟩, ⟨pairO h, ?_, ?_⟩, nd h hv, ?_⟩
  · intro f g
    ext i
    change scale (qFact (v^2)) (f+g) i = (scale (qFact (v^2)) f + scale (qFact (v^2)) g) i
    simp [sc, mul_add]
  · intro c f
    ext i
    change scale (qFact (v^2)) (c • f) i = (c • scale (qFact (v^2)) f) i
    simp [sc, mul_left_comm]
  · intro a b
    rw [ph, ph, ph]
    exact (ms (A (v^2)) a b (qFact (v^2) a) (qFact (v^2) b) |>.trans
      (congrArg (single (a+b)) (af (v^2) a b))).symm
  · intro i
    simp [U]
  · intro i
    simp [O]
  · intro x y f
    change hopfPair v (M (U v) x y) f = _
    rw [sym, pairU h]
    unfold H
    apply Finsupp.sum_congr
    intro p _
    rw [sym v _ x, sym v _ y]
  · intro m n
    rw [ps]
    simp
  · intro f hf
    apply nd h hv
    intro x
    rw [sym, hf]

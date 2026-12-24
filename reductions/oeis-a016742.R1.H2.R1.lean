import OMAReductions.R_oeis_a016742_R1

/-!
# Reduce A016742 to odd roots and verify three seed orders

A regular Hadamard matrix of order 4 has common sum 2. Tensoring
with it doubles m in the order (2*m)^2. Strong induction therefore
reduces the assertion to odd m. The order-36 seed uses the four
lines over ZMod 3. The order-100 seed uses four symmetric cyclic
sequences of length 25 in a signed Williamson array. Their row and
column sums and the required cyclic correlations are kernel checked.
The two residual hypotheses split the odd m greater than 5 into
prime powers and the remaining roots.

The companion square construction turns an ordinary Hadamard matrix
of order n into a regular one of order n*n. Its regular symmetric
matrix has entries H(i,j) H(i,l) H(k,j) H(k,l) on index pairs.
-/

namespace A016742Regular
open Matrix OMA.S_oeis_a016742 Finset
open scoped Kronecker

/-- Transfer a regular matrix to the prescribed finite index type. -/
theorem transfer {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (e : α ≃ Fin n)
    {A : Matrix α α ℤ} (hA : A.IsHadamard) {s : ℤ}
    (hr : ∀ i, ∑ j, A i j = s) (hc : ∀ j, ∑ i, A i j = s) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, IsRegularHadamard B := by
  let B := reindex e e A
  have hB := hA.reindex e e
  refine ⟨B, (fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hB.apply_mem i j)), ?_, s, ?_, ?_⟩
  · simpa [B] using hB.mul_conjTranspose
  · intro i
    change (∑ j, A (e.symm i) (e.symm j)) = s
    rw [Equiv.sum_comp e.symm]
    exact hr _
  · intro j
    change (∑ i, A (e.symm i) (e.symm j)) = s
    exact (Equiv.sum_comp e.symm (fun i => A i (e.symm j))).trans (hc _)

theorem toHadamard {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsRegularHadamard A) : A.IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose
    (fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hA.1 i j)) ?_ ?_
  · simpa using hA.2.1
  · apply IsRegular.of_ne_zero
    simpa using hn.ne'

/-- Kronecker products multiply regular orders and their common sums. -/
theorem tensorRegular {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hA : IsRegularHadamard A) (hB : IsRegularHadamard B) :
    ∃ C : Matrix (Fin (n*m)) (Fin (n*m)) ℤ, IsRegularHadamard C := by
  obtain ⟨s,hs,hs'⟩ := hA.2.2
  obtain ⟨t,ht,ht'⟩ := hB.2.2
  refine transfer finProdFinEquiv ((toHadamard hn hA).kronecker (toHadamard hm hB)) (s:=s*t) ?_ ?_
  · rintro ⟨i,j⟩
    simp [Fintype.sum_prod_type, ← mul_sum, ht, ← sum_mul, hs]
  · rintro ⟨i,j⟩
    simp [Fintype.sum_prod_type, ← mul_sum, ht', ← sum_mul, hs']

/-- The order-four seed has one negative entry in each row and column. -/
theorem seedFour : ∃ A : Matrix (Fin 4) (Fin 4) ℤ, IsRegularHadamard A := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := fun i j => if i = j then -1 else 1
  refine ⟨A, ?_, ?_, 2, ?_, ?_⟩ <;> dsimp [A]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end A016742Regular

namespace A016742Regular
open Matrix OMA.S_oeis_a016742 Finset

theorem groupDeveloped {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : G ≃ Fin n) (hn : 0 < n) (f : G → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    {s : ℤ} (hs : ∑ x, f x = s)
    (hcor : ∀ a, ∑ x, f x * f (x+a) = if a = 0 then (n:ℤ) else 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, IsRegularHadamard B := by
  let A : Matrix G G ℤ := fun i j => f (j-i)
  have he : Fintype.card G = n := by simpa using Fintype.card_congr e
  have hA : A.IsHadamard := by
    apply IsHadamard.of_mul_conjTranspose
    · intro i j
      exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hf (j-i))
    · ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.one_apply, he, smul_eq_mul, mul_ite, mul_one, mul_zero]
      change (∑ x, f (x-i)*f (x-j)) = if i = j then (n:ℤ) else 0
      have hx (x : G) : x-j = (x-i)+(i-j) := by abel
      calc
        _ = ∑ x, f (x-i)*f ((x-i)+(i-j)) := sum_congr rfl (fun x _ => by rw [← hx x])
        _ = ∑ x, f x*f (x+(i-j)) := Equiv.sum_comp (Equiv.subRight i) (fun x => f x * f (x+(i-j)))
        _ = _ := by simpa only [sub_eq_zero] using hcor (i-j)
    · apply IsRegular.of_ne_zero
      simpa [he] using hn.ne'
  refine transfer e hA (s:=s) ?_ ?_
  · intro i
    change (∑ j, f (j-i)) = s
    exact (Equiv.sum_comp (Equiv.subRight i) f).trans hs
  · intro j
    change (∑ i, f (j-i)) = s
    exact (Equiv.sum_comp (Equiv.subLeft j) f).trans hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem seedThirtySix : ∃ A : Matrix (Fin 36) (Fin 36) ℤ, IsRegularHadamard A := by
  let G := (ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)
  let e2 : (ZMod 2 × ZMod 2) ≃ Fin 4 :=
    ((ZMod.finEquiv 2).symm.toEquiv.prodCongr (ZMod.finEquiv 2).symm.toEquiv).trans finProdFinEquiv
  let e3 : (ZMod 3 × ZMod 3) ≃ Fin 9 :=
    ((ZMod.finEquiv 3).symm.toEquiv.prodCongr (ZMod.finEquiv 3).symm.toEquiv).trans finProdFinEquiv
  let e : G ≃ Fin 36 := (e2.prodCongr e3).trans finProdFinEquiv
  let f (z : G) : ℤ :=
    let x := z.2.1
    let y := z.2.2
    let line := if z.1.1 = 0 then (if z.1.2 = 0 then decide (x = 0) else decide (y = 0))
      else (if z.1.2 = 0 then decide (y = x) else decide (y = -x))
    (if z.1 = (0,0) then -1 else 1) * (if line then -1 else 1)
  apply groupDeveloped e (by decide) f (s:=6)
  · dsimp [f,G]
    decide +kernel
  · dsimp [f,G]
    decide +kernel
  · dsimp [f,G]
    decide +kernel

end A016742Regular

namespace A016742Regular
open Matrix OMA.S_oeis_a016742 Finset

theorem blockCirculant {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {b n : ℕ}
    (e : Fin b × G ≃ Fin n) (hn : 0 < n) (f : Fin b → Fin b → G → ℤ)
    (hf : ∀ i j x, f i j x = 1 ∨ f i j x = -1) {s : ℤ}
    (hr : ∀ i, ∑ j, ∑ x, f i j x = s)
    (hc : ∀ j, ∑ i, ∑ x, f i j x = s)
    (hcor : ∀ i j a, ∑ k, ∑ x, f i k x*f j k (x+a) = if i = j ∧ a = 0 then (n:ℤ) else 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, IsRegularHadamard B := by
  let A : Matrix (Fin b × G) (Fin b × G) ℤ := fun i j => f i.1 j.1 (j.2-i.2)
  have he : Fintype.card (Fin b × G) = n := by simpa using Fintype.card_congr e
  have hA : A.IsHadamard := by
    apply IsHadamard.of_mul_conjTranspose
    · intro i j
      exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hf i.1 j.1 (j.2-i.2))
    · ext ⟨i,u⟩ ⟨j,v⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.one_apply, he, smul_eq_mul, mul_ite, mul_one, mul_zero]
      change (∑ x : Fin b × G, f i x.1 (x.2-u)*f j x.1 (x.2-v)) =
        if (i,u) = (j,v) then (n:ℤ) else 0
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ k, ∑ x, f i k x*f j k (x+(u-v)) := by
          apply sum_congr rfl
          intro k _
          calc
            _ = ∑ x, f i k (x-u)*f j k ((x-u)+(u-v)) := by
              apply sum_congr rfl
              intro x _
              rw [show (x-u)+(u-v) = x-v by abel]
            _ = _ := Equiv.sum_comp (Equiv.subRight u) (fun x => f i k x*f j k (x+(u-v)))
        _ = _ := by simpa only [sub_eq_zero, Prod.mk.injEq] using hcor i j (u-v)
    · apply IsRegular.of_ne_zero
      simpa only [he, Int.natCast_ne_zero] using hn.ne'
  refine transfer e hA (s:=s) ?_ ?_
  · rintro ⟨i,u⟩
    change (∑ x : Fin b × G, f i x.1 (x.2-u)) = s
    rw [Fintype.sum_prod_type, ← hr i]
    exact sum_congr rfl (fun k _ => Equiv.sum_comp (Equiv.subRight u) (f i k))
  · rintro ⟨j,v⟩
    change (∑ x : Fin b × G, f x.1 j (v-x.2)) = s
    rw [Fintype.sum_prod_type, ← hc j]
    exact sum_congr rfl (fun k _ => Equiv.sum_comp (Equiv.subLeft v) (f k j))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem seedHundred : ∃ A : Matrix (Fin 100) (Fin 100) ℤ, IsRegularHadamard A := by
  let e : Fin 4 × ZMod 25 ≃ Fin 100 :=
    ((Equiv.refl (Fin 4)).prodCongr (ZMod.finEquiv 25).symm.toEquiv).trans finProdFinEquiv
  let codes (i j : Fin 4) : ℤ :=
    ([-1,2,3,4, 2,1,-4,3, 3,4,1,-2, 4,-3,2,1] : List ℤ).getD (i.val*4+j.val) 1
  let positives (i : Fin 4) : List ℕ :=
    ([[2,3,4,5,7,9,10], [1,2,3,5,7,8,11], [1,3,4,5,10,11,12], [1,2,4,6,7,10,11]] :
      List (List ℕ)).getD i.val []
  let atom (i : Fin 4) (x : ZMod 25) : ℤ :=
    if x = 0 ∨ min x.val (25-x.val) ∈ positives i then 1 else -1
  let f (i j : Fin 4) (x : ZMod 25) : ℤ :=
    let c := codes i j
    (if c < 0 then -1 else 1) * atom (Fin.ofNat 4 (c.natAbs-1)) x
  apply blockCirculant e (by decide) f (s:=10)
  · intro i j x
    dsimp [f,atom]
    split <;> split <;> norm_num
  · decide +kernel
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

end A016742Regular

namespace A016742Regular
open Matrix OMA.S_oeis_a016742 Finset

theorem regularSquare {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    ∃ B : Matrix (Fin (n*n)) (Fin (n*n)) ℤ, IsRegularHadamard B := by
  let A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
    fun i j => H i.1 i.2 * H i.1 j.2 * H j.1 i.2 * H j.1 j.2
  have hsq i j : H i j * H i j = 1 :=
    mul_self_eq_one_iff.mpr (Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j))
  have rows (i k : Fin n) : (∑ l, H i l * H k l) = if i=k then (n:ℤ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hH.mul_conjTranspose i) k
  have cols (j l : Fin n) : (∑ k, H k j * H k l) = if j=l then (n:ℤ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hH.conjTranspose_mul j) l
  have hsym (i j : Fin n × Fin n) : A i j = A j i := by
    dsimp [A]
    ring
  have hrow (i j : Fin n) : (∑ x : Fin n × Fin n, A (i,j) x) = (n:ℤ) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ k, (H i j * H k j) * (∑ l, H i l * H k l) := by
        apply sum_congr rfl
        intro k _
        rw [mul_sum]
        apply sum_congr rfl
        intro l _
        dsimp [A]
        ring
      _ = _ := by
        simp_rw [rows, mul_ite, mul_zero]
        simpa [eq_comm, hsq] using
          (sum_ite_eq' univ i (fun k : Fin n => H i j * H k j * (n:ℤ)))
  have hA : A.IsHadamard := by
    apply IsHadamard.of_mul_conjTranspose
    · intro i j
      dsimp [A]
      exact mul_mem (mul_mem (mul_mem (hH.apply_mem _ _) (hH.apply_mem _ _))
        (hH.apply_mem _ _)) (hH.apply_mem _ _)
    · ext ⟨i,j⟩ ⟨u,v⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.one_apply, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ k, (H i j * H u v * (H k j * H k v)) * (∑ l, H i l * H u l) := by
          apply sum_congr rfl
          intro k _
          rw [mul_sum]
          apply sum_congr rfl
          intro l _
          dsimp [A]
          calc
            _ = (H i j * H u v * (H k j * H k v)) * (H i l * H u l) * (H k l * H k l) := by ring
            _ = _ := by rw [hsq, mul_one]
        _ = (H i j * H u v) * (∑ k, H k j * H k v) * (∑ l, H i l * H u l) := by
          rw [← sum_mul, ← mul_sum]
        _ = _ := by
          rw [cols, rows]
          by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj,hsq]
    · apply IsRegular.of_ne_zero
      simp [hn.ne']
  refine transfer finProdFinEquiv hA (s:=(n:ℤ)) ?_ ?_
  · rintro ⟨i,j⟩
    exact hrow i j
  · rintro ⟨i,j⟩
    calc
      (∑ x, A x (i,j)) = ∑ x, A (i,j) x := sum_congr rfl (fun x _ => hsym x (i,j))
      _ = _ := hrow i j

end A016742Regular

namespace A016742Regular
open OMA.S_oeis_a016742

private theorem castOrder {n m : ℕ} (e : n = m)
    (h : ∃ A : Matrix (Fin n) (Fin n) ℤ, IsRegularHadamard A) :
    ∃ B : Matrix (Fin m) (Fin m) ℤ, IsRegularHadamard B := by
  subst m
  exact h

theorem doubleRoot {m : ℕ} (hm : 0 < m)
    (h : ∃ A : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsRegularHadamard A) :
    ∃ B : Matrix (Fin ((2*(2*m))^2)) (Fin ((2*(2*m))^2)) ℤ, IsRegularHadamard B := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := seedFour
  have h := tensorRegular (by positivity : 0 < (2*m)^2) (by decide : 0 < 4) hA hB
  exact castOrder (by ring) h

theorem powTwoExtension {m : ℕ} (hm : 0 < m)
    (h : ∃ A : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsRegularHadamard A) (a : ℕ) :
    ∃ B : Matrix (Fin ((2*(2^a*m))^2)) (Fin ((2*(2^a*m))^2)) ℤ, IsRegularHadamard B := by
  induction a with
  | zero => exact castOrder (by simp) h
  | succ a ih =>
    have he : 2*(2^a*m) = 2^(a+1)*m := by rw [pow_succ']; ring
    exact castOrder (congrArg (fun t : ℕ => (2*t)^2) he) (doubleRoot (by positivity) ih)

theorem reduceOdd
    (hodd : ∀ m : ℕ, 0 < m → Odd m →
      ∃ A : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsRegularHadamard A) :
    OMA.R_oeis_a016742_R1.H2 := by
  have hall (m : ℕ) (hm : 0 < m) :
      ∃ A : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsRegularHadamard A := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases ho : Odd m
      · exact hodd m hm ho
      · have heven : 2 ∣ m := (Nat.not_odd_iff_even.mp ho).two_dvd
        have he : 2*(m/2) = m := Nat.mul_div_cancel' heven
        have hm2 : 0 < m/2 := by omega
        have hlt : m/2 < m := by omega
        exact castOrder (congrArg (fun t : ℕ => (2*t)^2) he) (doubleRoot hm2 (ih (m/2) hlt hm2))
  rintro n hn ⟨m,rfl⟩
  apply hall
  by_contra! hz
  have hm' : m = 0 := by omega
  subst m
  norm_num at hn

end A016742Regular

namespace OMA.R_oeis_a016742_R1_H2_R1
open OMA.S_oeis_a016742

/-- The remaining odd prime-power roots. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 < m → Odd m → (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p^e) →
    ∃ A : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsRegularHadamard A

/-- The remaining odd roots having more than one distinct prime factor. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 < m → Odd m → (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p^e) →
    ∃ A : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsRegularHadamard A

theorem main : H1 → H2 → OMA.R_oeis_a016742_R1.H2 := by
  intro hpp hother
  apply A016742Regular.reduceOdd
  intro m hm ho
  by_cases hlarge : 5 < m
  · by_cases hp : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p^e
    · exact hpp m hlarge ho hp
    · exact hother m hlarge ho hp
  · have hs : m = 1 ∨ m = 3 ∨ m = 5 := by
      have hmod := Nat.odd_iff.mp ho
      omega
    rcases hs with rfl | rfl | rfl
    · exact A016742Regular.seedFour
    · exact A016742Regular.seedThirtySix
    · exact A016742Regular.seedHundred

end OMA.R_oeis_a016742_R1_H2_R1

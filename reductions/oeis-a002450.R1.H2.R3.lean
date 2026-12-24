import OMAReductions.R_oeis_a002450_R1

-- Reduction oeis-a002450.R1.H2.R3 of step oeis-a002450.R1.H2
-- Credit: @kumagi

/-!
Write the shortcut map as 2 x' = x or 3x+1. A prefix has affine data
2^j x_j = a_j x_0 + b_j, with a_j = 3^(number of odd steps).

On any segment of distinct states at least 3 we prove
  (2^j x_j)^6 ≤ (j+1) (a_j x_0)^6.
The correction at an odd x costs at most (x+1)/(x-1) in the sixth
power. Sorting the distinct odd states bounds the product by j+1.

The first open question concerns just finite binary words, with a narrow
window on the multiplier and an integral fixed-point equation.
The second asks for a prefix containing many indices of moderate multiplier
on injective paths. Even a multiplier growing as a constant times N^(5/6)
is allowed. The proof converts that condition into a pigeonhole contradiction.
-/

namespace OMA.R_oeis_a002450_R1_H2_R3
open OMA.S_oeis_a002450 Function Finset

/-- Exclude integral fixed points ≥ 3 in the necessary sixth-power window.
Each choice of branch in the recurrence is one letter of a binary word. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ a b : ℕ → ℕ, a 0 = 1 → b 0 = 0 →
    (∀ i < k, (a (i+1) = a i ∧ b (i+1) = b i) ∨
      (a (i+1) = 3*a i ∧ b (i+1) = 3*b i + 2^i)) →
    a k < 2^k → (2^k)^6 ≤ (k+1)*(a k)^6 →
    ∀ m : ℕ, 3 ≤ m → (2^k-a k)*m ≠ b k

/-- A finite prefix with more than half its indices below a polynomial
threshold for the parity multiplier. The coefficient a is a running power
of three and the condition on it uses only the parity trace. -/
def H2 : Prop :=
  ∀ x a : ℕ → ℕ, Injective x → (∀ i, 3 ≤ x i) → a 0 = 1 →
    (∀ i, if x i % 2 = 0 then 2*x (i+1) = x i ∧ a (i+1) = a i
      else 2*x (i+1) = 3*x i+1 ∧ a (i+1) = 3*a i) →
    ∃ N : ℕ, N < 2 * ((range N).filter (fun i =>
      (2*x 0)^6*(a i)^6 ≤ N^5*(2^i)^6)).card

lemma local_estimate (x : ℕ) (hx : 3 ≤ x) :
    (x-1)*(3*x+1)^6 ≤ (x+1)*(3*x)^6 := by
  have eq : (x-1)*(3*x+1)^6 + (243*x^5 + 675*x^4 + 405*x^3 + 117*x^2 + 17*x + 1) =
      (x+1)*(3*x)^6 := by
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show 3+y-1=2+y by omega]
    ring
  exact eq ▸ Nat.le_add_right _ _

lemma odd_product (S : Finset ℕ) (ok : ∀ x ∈ S, 3 ≤ x ∧ x%2=1) :
    (∏ x ∈ S, (3*x+1)^6) ≤ (S.card+1) * ∏ x ∈ S, (3*x)^6 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S top ih =>
    have fresh : x ∉ S := fun h => (top x h).false
    obtain ⟨hx,ox⟩ := ok x (by simp)
    have rest := fun y hy => ok y (mem_insert_of_mem hy)
    have count : S.card ≤ (x-1)/2-1 := by
      let f (y : ℕ) := y/2-1
      have sub : S.image f ⊆ range ((x-1)/2-1) := by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        have := rest y hy
        have := top y hy
        apply mem_range.mpr
        unfold f
        omega
      have inj : Set.InjOn f S := by
        intro a ha b hb eq
        have := rest a ha
        have := rest b hb
        unfold f at eq
        omega
      simpa only [card_image_of_injOn inj,card_range] using card_le_card sub
    have shift : (S.card+1)*(x+1) ≤ (S.card+1+1)*(x-1) := by
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 2*S.card+3≤x by omega)
      rw [hy,show 2*S.card+3+y-1=2*S.card+2+y by omega]
      nlinarith
    have step : (3*x+1)^6*(S.card+1) ≤ (S.card+1+1)*(3*x)^6 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<x-1 by omega)
      calc
        _ = (S.card+1)*((x-1)*(3*x+1)^6) := by ring
        _ ≤ (S.card+1)*((x+1)*(3*x)^6) := Nat.mul_le_mul_left _ (local_estimate x hx)
        _ = (S.card+1)*(x+1)*(3*x)^6 := by ring
        _ ≤ (S.card+1+1)*(x-1)*(3*x)^6 := Nat.mul_le_mul_right _ shift
        _ = _ := by ring
    rw [prod_insert fresh,prod_insert fresh,card_insert_of_notMem fresh]
    apply (Nat.mul_le_mul_left _ (ih rest)).trans
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ step

lemma envelope (x a : ℕ → ℕ) (ha : a 0=1) (low : ∀ i, 3 ≤ x i)
    (step : ∀ i, if x i % 2 = 0 then 2*x (i+1) = x i ∧ a (i+1) = a i
      else 2*x (i+1) = 3*x i+1 ∧ a (i+1) = 3*a i)
    (k : ℕ) (inj : Set.InjOn x (Set.Iio k)) :
    (2^k*x k)^6 ≤ (k+1)*(a k*x 0)^6 := by
  let S (j : ℕ) := ((range j).filter (fun i => x i%2=1)).image x
  have good (j : ℕ) : ∀ v ∈ S j, 3 ≤ v ∧ v%2=1 := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨low i,(mem_filter.mp hi).2⟩
  have prod (j : ℕ) (hj : j≤k) :
      (2^j*x j)^6 * (∏ v ∈ S j, (3*v)^6) =
      (a j*x 0)^6 * (∏ v ∈ S j, (3*v+1)^6) := by
    induction j with
    | zero => simp [S,ha]
    | succ j ih =>
      have prev := ih (by omega)
      have st := step j
      rw [pow_succ 2 j,mul_assoc (2^j)]
      by_cases even : x j%2=0
      · rw [if_pos even] at st
        have eq : S (j+1)=S j := by simp [S,range_add_one,filter_insert,even]
        rw [eq,st.1,st.2]
        exact prev
      · rw [if_neg even] at st
        have odd : x j%2=1 := by omega
        have eq : S (j+1)=insert (x j) (S j) := by simp [S,range_add_one,filter_insert,odd]
        have fresh : x j ∉ S j := by
          intro h
          obtain ⟨i,hi,hx⟩ := mem_image.mp h
          have lt := mem_range.mp (mem_filter.mp hi).1
          exact lt.ne (inj (by show i<k; omega) hj hx)
        rw [eq,prod_insert fresh,prod_insert fresh,st.1,st.2]
        linear_combination (norm := ring) 3^6*(3*x j+1)^6 * prev
  have card : (S k).card≤k :=
    card_image_le.trans ((card_filter_le ..).trans (card_range k).le)
  have pos : 0 < ∏ v ∈ S k, (3*v)^6 := by
    apply prod_pos
    intro v hv
    have := (good k v hv).1
    positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [prod k le_rfl]
  apply (Nat.mul_le_mul_left _ (odd_product _ (good k))).trans
  calc
    _ = ((S k).card+1)*(a k*x 0)^6*(∏ v ∈ S k, (3*v)^6) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

lemma coefficients (x : ℕ → ℕ)
    (dyn : ∀ i, 2*x (i+1) = if x i%2=0 then x i else 3*x i+1) :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i, if x i % 2 = 0 then 2*x (i+1) = x i ∧ a (i+1) = a i
        else 2*x (i+1) = 3*x i+1 ∧ a (i+1) = 3*a i) := by
  let a := Nat.rec (motive := fun _ => ℕ) 1 (fun i v => if x i%2=0 then v else 3*v)
  refine ⟨a,rfl,?_⟩
  intro i
  have recA : a (i+1) = if x i%2=0 then a i else 3*a i := rfl
  have st := dyn i
  split <;> rename_i h <;> simp [h] at recA st <;> exact ⟨st,recA⟩

lemma repeat_impossible (words : H1) (x : ℕ → ℕ) (low : ∀ i, 3 ≤ x i)
    (dyn : ∀ i, 2*x (i+1) = if x i%2=0 then x i else 3*x i+1)
    (k : ℕ) (hk : 0<k) (ret : x k=x 0) (inj : Set.InjOn x (Set.Iio k)) : False := by
  obtain ⟨a,ha,step⟩ := coefficients x dyn
  let b := Nat.rec (motive := fun _ => ℕ) 0 (fun i v => if x i%2=0 then v else 3*v+2^i)
  have recB (i : ℕ) : b (i+1) = if x i%2=0 then b i else 3*b i+2^i := rfl
  have affine (i : ℕ) : 2^i*x i = a i*x 0+b i := by
    induction i with
    | zero => simp [b,ha]
    | succ i ih =>
      rw [pow_succ 2 i,mul_assoc,recB]
      have st := step i
      split at st
      · rename_i h
        rw [if_pos h,st.1,st.2,ih]
      · rename_i h
        rw [if_neg h,st.1,st.2]
        linear_combination (norm := ring) 3 * ih
  have pos (i : ℕ) : a i=1 ∨ 0<b i := by
    induction i with
    | zero => exact Or.inl ha
    | succ i ih =>
      have st := step i
      rw [recB]
      split at st
      · rename_i h
        rw [if_pos h,st.2]
        exact ih
      · rename_i h
        rw [if_neg h]
        right
        positivity
  have eq := affine k
  rw [ret] at eq
  have lt : a k < 2^k := by
    rcases pos k with h|h
    · rw [h]
      exact one_lt_pow₀ (by decide) hk.ne'
    · by_contra! ge
      have := Nat.mul_le_mul_right (x 0) ge
      omega
  have window : (2^k)^6 ≤ (k+1)*(a k)^6 := by
    have env := envelope x a ha low step k inj
    rw [ret,mul_pow,mul_pow (a k),← mul_assoc] at env
    have := low 0
    exact Nat.le_of_mul_le_mul_right env (by positivity)
  apply words k hk a b ha rfl _ lt window (x 0) (low 0)
  · rw [Nat.sub_mul]
    omega
  · intro i _
    have st := step i
    rw [recB]
    split at st
    · rename_i h
      exact Or.inl ⟨st.2,if_pos h⟩
    · rename_i h
      exact Or.inr ⟨st.2,if_neg h⟩


lemma no_repeat (words : H1) (x : ℕ → ℕ) (low : ∀ i, 3 ≤ x i)
    (dyn : ∀ i, 2*x (i+1) = if x i%2=0 then x i else 3*x i+1) : Injective x := by
  classical
  by_contra h
  unfold Injective at h
  push Not at h
  have collision : ∃ k, 0<k ∧ ∃ l, x (l+k)=x l := by
    obtain ⟨i,j,eq,ne⟩ := h
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨j-i,by omega,i,by rw [show i+(j-i)=j by omega,eq]⟩
    · exact ⟨i-j,by omega,j,by rw [show j+(i-j)=i by omega,eq]⟩
  let k := Nat.find collision
  obtain ⟨pos,l,loop⟩ := Nat.find_spec collision
  let y := fun i => x (l+i)
  have distinct (i j : ℕ) (lt : i<j) (hj : j<k) (eq : y i=y j) : False := by
    apply Nat.find_min collision (show j-i<k by omega)
    exact ⟨by omega,l+i,by rw [show l+i+(j-i)=l+j by omega]; exact eq.symm⟩
  apply repeat_impossible words y (fun i => low (l+i)) _ k pos loop
  · intro i hi j hj eq
    rcases lt_trichotomy i j with lt|eq'|gt
    · exact (distinct i j lt hj eq).elim
    · exact eq'
    · exact (distinct j i gt hi eq.symm).elim
  · intro i
    simpa only [y,Nat.add_assoc] using dyn (l+i)

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1.H2 := by
  intro words growth n hn odd
  by_contra! never
  let T := fun z : ℕ => if z%2=0 then z/2 else (3*z+1)/2
  let x := fun i => T^[i] n
  have next (i : ℕ) : x (i+1) = T (x i) := iterate_succ_apply' ..
  have reach (i : ℕ) : ∃ j, collatz^[j] n = x i := by
    induction i with
    | zero => exact ⟨0,rfl⟩
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih
      rw [next]
      by_cases h : x i%2=0
      · refine ⟨j+1,?_⟩
        rw [iterate_succ_apply',hj]
        simp [T,collatz,h]
      · refine ⟨j+1+1,?_⟩
        rw [iterate_succ_apply',iterate_succ_apply',hj]
        simp [T,collatz,h,show (3*x i+1)%2=0 by omega]
  have low (i : ℕ) : 3 ≤ x i := by
    obtain ⟨j,hj⟩ := reach i
    have := never j
    omega
  have dyn (i : ℕ) : 2*x (i+1) = if x i%2=0 then x i else 3*x i+1 := by
    rw [next]
    unfold T
    split <;> omega
  have inj := no_repeat words x low dyn
  obtain ⟨a,ha,step⟩ := coefficients x dyn
  obtain ⟨N,hN⟩ := growth x a inj low ha step
  let S := (range N).filter (fun i => (2*x 0)^6*(a i)^6 ≤ N^5*(2^i)^6)
  change N < 2*S.card at hN
  have sub : S.image x ⊆ Icc 1 (N/2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨ri,small⟩ := mem_filter.mp hi
    have less : i+1 ≤ N := mem_range.mp ri
    have env := envelope x a ha low step i inj.injOn
    have bound : (2*x i)^6 ≤ N^6 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<(2^i : ℕ)^6 by positivity)
      calc
        _ = 2^6 * (2^i*x i)^6 := by ring
        _ ≤ 2^6 * ((i+1)*(a i*x 0)^6) := Nat.mul_le_mul_left _ env
        _ = (i+1) * ((2*x 0)^6*(a i)^6) := by ring
        _ ≤ N * (N^5*(2^i)^6) := Nat.mul_le_mul less small
        _ = _ := by ring
    have le : 2*x i≤N := by
      by_contra! h
      exact bound.not_gt (Nat.pow_lt_pow_left h (by decide : 6≠0))
    have := low i
    exact mem_Icc.mpr (by omega)
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,Nat.card_Icc] at count
  omega

end OMA.R_oeis_a002450_R1_H2_R3

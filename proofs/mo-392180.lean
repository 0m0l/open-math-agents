import OMAStatements.S_mo_392180
import Mathlib

-- Problem: mo-392180
-- Upstream: https://mathoverflow.net/questions/392180
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_392180 Finset
namespace OMA.Aux_mo_392180

lemma si (n : ℕ) (f : ℕ → ℤ) : sumInt n f = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [sumInt, sum_range_succ]

lemma sn (n : ℕ) (f : ℕ → ℕ) : sumNat n f = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [sumNat, sum_range_succ]


lemma ids (n : ℕ) : 2 * (∑ i ∈ range n, (i : ℤ)) = (n : ℤ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linear_combination ih

lemma tri (n : ℕ) (b : ℕ → ℤ) (A B C : ℤ) :
    (∑ j ∈ range n, ∑ i ∈ range j,
      (A * (b j - b i)^2 + (B + 2*C*((j : ℤ)-i))*(b j-b i))) =
    A*((n : ℤ)*(∑ i ∈ range n, b i ^ 2) - (∑ i ∈ range n, b i)^2) +
    (B+C*n)*(2*(∑ i ∈ range n, (i : ℤ)*b i) - ((n : ℤ)-1)*(∑ i ∈ range n, b i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, ih, Nat.cast_succ]
    have e (i : ℕ) :
        A * (b n - b i)^2 + (B + 2*C*((n : ℤ)-i))*(b n-b i) =
        (A*b n^2+(B+2*C*n)*b n) + A*b i^2 -
        (2*A*b n+B+2*C*n)*b i - 2*C*b n*i + 2*C*((i : ℤ)*b i) := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul]
    linear_combination -C*b n * ids n

lemma form (n : ℕ) (b : ℕ → ℤ) :
    twiceCoreSize n b =
    (n : ℤ)*(∑ i ∈ range n, b i ^ 2) - (∑ i ∈ range n, b i)^2 +
    (2*(∑ i ∈ range n, (i : ℤ)*b i) - ((n : ℤ)-1)*(∑ i ∈ range n, b i)) := by
  simpa [twiceCoreSize, si, mul_add, sq] using tri n b 1 1 0

lemma beta (n : ℕ) (b : ℕ → ℤ) :
    twiceCoreSize n b = betaTwiceCoreSize n b := by
  rw [form]
  simp only [betaTwiceCoreSize, si, mul_sub, mul_one, mul_assoc, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sq]
  ring

lemma pos (n : ℕ) (b : ℕ → ℤ) : 0 ≤ twiceCoreSize n b := by
  simp only [twiceCoreSize, si]
  refine sum_nonneg fun j _ => sum_nonneg fun i _ => ?_
  rcases le_or_gt 0 (b j - b i) with h|h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma twice (n : ℕ) (b : ℕ → ℤ) : 2 * (coreSize n b : ℤ) = twiceCoreSize n b := by
  have d : 2 ∣ twiceCoreSize n b := by
    simp only [twiceCoreSize, si]
    exact dvd_sum fun j _ => dvd_sum fun i _ => even_iff_two_dvd.mp (Int.even_mul_succ_self _)
  have := pos n b
  unfold coreSize
  omega


lemma shift (p : ℕ) (b : ℕ → ℤ) (hp : 1 ≤ p) :
    coreSize p (cyclicShift p b) = coreSize p b := by
  cases p with
  | zero => omega
  | succ n =>
    suffices twiceCoreSize (n+1) (cyclicShift (n+1) b) = twiceCoreSize (n+1) b by
      unfold coreSize
      rw [this]
    rw [form, form]
    conv_lhs => simp only [sum_range_succ', cyclicShift, Nat.add_sub_cancel,
      Nat.cast_succ, Nat.cast_zero, add_mul, one_mul, sum_add_distrib]
    simp only [sum_range_succ, Nat.cast_succ]
    ring

lemma exchange (p k : ℕ) (b : ℕ → ℤ) (f : ℕ → ℤ → ℤ) (hk : k+1 < p) :
    (∑ i ∈ range p, f i (swapAdj k b i)) =
    (∑ i ∈ range p, f i (b i)) + f k (b (k+1)) + f (k+1) (b k) -
      f k (b k) - f (k+1) (b (k+1)) := by
  induction p, hk using Nat.le_induction with
  | base =>
    have e : (∑ i ∈ range k, f i (swapAdj k b i)) = ∑ i ∈ range k, f i (b i) := by
      apply sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      simp [swapAdj, show i ≠ k by omega, show i ≠ k+1 by omega]
    simp only [sum_range_succ, e]
    simp [swapAdj]
    ring
  | succ n hn ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    rw [show swapAdj k b n = b n by simp [swapAdj, show n ≠ k by omega,
      show n ≠ k+1 by omega]]
    ring

lemma swap (p k : ℕ) (b : ℕ → ℤ) (hk : k+1 < p) :
    twiceCoreSize p (swapAdj k b) = twiceCoreSize p b - 2*(b (k+1)-b k) := by
  rw [form, form, exchange p k b (fun _ x => x^2) hk,
    exchange p k b (fun _ x => x) hk, exchange p k b (fun i x => (i : ℤ)*x) hk]
  push_cast
  ring

lemma gaps (p w : ℕ) (b : ℕ → ℤ) (hw : 1 ≤ w) (h : IsScopesReduced p w b)
    (i j : ℕ) (hij : i ≤ j) (hj : j < p) :
    b j - b i ≤ ((j : ℤ)-i)*↑(w-1 : ℕ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have := h.1 n hj
    specialize ih (by omega)
    rw [Nat.cast_succ, show (n : ℤ)+1-i = (n-i)+1 by ring, add_mul, one_mul]
    omega

lemma bound (p w : ℕ) (b : ℕ → ℤ) (hw : 1 ≤ w) (h : IsScopesReduced p w b) :
    coreSize p b ≤ coreSize p (maxScopesCore w) := by
  let a : ℤ := ↑(w-1 : ℕ)
  let F (c : ℕ → ℤ) (j i : ℕ) :=
    (c j-c i)*(c j-c i+1) - (0*(c j-c i)^2 + (-(p : ℤ)*a+2*a*((j : ℤ)-i))*(c j-c i))
  have eq (c : ℕ → ℤ) : (∑ j ∈ range p, ∑ i ∈ range j, F c j i) = twiceCoreSize p c := by
    simp only [F, sum_sub_distrib, tri, twiceCoreSize, si]
    ring
  have H : twiceCoreSize p b ≤ twiceCoreSize p (maxScopesCore w) := by
    rw [← eq, ← eq]
    refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
    simp only [mem_range] at hi hj
    have u := gaps p w b hw h i j hi.le hj
    have v := gaps p w b hw h j (p-1) (by omega) (by omega)
    have t := gaps p w b hw h 0 i (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at v
    rw [Nat.cast_zero] at t
    have l : 0 ≤ b j-b i+1+((p : ℤ)-j+i)*a := by
      have z : (w : ℤ) = a+1 := by unfold a; omega
      change _ ≤ _ * a at v t
      linarith [h.2]
    change _ ≤ _ * a at u
    unfold F maxScopesCore
    unfold a at *
    nlinarith [mul_nonneg (sub_nonneg.mpr u) l]
  have := twice p b
  have := twice p (maxScopesCore w)
  omega


lemma row (n : ℕ) (a : ℤ) :
    6 * (∑ i ∈ range n, ((n : ℤ)*a-i*a)*((n : ℤ)*a-i*a+1)) =
    (n : ℤ)*(n+1)*a*((2*n+1)*a+3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    push_cast
    simp only [show ∀ i : ℕ, ((n : ℤ)+1)*a-(i+1)*a = n*a-i*a by intro i; ring]
    linear_combination ih

lemma sharp (p w : ℕ) :
    24 * (coreSize p (maxScopesCore w) : ℤ) =
      (p : ℤ)*((p : ℤ)^2-1)*↑(w-1 : ℕ)*((p : ℤ)*↑(w-1 : ℕ)+2) := by
  rw [show (24 : ℤ) = 12*2 by norm_num, mul_assoc, twice]
  simp only [twiceCoreSize, si, maxScopesCore]
  induction p with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih + 2 * row n ↑(w-1 : ℕ)

lemma reduced (p w : ℕ) (hw : 1 ≤ w) : IsScopesReduced p w (maxScopesCore w) := by
  constructor
  · intro k _
    unfold maxScopesCore
    rw [Nat.cast_succ, add_mul, one_mul]
    omega
  · simp only [maxScopesCore, Nat.cast_zero, zero_mul]
    have : 0 ≤ (↑(p-1 : ℕ) : ℤ)*↑(w-1 : ℕ) := by positivity
    omega

lemma terminate (p w : ℕ) (hp : 1 ≤ p) (hw : 1 ≤ w) (b : ℕ → ℤ) :
    ∃ c, ScopesReduces p w b c ∧ IsScopesReduced p w c ∧ coreSize p c ≤ coreSize p b := by
  by_cases h : IsScopesReduced p w b
  · exact ⟨b, .refl _, h, le_rfl⟩
  have step : ∃ c, ScopesReduces p w b c ∧ coreSize p c < coreSize p b := by
    have aux (d : ℕ → ℤ) (hd : ScopesReduces p w b d) (he : coreSize p d = coreSize p b)
        (k : ℕ) (hk : k+1 < p) (hg : (w : ℤ) ≤ d (k+1)-d k) :
        ∃ c, ScopesReduces p w b c ∧ coreSize p c < coreSize p b := by
      refine ⟨_, .trans hd (.swap d k hk hg), ?_⟩
      have := swap p k d hk
      have := twice p d
      have := twice p (swapAdj k d)
      omega
    unfold IsScopesReduced at h
    rw [not_and_or] at h
    rcases h with h|h
    · push Not at h
      obtain ⟨k,hk,hg⟩ := h
      exact aux b (.refl _) rfl k hk hg
    · have hp' : 1 < p := by
        by_contra! h'
        rw [show p-1 = 0 by omega] at h
        omega
      exact aux _ (.shift _) (shift p b hp) 0 hp' (le_of_not_gt h)
  obtain ⟨c,hc,lt⟩ := step
  obtain ⟨d,hd,rd,le⟩ := terminate p w hp hw c
  exact ⟨d,.trans hc hd,rd,le.trans lt.le⟩
termination_by coreSize p b

lemma entry (n : ℕ) (M : BlockDecompModel n) (i j : ℕ)
    (hi : i < M.numSpecht) (hj : j < M.numSimple) :
    M.decompMat i j ≤ M.spechtDim i ∧ M.decompMat i j * M.decompMat i j ≤ fact n := by
  have h : M.decompMat i j ≤ M.spechtDim i := by
    rw [M.dim_eq i hi, sn]
    exact (Nat.le_mul_of_pos_right _ (M.simpleDim_pos j hj)).trans
      (single_le_sum (f := fun k => M.decompMat i k * M.simpleDim k)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
  have s := M.sum_sq_le
  rw [sn] at s
  exact ⟨h, (Nat.mul_le_mul h h).trans ((single_le_sum
    (f := fun k => M.spechtDim k * M.spechtDim k)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans s)⟩

lemma factorial (n : ℕ) : fact n = n.factorial := by
  induction n <;> simp_all [fact, Nat.factorial]


lemma choose (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k <;> simp [binom, Nat.choose_succ_succ, ih]

lemma central (n : ℕ) : (2*n).choose n ≤ (n+1).factorial := by
  by_cases h : 6 ≤ n
  · apply (Nat.choose_le_two_pow _ _).trans
    rw [pow_mul]
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ, Nat.factorial_succ (n+1), mul_comm _ (2^2)]
      exact Nat.mul_le_mul (by omega) ih
  · interval_cases n <;> decide

lemma hookDim (n r : ℕ) (hr : r < n+2) :
    (n+1).choose r = sumNat (n+1) (fun s => weightOneDecomp r s * n.choose s) := by
  rw [sn]
  cases r with
  | zero =>
    simp [weightOneDecomp, ite_mul, sum_ite_eq]
  | succ r =>
    have e (s : ℕ) : weightOneDecomp (r+1) s * n.choose s =
        (if r = s then n.choose s else 0) + (if r+1 = s then n.choose s else 0) := by
      unfold weightOneDecomp
      split_ifs <;> simp_all
    simp only [e, sum_add_distrib, sum_ite_eq, mem_range, Nat.choose_succ_succ,
      if_pos (show r < n+1 by omega)]
    split
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (show n < r+1 by omega)]

def hook (n : ℕ) : BlockDecompModel (n+2) where
  numSpecht := n+2
  numSimple := n+1
  spechtDim := (n+1).choose
  simpleDim := n.choose
  decompMat := weightOneDecomp
  simpleDim_pos := fun j hj => Nat.choose_pos (by omega)
  dim_eq := hookDim n
  sum_sq_le := by
    rw [sn, factorial]
    simp only [← sq, Nat.sum_range_choose_sq]
    exact central (n+1)

def four : BlockDecompModel 4 where
  numSpecht := 5
  numSimple := 2
  spechtDim := s4SpechtDim
  simpleDim := s4SimpleDim
  decompMat := s4Decomp
  simpleDim_pos := by intro j hj; interval_cases j <;> decide
  dim_eq := by intro i hi; interval_cases i <;> decide
  sum_sq_le := by decide

def five : BlockDecompModel 5 where
  numSpecht := 5
  numSimple := 2
  spechtDim := s5SpechtDim
  simpleDim := s5SimpleDim
  decompMat := s5Decomp
  simpleDim_pos := by intro j hj; interval_cases j <;> decide
  dim_eq := by intro i hi; interval_cases i <;> decide
  sum_sq_le := by decide

end OMA.Aux_mo_392180
open OMA.Aux_mo_392180

theorem OMA.solution : type_of% @OMA.S_mo_392180.main := by
  refine ⟨fun p b => ⟨beta p b, pos p b, twice p b⟩, shift, swap, ?_, ?_, entry, ?_,
    rfl, ?_, by decide, ?_, ?_, ?_⟩
  · intro p w b hp hw
    obtain ⟨c,hc,hr,hle⟩ := terminate p w hp hw b
    have H := bound p w c hw hr
    refine ⟨c,hc,hr,hle,?_,Nat.add_le_add_right H _⟩
    rw [← sharp]
    omega
  · exact fun p w _ hw => ⟨reduced p w hw, sharp p w⟩
  · intro p w n b M _ hw hr he i j hi hj
    apply (entry n M i j hi hj).2.trans
    rw [factorial, factorial]
    apply Nat.factorial_le
    rw [he]
    exact Nat.add_le_add_right (bound p w b hw hr) _
  · intro p hp
    constructor
    · have h := sharp p 1
      norm_num at h
      simp [scopesBlockBound, h]
    · obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2, by omega⟩
      refine ⟨hook n,rfl,rfl,?_,?_,fun _ _ => rfl,?_,rfl⟩
      · intro r _
        exact (choose (n+1) r).symm
      · intro s _
        exact (choose n s).symm
      · intro r s
        change weightOneDecomp r s ≤ 1
        unfold weightOneDecomp
        split <;> decide
  · intro b h
    exact (bound 2 2 b (by decide) h).trans (by decide)
  · refine ⟨four,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i j hi hj
    interval_cases i <;> interval_cases j <;> decide
  · refine ⟨five,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
    intro i j hi hj
    interval_cases i <;> interval_cases j <;> decide


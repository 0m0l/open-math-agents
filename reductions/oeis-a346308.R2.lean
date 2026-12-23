import OMAStatements.S_oeis_a346308

/-!
# A346308 via signed and absolute Cesàro means

Write C(m) for the number of common terms strictly below m. The counting
error is C(m) - m/√6. Separate the growth of its absolute average from a
recurrence question for its signed average. Together they force arbitrarily
large errors of either sign; monotone inversion gives the same conclusion
for the errors in the original problem.

An exact rank match need not follow merely from crossing zero in a sequence
of integers with jumps of size two. The second step uses a bounded window
around an upcrossing of the counting error. The radius 117 is due to
@jh005479-sudo (board #895801 and #898125). The signed-average approach
was suggested by the analysis in board #1498930.

Source: https://oeis.org/A346308
-/

namespace OMA.R_oeis_a346308_R2

open OMA.S_oeis_a346308 Real Finset
open scoped Classical

/-- Unconditional escape of the mean absolute counting error. -/
def H1 : Prop :=
  let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
  ∀ A : ℝ, ∃ B : ℕ, ∀ N ≥ B, A * N <
    ∑ n ∈ range N, |(C n:ℝ) - n * (1/√6)|

/-- Near an upcrossing the two mechanical words have a joint hit of equal rank. -/
def H2 : Prop :=
  let P := fun m => InBeatty (√2) m ∧ InBeatty (√3) m
  let C := Nat.count P
  let F := fun n : ℕ => ⌊(n:ℝ)*(1/√6)⌋
  ∀ n m : ℕ, 117 ≤ n → n < m → (C n:ℤ) < F n → F m < C m →
    ∃ j, n ≤ j+117 ∧ P j ∧ F j = C j ∧ F (j+1) = C j + 1

/-- A bounded subsequence for the signed averages. -/
def H3 : Prop :=
  let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
  ∃ K : ℝ, ∀ N : ℕ, ∃ M > N, |∑ n ∈ range M, ((C n:ℝ) - n * (1/√6))| ≤ (M:ℝ)*K

lemma event_iff {x : ℝ} (hx : 0 < x) (hirr : Irrational x) (n : ℕ) :
    InBeatty x n ↔ ⌊(n:ℝ)*(1/x)⌋ < ⌊((n:ℝ)+1)*(1/x)⌋ := by
  simp only [← div_eq_mul_one_div]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨h₁,h₂⟩ := (Nat.floor_eq_iff (show 0 ≤ (k:ℝ)*x by positivity)).mp he.symm
    have ht : n < (k:ℝ)*x := h₁.lt_of_ne ((hirr.natCast_mul hk.ne').ne_nat n).symm
    have h₃ := Int.floor_lt.mpr ((div_lt_iff₀ hx).mpr ht : (n:ℝ)/x < ((k:ℤ):ℝ))
    have h₄ := Int.le_floor.mpr ((le_div_iff₀ hx).mpr h₂.le : ((k:ℤ):ℝ) ≤ ((n:ℝ)+1)/x)
    exact h₃.trans_le h₄
  · intro h
    let l := ⌊((n:ℝ)+1)/x⌋
    have hl : (n:ℝ)/x < (l:ℝ) := Int.floor_lt.mp h
    have hk : 0 < l := by
      have : 0 < (l:ℝ) := lt_of_le_of_lt (by positivity) hl
      exact_mod_cast this
    let k := l.toNat
    have kk : 0 < k := by omega
    have e : (k:ℝ) = (l:ℝ) := by exact_mod_cast (show (k:ℤ)=l by omega)
    have u : (k:ℝ)*x ≤ n+1 := (le_div_iff₀ hx).mp (e.le.trans (Int.floor_le _))
    refine ⟨k,kk,((Nat.floor_eq_iff (by positivity : 0 ≤ (k:ℝ)*x)).mpr ⟨?_,?_⟩).symm⟩
    · rw [e]; exact ((div_lt_iff₀ hx).mp hl).le
    · exact u.lt_of_ne (by simpa using (hirr.natCast_mul kk.ne').ne_nat (n+1))

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a346308.main := by
  intro abs_growth crossing hr
  let hit (m : ℕ) := InBeatty (√2) m ∧ InBeatty (√3) m
  let cnt := Nat.count hit
  let γ := 1/√6
  let gap := fun n : ℕ => (cnt n:ℝ) - n*γ
  let refCount := fun n : ℕ => ⌊(n:ℝ)*γ⌋
  let Meet := fun n : ℕ => hit n ∧ refCount n = cnt n ∧ refCount (n+1) = cnt n + 1
  have irr6 : Irrational (√6) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (6 : ℕ) by decide +kernel))
  have a_eq (j : ℕ) : a (j+1) = Nat.nth hit j := by
    unfold a
    rw [Nat.add_sub_cancel]
  change ∀ A : ℝ, ∃ B : ℕ, ∀ N ≥ B, A * N < ∑ n ∈ range N, |gap n| at abs_growth
  change ∃ K : ℝ, ∀ N : ℕ, ∃ M > N, |∑ n ∈ range M, gap n| ≤ M*K at hr
  have signs (B : ℝ) : (∃ n, gap n < -B) ∧ ∃ n, B < gap n := by
    obtain ⟨K,hK⟩ := hr
    obtain ⟨L,hL⟩ := abs_growth (2*|B| + K)
    obtain ⟨M,hM,h⟩ := hK L
    specialize hL M hM.le
    constructor
    · by_contra! hu
      have h' := Finset.sum_le_sum (s := range M)
        (f := fun n => |gap n|) (g := fun n => gap n + 2*|B|) (by
          intro n _
          apply abs_le.mpr
          constructor <;> linarith [hu n,le_abs_self B,abs_nonneg B])
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h'
      linarith [(abs_le.mp h).2]
    · by_contra! hu
      have h' := Finset.sum_le_sum (s := range M)
        (f := fun n => |gap n|) (g := fun n => 2*|B| - gap n) (by
          intro n _
          apply abs_le.mpr
          constructor <;> linarith [hu n,le_abs_self B,abs_nonneg B])
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h'
      linarith [(abs_le.mp h).1]
  have gamma_pos : 0 < γ := by unfold γ; positivity
  have sq6_gt : 2 < √6 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (6:ℝ) by norm_num),
      Real.sqrt_nonneg 6]

  have hit_infinite : (Set.ofPred hit).Infinite := by
    intro hf
    obtain ⟨n,hn⟩ := (signs hf.toFinset.card).2
    have hu : cnt n ≤ hf.toFinset.card := Nat.count_le_card hf n
    unfold gap at hn
    linarith [show (cnt n:ℝ) ≤ hf.toFinset.card by exact_mod_cast hu,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) gamma_pos.le]

  have unbounded_below (B : ℤ) : ∃ n : ℕ, 0 < n ∧ d n < B := by
    obtain ⟨n,hn⟩ := (signs (|(B:ℝ)|+2)).2
    unfold gap γ at hn
    have h₁ : 0 < cnt n := by
      have : 0 < (cnt n:ℝ) := by
        linarith [abs_nonneg (B:ℝ),
        show 0 ≤ (n:ℝ)*(1/√6) by positivity]
      exact_mod_cast this
    let j := cnt n - 1
    have e : cnt n = j+1 := by omega
    have hx : a (cnt n) < n := by
      rw [e,a_eq]
      exact Nat.nth_lt_of_lt_count (show j < cnt n by omega)
    have hy : |(B:ℝ)|+2+(n:ℝ)/√6 < cnt n := by rw [div_eq_mul_one_div]; linarith
    have hz := (div_lt_iff₀ (by positivity : 0 < √6)).mp
      (show (n:ℝ)/√6 < cnt n - (|(B:ℝ)|+2) by linarith)
    refine ⟨cnt n,h₁,?_⟩
    unfold d
    have ha : (a (cnt n):ℤ) - B < ⌊(cnt n:ℝ)*√6⌋ := by
      have ht := Int.lt_floor_add_one ((cnt n:ℝ)*√6)
      have t : (a (cnt n):ℝ) - B < (⌊(cnt n:ℝ)*√6⌋:ℝ) := by
        have u : (a (cnt n):ℝ) < n := by exact_mod_cast hx
        nlinarith [neg_le_abs (B:ℝ),abs_nonneg (B:ℝ),sq6_gt]
      exact_mod_cast t
    omega

  have unbounded_above (B : ℤ) : ∃ n : ℕ, 0 < n ∧ B < d n := by
    obtain ⟨n,hn⟩ := (signs (|(B:ℝ)|+2)).1
    unfold gap γ at hn
    have hx : n ≤ a (cnt n+1) := by
      rw [a_eq]
      exact Nat.le_nth_count (hit_infinite) n
    have hy : (cnt n:ℝ) + (|(B:ℝ)|+2) < (n:ℝ)/√6 := by rw [div_eq_mul_one_div]; linarith
    have hz := (lt_div_iff₀ (by positivity : 0 < √6)).mp hy
    refine ⟨cnt n+1,by omega,?_⟩
    unfold d
    have t : (B:ℝ) + (⌊((cnt n+1 : ℕ):ℝ)*√6⌋:ℝ) < a (cnt n+1) := by
      have ht := Int.floor_le (((cnt n+1:ℕ):ℝ)*√6)
      have u : (n:ℝ) ≤ a (cnt n +1) := by exact_mod_cast hx
      push_cast at ht ⊢
      nlinarith [le_abs_self (B:ℝ),abs_nonneg (B:ℝ),sq6_gt]
    exact lt_sub_iff_add_lt.mpr (by exact_mod_cast t)
  have neg_after (N : ℕ) :
      ∃ n > N, (cnt n:ℤ) < refCount n := by
    obtain ⟨n,hn⟩ := (signs (N+1 : ℝ)).1
    unfold gap at hn
    have hc : 0 ≤ (cnt n:ℝ) := by positivity
    have hg : γ ≤ 1 := by
      unfold γ
      rw [div_le_iff₀ (by positivity)]
      linarith [sq6_gt]
    refine ⟨n,?_,?_⟩
    · have : (N:ℝ) < n := by
        linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)]
      exact_mod_cast this
    · have : (cnt n:ℝ) < (⌊(n:ℝ)*γ⌋:ℝ) := by
        linarith [Int.lt_floor_add_one ((n:ℝ)*γ),Nat.cast_nonneg (α:=ℝ) N]
      unfold refCount
      exact_mod_cast this

  have pos_after (N : ℕ) :
      ∃ n > N, refCount n < (cnt n:ℤ) := by
    obtain ⟨n,hn⟩ := (signs (N : ℝ)).2
    unfold gap at hn
    refine ⟨n,?_,?_⟩
    · have hl : cnt n ≤ n := Nat.count_le hit
      have : (N:ℝ) < n := by
        linarith [show (cnt n:ℝ) ≤ n by exact_mod_cast hl,
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) gamma_pos.le]
      exact_mod_cast this
    · have : (⌊(n:ℝ)*γ⌋:ℝ) < cnt n := by
        linarith [Int.floor_le ((n:ℝ)*γ),Nat.cast_nonneg (α:=ℝ) N]
      unfold refCount
      exact_mod_cast this

  have meet_after (N : ℕ) : ∃ j > N, Meet j := by
    obtain ⟨n,hn,hl⟩ := neg_after (N+117)
    obtain ⟨m,hm,hu⟩ := pos_after n
    obtain ⟨j,hj,H⟩ := crossing n m (by omega) hm hl hu
    exact ⟨j,by omega,H⟩

  have match_exact {j : ℕ} (h : Meet j) : d (cnt j+1) = 0 := by
    obtain ⟨hp,hl,hu⟩ := h
    have ha : a (cnt j+1) = j := (a_eq _).trans (Nat.nth_count hp)
    let k := cnt j+1
    have hk : 0 < k := Nat.succ_pos _
    have h₁ : (j:ℝ) < k * √6 := by
      rw [← div_lt_iff₀ (by positivity : 0 < √6),div_eq_mul_one_div]
      have hy := Int.lt_floor_add_one ((j:ℝ)*γ)
      unfold refCount at hl
      rw [hl] at hy
      simpa [k,γ] using hy
    have h₂ : (k:ℝ)*√6 < j+1 := by
      have hy := Int.floor_le (((j+1:ℕ):ℝ)*γ)
      unfold refCount at hu
      rw [hu] at hy
      have hle : (k:ℝ)*√6 ≤ ((j+1:ℕ):ℝ) := by
        rw [← le_div_iff₀ (by positivity : 0 < √6),div_eq_mul_one_div]
        simpa [k,γ] using hy
      have hlt := hle.lt_of_ne ((irr6.natCast_mul hk.ne').ne_nat (j+1))
      simpa using hlt
    have h₃ : ⌊(k:ℝ) * √6⌋ = (j:ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro h₁.le h₂)
    unfold d
    rw [ha,h₃,sub_self]

  have many_matches : {n : ℕ | 0 < n ∧ d n = 0}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨j,hj,h⟩ := meet_after (3*N)
    refine ⟨cnt j+1,⟨by omega,match_exact h⟩,?_⟩
    have hs : 1 < 3*γ := by
      unfold γ
      rw [← div_eq_mul_one_div,lt_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
    have ht := Int.lt_floor_add_one ((j:ℝ)*γ)
    have h' := h.2.1
    unfold refCount at h'
    rw [h'] at ht
    have u : (3:ℝ)*N < j := by exact_mod_cast hj
    have hf : (N:ℝ) < ((cnt j+1:ℕ):ℝ) := by
      push_cast at ht ⊢
      linarith [mul_lt_mul_of_pos_right u gamma_pos,
        mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg (α:=ℝ) N)]
    exact_mod_cast hf
  exact ⟨unbounded_below,unbounded_above,many_matches⟩

end OMA.R_oeis_a346308_R2


import OMAStatements.S_mo_269876

/-!
The exact criterion only uses histories of positive probability. In
finite dimension one can check the linear identities on short histories.
The statistical test compares the best possible homogeneous likelihood
with a single sequential alternative, so we can charge the mass of
first-alarm prefixes to their disjoint alternative masses.
-/

open Finset OMA.S_mo_269876

namespace RandomClock
noncomputable section

variable {S G : Type}

private lemma like_nn [Fintype S] {Q : Predictor S} (hQ : Valid Q) (h : List S) :
    0 ≤ like Q h := by
  induction h with
  | nil => simp [like]
  | cons i h ih => exact mul_nonneg ih ((hQ h).1 i)

private lemma row_le [Fintype S] {p : S → ℝ} (hp : Row p) (i : S) : p i ≤ 1 :=
  (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

private lemma mix_ok [Fintype S] [Fintype G] {K : G → Kernel S} {w : S → G → ℝ}
    (hK : ∀ g, MatrixLaw (K g)) (hw : ∀ i, Row (w i)) : MatrixLaw (mix K w) := by
  intro i
  refine ⟨fun j => sum_nonneg fun g _ => mul_nonneg ((hw i).1 g) ((hK g i).1 j),?_⟩
  unfold mix
  rw [sum_comm]
  simp_rw [← mul_sum, fun g => (hK g i).2, mul_one]
  exact (hw i).2

private lemma gaps (S G : Type) [Fintype S] [Fintype G] (π : S → ℝ) (K : G → Kernel S)
    (W : List S → S → G → ℝ) (hπ : Row π) (hK : ∀ g, MatrixLaw (K g))
    (hw : ∀ h i, Row (W h i)) :
    Valid (observed π K W) ∧
    (∀ P, Follows (observed π K W) P ↔
      ∀ h i, 0 < like (observed π K W) (i::h) → mix K (W h) i = P i) ∧
    (∀ w, (∀ h, W h = w) → MatrixLaw (mix K w) ∧
      Follows (observed π K W) (mix K w)) := by
  have hv : Valid (observed π K W) := by
    rintro (_ | ⟨i,h⟩)
    · exact hπ
    · exact mix_ok hK (hw h) i
  refine ⟨hv, ?_, ?_⟩
  · intro P
    constructor
    · intro h H i hp
      funext j
      exact mul_left_cancel₀ hp.ne' (h H i j)
    · intro h H i j
      rw [like, observed]
      rcases (like_nn hv (i::H)).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [h H i hpos]
  · intro w h
    refine ⟨mix_ok hK (h [] ▸ hw []), ?_⟩
    intro H i j
    rw [like, observed, h]

section Reach
variable {d : ℕ} (v : Fin d → ℝ) (T : S → Module.End ℝ (Fin d → ℝ))

private def reach (r : ℕ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ {x | ∃ h : List S, h.length < r ∧ state v T h = x}

private lemma stable : ∃ k ≤ d, reach v T (k+1) ≤ reach v T k := by
  have hm (r : ℕ) : reach v T r ≤ reach v T (r+1) := by
    apply Submodule.span_mono
    rintro _ ⟨h,hh,rfl⟩
    exact ⟨h,by omega,rfl⟩
  by_contra! hn
  have hd (r : ℕ) (hr : r ≤ d+1) :
      r ≤ Module.finrank ℝ (reach v T r) := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
        (hm r) (hn r (by omega)))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hlt)
  have hh := (hd (d+1) le_rfl).trans (Submodule.finrank_le _)
  rw [Module.finrank_pi, Fintype.card_fin] at hh
  omega

private lemma finite_check {Q : Predictor S} (P : Kernel S) (d : ℕ) (hq : LinearLaw d Q) :
    Follows Q P ↔ ∀ h : List S, h.length < d → ∀ i j,
      like Q (j::i::h) = like Q (i::h) * P i j := by
  refine ⟨fun H h _ => H h, ?_⟩
  intro H w i j
  obtain ⟨v,T,l,hl⟩ := hq
  obtain ⟨k,hk,hs⟩ := stable v T
  have hmem (h : List S) : state v T h ∈ reach v T k := by
    induction h with
    | nil =>
      exact hs (Submodule.subset_span
        (show state v T [] ∈ {x | ∃ h : List S, h.length < k+1 ∧ state v T h = x}
          from ⟨[],Nat.zero_lt_succ _,rfl⟩))
    | cons a h ih =>
      have hsub : reach v T k ≤ (reach v T (k+1)).comap (T a) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨b,hb,rfl⟩
        exact Submodule.subset_span
          (show T a (state v T b) ∈ {x | ∃ h : List S, h.length < k+1 ∧ state v T h = x}
            from ⟨a::b,Nat.succ_lt_succ hb,rfl⟩)
      exact hs (hsub ih)
  let L := (l.comp (T j)).comp (T i) - (P i j) • (l.comp (T i))
  have hsub : reach v T k ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,hh,rfl⟩
    have he := H h (hh.trans_le hk) i j
    rw [hl,hl,state,state,mul_comm] at he
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr he)
  rw [hl,hl,state,state,mul_comm]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hsub (hmem w)))

end Reach

section Estimate

variable [Fintype S] [DecidableEq S]

private lemma empirical_ok (h : List S) : MatrixLaw (empirical h) := by
  intro i
  by_cases hz : (∑ j, (visits h i j:ℝ)) = 0
  · constructor
    · intro j
      simp [empirical,hz]
      split <;> norm_num
    · simp [empirical,hz]
  · constructor
    · intro j
      simp only [empirical,if_neg hz]
      positivity
    · simp only [empirical,if_neg hz,← sum_div]
      exact div_self hz

private lemma power_bound (n : ℕ) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    z^n ≤ ((n:ℝ)/t)^n * Real.exp (t*z-n) := by
  by_cases hn : n = 0
  · simpa [hn] using Real.one_le_exp (mul_nonneg ht.le hz)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have he : z ≤ n/t * Real.exp (t*z/n - 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    rw [sub_add_cancel]
    exact le_of_eq (by field_simp)
  have h := pow_le_pow_left₀ hz he n
  rw [mul_pow, ← Real.exp_nat_mul, mul_sub, mul_div_cancel₀ _ hn'.ne', mul_one] at h
  exact h

private lemma row_max {P : Kernel S} (hP : MatrixLaw P) (h : List S) (i : S) :
    ∏ j, P i j ^ visits h i j ≤ ∏ j, empirical h i j ^ visits h i j := by
  let t := ∑ j, (visits h i j:ℝ)
  have ht : 0 ≤ t := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases ht.eq_or_lt with hz | hp
  · have h0 (j : S) : visits h i j = 0 := by
      apply Nat.cast_eq_zero (R := ℝ) |>.mp
      exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.cast_nonneg _)).mp hz.symm j (mem_univ _)
    simp [h0]
  · have he : ∑ j, (t*P i j - (visits h i j:ℝ)) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, (hP i).2, mul_one]
      exact sub_self t
    have hb := prod_le_prod (s := univ) (fun j _ => pow_nonneg ((hP i).1 j) (visits h i j))
      (fun j _ => power_bound (visits h i j) ((hP i).1 j) hp)
    rw [prod_mul_distrib, ← Real.exp_sum, he, Real.exp_zero, mul_one] at hb
    simpa only [empirical, show (∑ j, (visits h i j:ℝ)) ≠ 0 from hp.ne', if_false] using hb

private def condLike (P : Kernel S) (h : List S) := ∏ i, ∏ j, P i j ^ visits h i j

private def initial (π : S → ℝ) : List S → ℝ
  | [] => 1
  | [i] => π i
  | _ :: i :: h => initial π (i::h)

private lemma cond_step (P : Kernel S) (h : List S) (i j : S) :
    condLike P (j::i::h) = condLike P (i::h) * P i j := by
  simp only [condLike, visits, pow_add, pow_ite, pow_one, pow_zero, prod_mul_distrib]
  congr 1
  have hi (a : S) :
      (∏ b, if a = i ∧ b = j then P a b else 1) = if a = i then P a j else 1 := by
    by_cases he : a = i <;> simp [he]
  simp_rw [hi]
  simp

private lemma lik_eq (π : S → ℝ) (P : Kernel S) (h : List S) :
    like (markov π P) h = initial π h * condLike P h := by
  induction h with
  | nil => simp [like,initial,condLike,visits]
  | cons j h ih =>
    cases h with
    | nil => simp [like,initial,condLike,visits,markov]
    | cons i h => rw [like,markov,initial,cond_step,ih,mul_assoc]

omit [DecidableEq S] in
private lemma initial_range {π : S → ℝ} (hπ : Row π) (h : List S) :
    0 ≤ initial π h ∧ initial π h ≤ 1 := by
  induction h with
  | nil => simp [initial]
  | cons j h ih =>
    cases h with
    | nil => exact ⟨hπ.1 j,row_le hπ j⟩
    | cons i h => exact ih

private lemma mle {π : S → ℝ} {P : Kernel S} (hπ : Row π) (hP : MatrixLaw P) (h : List S) :
    MatrixLaw (empirical h) ∧
    like (markov π P) h ≤ like (markov π (empirical h)) h ∧
    like (markov π (empirical h)) h ≤ fit h := by
  rw [lik_eq, lik_eq]
  obtain ⟨hn,hu⟩ := initial_range hπ h
  refine ⟨empirical_ok h,mul_le_mul_of_nonneg_left ?_ hn, mul_le_of_le_one_left ?_ hu⟩
  · exact prod_le_prod (fun i _ => prod_nonneg fun j _ => pow_nonneg ((hP i).1 j) _)
      (fun i _ => row_max hP h i)
  · exact prod_nonneg fun i _ => prod_nonneg fun j _ =>
      pow_nonneg ((empirical_ok h i).1 j) _

omit [DecidableEq S] in
private lemma valid_markov {π : S → ℝ} {P : Kernel S} (hπ : Row π) (hP : MatrixLaw P) :
    Valid (markov π P) := by
  rintro (_ | ⟨i,h⟩)
  · exact hπ
  · exact hP i

omit [DecidableEq S] in
private lemma compare {R U : Predictor S} (hR : Valid R) (hU : Valid U)
    {c : ℝ} (hc : 1 ≤ c) (h : ∀ h i, R h i ≤ c * U h i) (w : List S) :
    like R w ≤ c^w.length * like U w := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  induction w with
  | nil => simp [like]
  | cons i w ih =>
    rw [like,like,List.length_cons,pow_succ]
    apply (mul_le_mul ih (h _ _) ((hR w).1 _) (mul_nonneg (pow_nonneg hc0 _)
      (like_nn hU _))).trans
    exact le_of_eq (by ring)

private lemma control {π : S → ℝ} {P : Kernel S} (hπ : Row π) (hP : MatrixLaw P)
    {R Q : Predictor S} (hR : Valid R) (hQ : Valid Q)
    {c α : ℝ} (hc : 1 ≤ c) (hα : 0 ≤ α) (h : ∀ h i, R h i ≤ c * markov π P h i)
    (N : ℕ) (w : List S) : alarm R Q α N w ≤ c^(w.length+N) * α * like Q w := by
  have hc0 := zero_le_one.trans hc
  have hstop (k : ℕ) (v : List S) (e : fit v ≤ α * like Q v) :
      like R v ≤ c^(v.length+k) * α * like Q v := by
    obtain ⟨_,h₁,h₂⟩ := mle hπ hP v
    rw [mul_assoc]
    exact (compare hR (valid_markov hπ hP) hc h v).trans (mul_le_mul
      (pow_le_pow_right₀ hc (Nat.le_add_right _ _)) (h₁.trans (h₂.trans e))
      (like_nn (valid_markov hπ hP) _) (pow_nonneg hc0 _))
  induction N generalizing w with
  | zero =>
    rw [alarm]
    split
    · exact hstop _ _ ‹_›
    · exact mul_nonneg (mul_nonneg (pow_nonneg hc0 _) hα) (like_nn hQ _)
  | succ N ih =>
    rw [alarm]
    split
    · exact hstop _ _ ‹_›
    apply (sum_le_sum fun i _ => ih (i::w)).trans
    simp only [List.length_cons, like, show w.length+1+N = w.length+(N+1) by omega,
      ← mul_sum, (hQ w).2, mul_one, le_refl]

omit [DecidableEq S] in
private lemma mass {R : Predictor S} (hR : Valid R) (h : List S) :
    ∑ i, like R (i::h) = like R h := by
  simp only [like, ← mul_sum,(hR h).2,mul_one]

private lemma additive {R U Q : Predictor S} (hR : Valid R) (hU : Valid U)
    {ε α : ℝ} (hε : 0 ≤ ε)
    (h : ∀ h, (∑ i, max (R h i - U h i) 0) ≤ ε)
    (N : ℕ) (w : List S) :
    alarm R Q α N w ≤ alarm U Q α N w + max (like R w - like U w) 0 + N*ε*like R w := by
  have hstop (k : ℕ) (v : List S) :
      like R v ≤ like U v + max (like R v - like U v) 0 + k*ε*like R v := by
    have ht : 0 ≤ (k:ℝ)*ε*like R v :=
      mul_nonneg (by positivity) (like_nn hR _)
    linarith [le_max_left (like R v - like U v) 0]
  induction N generalizing w with
  | zero =>
    rw [alarm,alarm]
    split
    · exact hstop _ _
    · simp
  | succ N ih =>
    rw [alarm,alarm]
    split
    · exact hstop _ _
    let b := max (like R w - like U w) 0
    have hb : 0 ≤ b := le_max_right _ _
    have step (i : S) : max (like R (i::w) - like U (i::w)) 0 ≤
        like R w * max (R w i - U w i) 0 + b * U w i := by
      apply max_le
      · rw [like,like]
        have h₁ := mul_le_mul_of_nonneg_left (le_max_left (R w i - U w i) 0) (like_nn hR w)
        have h₂ := mul_le_mul_of_nonneg_right (le_max_left (like R w - like U w) 0) ((hU w).1 i)
        unfold b
        linarith only [h₁,h₂]
      · exact add_nonneg (mul_nonneg (like_nn hR _) (le_max_right _ _))
          (mul_nonneg hb ((hU w).1 _))
    have he := sum_le_sum (s := univ) (fun i _ => step i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hU w).2, mul_one] at he
    apply (sum_le_sum (s := univ) (fun i _ => ih (i::w))).trans
    rw [sum_add_distrib,sum_add_distrib, ← mul_sum, mass hR, Nat.cast_succ]
    unfold b at he
    linarith only [he,mul_le_mul_of_nonneg_left (h w) (like_nn hR w)]

private lemma power {R Q : Predictor S} (hR : Valid R) (α : ℝ)
    (N : ℕ) (w : List S) (h : ∀ v : List S, v.length = w.length + N →
      0 < like R v → fit v ≤ α * like Q v) :
    alarm R Q α N w = like R w := by
  induction N generalizing w with
  | zero =>
    rw [alarm]
    split
    · rfl
    · have hn : ¬0 < like R w := fun hp => ‹¬_› (h w (by simp) hp)
      exact le_antisymm (like_nn hR _) (le_of_not_gt hn)
  | succ N ih =>
    rw [alarm]
    split
    · rfl
    refine Eq.trans ?_ (mass hR w)
    apply sum_congr rfl
    intro i _
    apply ih
    intro v hv
    apply h
    simp only [List.length_cons] at hv
    omega

private lemma validation (S : Type) [Fintype S] [DecidableEq S] (π : S → ℝ) (P : Kernel S)
    (hπ : Row π) (hP : MatrixLaw P) (Q : Predictor S) (α : ℝ) (N : ℕ)
    (hQ : Valid Q) (hα : 0 ≤ α) :
    alarm (markov π P) Q α N [] ≤ α ∧
    (∀ (R : Predictor S) (ε : ℝ), Valid R → 0 ≤ ε →
      (∀ h, (∑ i, max (R h i - markov π P h i) 0) ≤ ε) →
      alarm R Q α N [] ≤ α + N*ε) ∧
    ∀ (R : Predictor S) (c : ℝ), Valid R → 1 ≤ c →
      (∀ h i, R h i ≤ c * markov π P h i) → alarm R Q α N [] ≤ c^N * α := by
  have hu : alarm (markov π P) Q α N [] ≤ α := by
    simpa [like] using control hπ hP (valid_markov hπ hP) hQ le_rfl hα
      (fun h i => by simp) N []
  refine ⟨hu,?_,?_⟩
  · intro R ε hR hε h
    have hi := additive (Q := Q) (α := α) hR (valid_markov hπ hP) hε h N []
    simp only [like,sub_self,max_self,add_zero,mul_one] at hi
    exact hi.trans (add_le_add_left hu _)
  · intro R c hR hc h
    simpa [like] using control hπ hP hR hQ hc hα h N []

end Estimate

private lemma phases (h : List Bool) (i : Bool) : Row (phase h i) := by
  cases h with
  | nil => norm_num [phase,Row,Fintype.sum_bool]
  | cons a h => cases a <;> cases i <;> norm_num [phase,Row,Fintype.sum_bool]

private lemma fair_signal (i j : Bool) : mix signal (fun _ => fair) i j = fair j := by
  cases i <;> cases j <;> norm_num [mix, signal, fair, Fintype.sum_bool]

private lemma alternates (a i j : Bool) (h : List Bool) :
    alternating (i::a::h) j = if j = !a then 1 else 0 := by
  cases i <;> cases j <;> cases a <;>
    norm_num [alternating, observed, mix, phase, signal, Fintype.sum_bool]

private lemma pair (i j : Bool) : like alternating [j,i] = 1/4 := by
  have hj : alternating [i] j = fair j := fair_signal i j
  have hi : alternating [] i = fair i := rfl
  rw [like,like,like,hj,hi]
  norm_num [fair]

private lemma no_chain : ¬ ∃ P, Follows alternating P := by
  rintro ⟨P,hP⟩
  have h₁ := hP [false] false false
  have h₂ := hP [true] false false
  rw [like,pair,alternates] at h₁ h₂
  norm_num at h₁ h₂
  linarith

private lemma skip (a b c : Bool) (h : List Bool) (hp : 0 < like alternating (a::b::c::h)) :
    a = !c ∧ like alternating (a::b::c::h) = like alternating (b::c::h) ∧
      0 < like alternating (b::c::h) := by
  rw [like,alternates] at hp ⊢
  split at hp <;> simp_all

private lemma quarters (a b : Bool) (h : List Bool) (i j : Bool) :
    visits (a::(!b)::(!a)::b::a::h) i j = visits (a::h) i j + 1 := by
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp only [visits, Bool.not_true, Bool.not_false, Bool.true_eq_false,
      Bool.false_eq_true, and_self, and_false, false_and, if_true, if_false,
      Nat.add_zero]

private lemma cycles (k : ℕ) (hk : 0 < k) (w : List Bool)
    (hw : w.length = 4*k+1) (hp : 0 < like alternating w) :
    (∀ i j, visits w i j = k) ∧ like alternating w = 1/4 := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    obtain ⟨a,b,c,d,e,h,rfl⟩ : ∃ a b c d e h, w = a::b::c::d::e::h := by
      match w with
      | a::b::c::d::e::h => exact ⟨a,b,c,d,e,h,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at hw <;> omega
    obtain ⟨ha,he₁,hp'⟩ := skip _ _ _ _ hp
    obtain ⟨hb,he₂,hp''⟩ := skip _ _ _ _ hp'
    obtain ⟨hc,he₃,hp'''⟩ := skip _ _ _ _ hp''
    subst c b
    simp only [Bool.not_not] at ha
    subst a
    simp only [List.length_cons] at hw
    constructor
    · intro i j
      rw [quarters]
      by_cases hk' : k = 0
      · have hh : h = [] := List.length_eq_zero_iff.mp (by omega)
        simp [hh,visits,hk']
      · have ht : 0 < like alternating (e::h) := by
          rw [like] at hp'''
          exact pos_of_mul_pos_left hp''' (by
            have hv : Valid alternating :=
              (gaps Bool Bool fair signal phase (by norm_num [Row,fair,Fintype.sum_bool])
                (by intro g i; cases g <;> cases i <;> norm_num [Row,signal,Fintype.sum_bool]) phases).1
            exact (hv _).1 _)
        rw [(ih (Nat.pos_of_ne_zero hk') (e::h) (by simp; omega) ht).1]
    · rw [he₁, he₂, he₃]
      cases h with
      | nil => exact pair _ _
      | cons f h =>
        obtain ⟨_,h4,hp4⟩ := skip _ _ _ _ hp'''
        rw [h4]
        simp only [List.length_cons] at hw
        exact (ih (by omega) (e::f::h) (by simp; omega) hp4).2

private lemma detect (k : ℕ) (hk : 0 < k) (h : List Bool)
    (hh : h.length = 4*k+1) (hp : 0 < like alternating h) :
    (∀ i j, visits h i j = k) ∧ empirical h = (fun _ => fair) ∧
    ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α → fit h ≤ α * like alternating h := by
  obtain ⟨hv,hl⟩ := cycles k hk h hh hp
  have he : empirical h = (fun _ => fair) := by
    funext i j
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    simp only [empirical,Fintype.sum_bool,hv,fair,if_neg (add_pos hk' hk').ne']
    field_simp
    ring
  refine ⟨hv,he,?_⟩
  intro α hα
  have hfit : fit h = (1/2:ℝ)^(4*k) := by
    simp only [fit,Fintype.prod_bool,he,fair,hv,Nat.mul_comm 4 k,pow_mul]
    ring
  rw [hfit,hl]
  linarith

end
end RandomClock

open RandomClock

theorem OMA.solution : type_of% @OMA.S_mo_269876.main := by
  have hsignal : ∀ g, MatrixLaw (signal g) := by
    intro g i
    cases g <;> cases i <;> norm_num [Row,signal,Fintype.sum_bool]
  have hf : Row fair := by norm_num [Row,fair,Fintype.sum_bool]
  have hv := (gaps Bool Bool fair signal phase hf hsignal phases).1
  refine ⟨gaps, fun _ _ P d => finite_check P d, ?_,
    hv, phases, ?_, pair, no_chain, ?_, detect⟩
  · intro S _ _ π P hπ hP
    exact ⟨mle hπ hP, validation _ _ _ hπ hP⟩
  · intro h i j
    rw [like,observed,fair_signal]
  · intro k hk α hα
    refine power hv α _ [] ?_
    intro h hh hp
    exact (detect k hk h (by simpa using hh) hp).2.2 α hα

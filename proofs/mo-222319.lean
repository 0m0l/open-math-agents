import OMAStatements.S_mo_222319

open OMA.S_mo_222319

namespace OMA.P_mo_222319

lemma phase_eq (j : ℕ) : phase j = if j % 4 < 2 then 1 else -1 := by
  unfold phase
  split
  · apply Even.neg_one_pow
    exact ⟨j / 4, by omega⟩
  · apply Odd.neg_one_pow
    exact ⟨j / 4, by omega⟩

lemma scale (a b c q z o : ℝ) (m : ℕ) :
    extend a b c (q*z) (q*o) m = q * extend a b c z o m := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    simp only [extend, scale a b c q z o n, scale a b c q z o (n+1)]
    ring

lemma mag_scale (a b c q z : ℝ) :
    firstMagnetic a b c (q*z) = q * firstMagnetic a b c z := by
  unfold firstMagnetic
  ring

lemma wigner_eq (a b c : ℕ) (m : ℕ) (ht : triangle a b c) :
    wigner a b c m = phase (a+b+c) *
      profile (decide ((a+b+c)%2=1)) a b c m := by
  by_cases h : (a+b+c)%2=0
  · have h' : ¬ (a+b+c)%2=1 := by omega
    simp only [wigner, h, if_true, zeroMagnetic, h', decide_false, profile,
      Bool.false_eq_true, if_false, mag_scale, scale]
    norm_num
  · have ho : (a+b+c)%2=1 := by omega
    have ha : 0 < a := by
      by_contra! ha
      have ha0 : a=0 := by omega
      subst a
      unfold triangle at ht
      simp at ht
      have he : b=c := by exact_mod_cast le_antisymm ht.2.1 ht.2.2
      omega
    have hl : (a-1+b+c)%2=0 := by omega
    have hr : (a+1+b+c)%2=0 := by omega
    have pl : phase (a-1+b+c)=phase (a+b+c) := by
      unfold phase
      congr 1
      omega
    have pr : phase (a+1+b+c) = -phase (a+b+c) := by
      unfold phase
      rw [show (a+1+b+c)/2=(a+b+c)/2+1 by omega, pow_succ]
      ring
    have castl : ((a-1 : ℕ) : ℝ) = (a:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    simp only [wigner, h, if_false, zeroMagnetic, hl, hr, if_true, ho,
      decide_true, profile, pl, pr, castl, Nat.cast_add, Nat.cast_one, mag_scale,
      Bool.true_eq, if_true]
    rw [← scale]
    congr 1
    · norm_num
    · norm_num only [one_ne_zero, if_false]
      unfold firstAngular
      ring

lemma gamma_cont (f : ℝ → ℝ) (x : ℝ) (hf : ContinuousAt f x) (hp : 0 < f x) :
    ContinuousAt (fun y => Real.Gamma (f y)) x := by
  exact (Real.differentiableAt_Gamma (fun n => by
    have hn : (0:ℝ) ≤ n := by positivity
    linarith)).continuousAt.comp hf

lemma amp_cont (a b x : ℝ) (ht : triangle a b x) :
    ContinuousAt (fun y => amplitude a b y) x := by
  obtain ⟨ha,hb,hc⟩ := ht
  have h1 : 0 < a+b+x-2*a+1 := by linarith
  have h2 : 0 < a+b+x-2*b+1 := by linarith
  have h3 : 0 < a+b+x-2*x+1 := by linarith
  have h4 : 0 < a+b+x+2 := by linarith
  have h5 : 0 < (a+b+x)/2+1 := by linarith
  have h6 : 0 < (a+b+x)/2-a+1 := by linarith
  have h7 : 0 < (a+b+x)/2-b+1 := by linarith
  have h8 : 0 < (a+b+x)/2-x+1 := by linarith
  unfold amplitude
  apply ContinuousAt.mul
  · apply ContinuousAt.sqrt
    apply ContinuousAt.div
    · exact ((gamma_cont (fun y => a+b+y-2*a+1) x (by fun_prop) h1).mul
        (gamma_cont (fun y => a+b+y-2*b+1) x (by fun_prop) h2)).mul
        (gamma_cont (fun y => a+b+y-2*y+1) x (by fun_prop) h3)
    · exact gamma_cont _ _ (by fun_prop) h4
    · exact (Real.Gamma_pos_of_pos h4).ne'
  · apply ContinuousAt.div
    · exact gamma_cont _ _ (by fun_prop) h5
    · exact ((gamma_cont (fun y => (a+b+y)/2-a+1) x (by fun_prop) h6).mul
        (gamma_cont (fun y => (a+b+y)/2-b+1) x (by fun_prop) h7)).mul
        (gamma_cont (fun y => (a+b+y)/2-y+1) x (by fun_prop) h8)
    · exact mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos h6).ne'
        (Real.Gamma_pos_of_pos h7).ne') (Real.Gamma_pos_of_pos h8).ne'

lemma weight_ne (b x t : ℝ) (ht : 0 ≤ t) (hb : t < b) (hx : t < x) :
    magneticWeight b x t ≠ 0 := by
  unfold magneticWeight
  apply ne_of_gt
  apply Real.sqrt_pos.2
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

lemma mag_cont (a b x : ℝ) (z : ℝ → ℝ) (hz : ContinuousAt z x)
    (hb : 0 < b) (hx : 0 < x) :
    ContinuousAt (fun y => firstMagnetic a b y (z y)) x := by
  unfold firstMagnetic
  apply ContinuousAt.div
  · unfold diagonal
    fun_prop
  · unfold magneticWeight
    fun_prop
  · exact mul_ne_zero (by norm_num) (weight_ne b x 0 le_rfl hb hx)

lemma extend_cont (a b x : ℝ) (z o : ℝ → ℝ) (hz : ContinuousAt z x)
    (ho : ContinuousAt o x) (m : ℕ) (hb : (m:ℝ) ≤ b) (hx : (m:ℝ) ≤ x) :
    ContinuousAt (fun y => extend a b y (z y) (o y) m) x := by
  match m with
  | 0 => exact hz
  | 1 => exact ho
  | n+2 =>
    push_cast at hb hx
    have hn : (n:ℝ) ≤ b := by linarith
    have hn' : (n:ℝ) ≤ x := by linarith
    have hs : ((n+1:ℕ):ℝ) ≤ b := by push_cast; linarith
    have hs' : ((n+1:ℕ):ℝ) ≤ x := by push_cast; linarith
    have h0 := extend_cont a b x z o hz ho n hn hn'
    have h1 := extend_cont a b x z o hz ho (n+1) hs hs'
    simp only [extend]
    apply ContinuousAt.div
    · unfold diagonal magneticWeight
      fun_prop
    · unfold magneticWeight
      fun_prop
    · apply weight_ne
      · positivity
      · linarith
      · linarith

end OMA.P_mo_222319

open OMA.P_mo_222319

theorem OMA.solution : type_of% @OMA.S_mo_222319.main := by
  constructor
  · intro a b c m ht hb hc
    dsimp only [branch]
    have hmod : (a+b+c)%4%2=(a+b+c)%2 := by omega
    rw [hmod]
    unfold signedWigner
    rw [wigner_eq a b c _ ht, phase_eq, ← mul_assoc]
    congr 1
    by_cases hm : m < 0
    · by_cases h : (a+b+c)%2=1
      · simp [hm, h, Odd.neg_one_pow (Nat.odd_iff.mpr h) (α := ℝ)]
      · have he : Even (a+b+c) := ⟨(a+b+c)/2, by omega⟩
        simp [hm, h, he.neg_one_pow (α := ℝ)]
    · simp [hm]
  · intro a b m odd x ha hb hx ht ho
    have hc := amp_cont a b x ht
    cases m with
    | zero =>
      cases odd <;> simp [profile, extend, hc, continuousAt_const]
    | succ n =>
      have hb' : 0 < b := by exact lt_of_lt_of_le (by positivity) hb
      have hx' : 0 < x := by exact lt_of_lt_of_le (by positivity) hx
      cases odd
      · simp only [profile, Bool.false_eq_true, if_false]
        exact extend_cont a b x _ _ hc (mag_cont a b x _ hc hb' hx') _ hb hx
      · obtain ⟨hl,hr⟩ := ho rfl
        have hcl := mag_cont (a-1) b x _ (amp_cont (a-1) b x hl) hb' hx'
        have hcr := mag_cont (a+1) b x _ (amp_cont (a+1) b x hr) hb' hx'
        have hca : ContinuousAt (fun y => firstAngular a b y
          (firstMagnetic (a-1) b y (amplitude (a-1) b y))
          (-firstMagnetic (a+1) b y (amplitude (a+1) b y))) x := by
          unfold firstAngular angularWeight
          fun_prop
        simp only [profile, Bool.true_eq, if_true]
        exact extend_cont a b x _ _ continuousAt_const hca _ hb hx

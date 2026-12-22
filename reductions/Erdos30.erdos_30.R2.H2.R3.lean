import OMAReductions.R_Erdos30_erdos_30_R2

-- Reduction Erdos30.erdos_30.R2.H2.R3 of step Erdos30.erdos_30.R2.H2
-- Credit: @bobjones523

/-! A lower-deficit and midpoint-curvature reduction for comparable-length Sidon splitting.
The finite Fibonacci walk forces a large positive addition defect to drop before the
square-length Lindström upper bound can be contradicted. -/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R3

open Filter

/-- A sufficiently large square interval loses at most a subpolynomial number of marks. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ n ≥ K,
    (n : ℝ) ≤ Erdos30.h (n^2) + (n : ℝ)^η

/-- Positive midpoint curvature is subpolynomial on three equally spaced radii,
where the initial radius and the common difference are comparable. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ s t : ℕ, K ≤ s → s ≤ t → t ≤ 2*s →
    2*(Erdos30.h ((s+t)^2) : ℝ) ≤
      Erdos30.h (s^2) + (Erdos30.h ((s+2*t)^2) : ℝ) + (s : ℝ)^η

section Auxiliary

private lemma walk_bounds (x : ℕ → ℕ) (a b : ℕ)
    (h0 : x 0 = a) (h1 : x 1 = b) (hab : a ≤ b) (hba : b ≤ 2*a)
    (hr : ∀ i, x (i+2) = x i + x (i+1)) :
    (∀ i, a ≤ x i ∧ x i ≤ x (i+1) ∧ x (i+1) ≤ 2*x i) ∧
    (∀ i, x i ≤ 2^i*a) ∧ (∀ k, 2^k*a ≤ x (2*k)) := by
  have order (i : ℕ) : a ≤ x i ∧ x i ≤ x (i+1) ∧ x (i+1) ≤ 2*x i := by
    induction i with
    | zero => simpa [h0,h1] using And.intro (le_refl a) (And.intro hab hba)
    | succ i ih => rw [show i+1+1=i+2 by omega,hr]; omega
  refine ⟨order,?_,?_⟩
  · intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      calc x (i+1) ≤ 2*x i := (order i).2.2
           _ ≤ 2*(2^i*a) := Nat.mul_le_mul_left 2 ih
           _ = 2^(i+1)*a := by ring
  · intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.mul_succ,hr,pow_succ]
      nlinarith only [ih,(order (2*k)).2.1]

private lemma finite_defect (F : ℕ → ℝ) (x : ℕ → ℕ) (N a b : ℕ) (S B : ℝ)
    (hx0 : x 0 = a) (hx1 : x 1 = b) (hr : ∀ i, x (i+2) = x i + x (i+1))
    (hapos : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ 2*a)
    (hbig : 16*a^2 ≤ x N) (hsmall : S ≤ 2*(a:ℝ)+2)
    (hseedA : 2 ≤ F a - a + S) (hseedB : 2 ≤ F b - b + S)
    (hB : 0 ≤ B)
    (hcurv : ∀ i, i < N → 2*F (x (i+2)) ≤ F (x i) + F (x (i+3)) + B)
    (hu : F (x N) ≤ x N + Real.sqrt (x N) + 1) :
    F (a+b) ≤ F a + F b + S + N*B := by
  let D (i : ℕ) := F (x (i+2)) - F (x i) - F (x (i+1))
  by_contra! bad
  have hD0 : S + N*B ≤ D 0 := by dsimp [D]; rw [hr 0,hx0,hx1]; linarith
  have drop (i : ℕ) (hi : i ≤ N) : D 0 ≤ D i + i*B := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have h := hcurv i (by omega)
      dsimp [D] at prev ⊢
      push_cast
      linarith
  have enough (i : ℕ) (hi : i ≤ N) : S ≤ D i := by
    have hle := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ N by exact_mod_cast hi) hB
    linarith [drop i hi]
  let W (i : ℕ) := F (x i) - x i + S
  have inv (i : ℕ) (hi : i ≤ N) : 2*(x i : ℝ) ≤ b*W i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases i with _|i
      · dsimp [W]; rw [hx0]
        have hb := mul_le_mul_of_nonneg_left hseedA (Nat.cast_nonneg b)
        have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
        linarith
      rcases i with _|i
      · dsimp [W]; rw [hx1]
        linarith [mul_le_mul_of_nonneg_left hseedB (Nat.cast_nonneg b)]
      have wstep : W i + W (i+1) ≤ W (i+2) := by
        have h := enough i (by omega)
        dsimp [W,D] at h ⊢
        rw [hr i] at h ⊢; push_cast
        linarith
      have hstep := mul_le_mul_of_nonneg_left wstep (Nat.cast_nonneg b)
      have hleft := ih i (by omega) (by omega)
      have hright := ih (i+1) (by omega) (by omega)
      calc 2*(x (i+2) : ℝ) = 2*(x i : ℝ) + 2*(x (i+1) : ℝ) := by rw [hr]; push_cast; ring
           _ ≤ b*W i + b*W (i+1) := add_le_add hleft hright
           _ ≤ b*W (i+2) := by linarith
  have hi := inv N le_rfl
  dsimp [W] at hi
  have hlow : (4:ℝ)*a ≤ Real.sqrt (x N) := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    have hh : 16*(a:ℝ)^2 ≤ x N := by exact_mod_cast hbig
    nlinarith
  have sq := Real.sq_sqrt (Nat.cast_nonneg (x N))
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast hapos
  have hb' : (b:ℝ) ≤ 2*a := by exact_mod_cast hba
  have hup := mul_le_mul_of_nonneg_left
    (show F (x N) - x N + S ≤ Real.sqrt (x N) + 2*a + 3 by linarith) (Nat.cast_nonneg b)
  have hbd := mul_le_mul_of_nonneg_right hb'
    (show 0 ≤ Real.sqrt (x N) + 2*a + 3 by positivity)
  have hprod := mul_le_mul_of_nonneg_right hlow (Real.sqrt_nonneg (x N))
  have hprod' := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg a)
  nlinarith [show (a:ℝ) ≤ a^2 by nlinarith]

private lemma horizon (a : ℕ) (ha : 1 ≤ a) :
    16*a ≤ 2^(a.log2+5) ∧ 2^(2*(a.log2+5)) ≤ 1024*a^2 := by
  have hlow := Nat.log2_self_le (by omega : a ≠ 0)
  have hhigh := (Nat.log2_lt (by omega : a ≠ 0)).mp (Nat.lt_succ_self a.log2)
  rw [pow_succ] at hhigh
  have hfive : 2^(a.log2+5) = 32*2^a.log2 := by rw [pow_add]; ring
  constructor
  · rw [hfive]; omega
  · rw [Nat.mul_comm 2, pow_mul, hfive]
    have hh := Nat.pow_le_pow_left hlow 2
    nlinarith only [hh]

private lemma log_budget (a : ℕ) (ha : 1 ≤ a) (η : ℝ) (hη : 0 < η) :
    ((2*(a.log2+5) : ℕ) : ℝ) ≤ (2/(η*Real.log 2)+10)*(a:ℝ)^η := by
  have hl := Real.log2_le_logb a
  rw [Real.logb] at hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 1 ≤ (a:ℝ)^η := Real.one_le_rpow (by exact_mod_cast ha) hη.le
  have hh := Real.log_le_rpow_div (Nat.cast_nonneg a) hη
  have hdiv : (a.log2:ℝ) ≤ (a:ℝ)^η/(η*Real.log 2) := by
    calc (a.log2:ℝ) ≤ Real.log (a:ℝ)/Real.log 2 := hl
         _ ≤ ((a:ℝ)^η/η)/Real.log 2 := div_le_div_of_nonneg_right hh hlog.le
         _ = (a:ℝ)^η/(η*Real.log 2) := by ring
  push_cast
  calc 2*((a.log2:ℝ)+5) ≤ 2*((a:ℝ)^η/(η*Real.log 2)+5) := by linarith only [hdiv]
       _ ≤ 2*((a:ℝ)^η/(η*Real.log 2))+10*(a:ℝ)^η := by linarith only [hp]
       _ = _ := by ring

end Auxiliary

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2.H2 := by
  intro lower curve δ hδ
  let η := min (δ/8) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηδ : 5*η ≤ δ := by have := min_le_left (δ/8) 1; dsimp [η]; linarith
  let L : ℝ := 2/(η*Real.log 2)+10
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨A,hA⟩ := lower η hη
  obtain ⟨C,hC⟩ := curve η hη
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (lim.eventually_ge_atTop (4+1024*L))
  refine ⟨max (max A C) (max T 1), fun a b ha hab hba => ?_⟩
  have haA : A ≤ a := by omega
  have haC : C ≤ a := by omega
  have haT : T ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  let F (n : ℕ) : ℝ := Erdos30.h (n^2)
  let x (i : ℕ) := a*Nat.fib (i+1) + (b-a)*Nat.fib i
  have h0 : x 0 = a := by simp [x]
  have h1 : x 1 = b := by simp [x]; omega
  have hr (i : ℕ) : x (i+2) = x i + x (i+1) := by
    dsimp [x]
    rw [show i+2+1 = (i+1)+2 by omega, Nat.fib_add_two (n := i+1), Nat.fib_add_two (n := i)]
    ring
  obtain ⟨order,up,down⟩ := walk_bounds x a b h0 h1 hab hba hr
  let N := 2*(a.log2+5)
  have hn := horizon a ha1
  have big : 16*a^2 ≤ x N := by
    have hh := Nat.mul_le_mul_right a hn.1
    calc 16*a^2 = (16*a)*a := by ring
         _ ≤ 2^(a.log2+5)*a := hh
         _ ≤ x N := down _
  have cap (i : ℕ) (hi : i ≤ N) : x i ≤ 1024*a^3 := by
    have hn' : 2^i ≤ 2^N := Nat.pow_le_pow_right (by decide) hi
    calc x i ≤ 2^i*a := up i
         _ ≤ (1024*a^2)*a := Nat.mul_le_mul_right a (hn'.trans hn.2)
         _ = 1024*a^3 := by ring
  let P := (a:ℝ)^η
  have hp : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast ha1) hη.le
  have bp : (b:ℝ)^η ≤ 2*P := by
    have hb : (b:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hba
    calc (b:ℝ)^η ≤ (2*(a:ℝ))^η := Real.rpow_le_rpow (Nat.cast_nonneg _) hb hη.le
         _ = (2:ℝ)^η*P := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
         _ ≤ 2*P := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hη1
  have rcap (i : ℕ) (hi : i ≤ N) : (x i : ℝ)^η ≤ 1024*P^3 := by
    have hx : (x i : ℝ) ≤ 1024*(a:ℝ)^3 := by exact_mod_cast cap i hi
    calc (x i : ℝ)^η ≤ (1024*(a:ℝ)^3)^η := Real.rpow_le_rpow (by positivity) hx hη.le
         _ = (1024:ℝ)^η * P^3 := by
           rw [Real.mul_rpow (by norm_num) (by positivity)]
           congr 1
           dsimp [P]
           rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a),
             ← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg a)]
           congr 1; ring
         _ ≤ 1024*P^3 := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1024) hη1
  have hp_le_a : P ≤ a := by
    simpa [P] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1 : (1:ℝ) ≤ a) hη1
  have hcurv (i : ℕ) (hi : i < N) : 2*F (x (i+2)) ≤ F (x i)+F (x (i+3))+1024*P^3 := by
    have hh := hC (x i) (x (i+1)) (haC.trans (order i).1) (order i).2.1 (order i).2.2
    have he : x (i+3) = x i + 2*x (i+1) := by rw [show i+3=(i+1)+2 by omega, hr (i+1), hr i]; omega
    unfold F
    rw [he,hr i]
    linarith [rcap i hi.le]
  have hf := finite_defect F x N a b (2+2*P) (1024*P^3) h0 h1 hr ha1 hab hba big
    (by linarith) (by dsimp [F,P]; linarith [hA a haA, hp])
    (by dsimp [F]; linarith [hA b (haA.trans hab), bp])
    (by positivity) hcurv (OMA.R_Erdos30_erdos_30_R2.square_upper _)
  have hN : (N:ℝ) ≤ L*P := log_budget a ha1 η hη
  have hpower : P^5 ≤ (a:ℝ)^δ := by
    calc P^5 = (a:ℝ)^(5*η) := by
           dsimp [P]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1) hηδ
  have hP := hT a haT
  change 4+1024*L ≤ P at hP
  have coeff := mul_le_mul_of_nonneg_right hP (show 0 ≤ P^4 by positivity)
  have size := mul_le_mul_of_nonneg_right hN (show 0 ≤ 1024*P^3 by positivity)
  have p4 : P ≤ P^4 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 4)
  change F (a+b) ≤ F a + F b + (a:ℝ)^δ
  nlinarith only [hf,coeff,size,hpower,p4,hp]

end OMA.R_Erdos30_erdos_30_R2_H2_R3

import OMAReductions.R_mo_198378_R1

noncomputable section
open OMA.S_mo_198378 Finset Classical
variable {m n : ℕ} (P : Fin n→Finset (Fin m))

def score (b : Bits m) (w : Fin m→ℝ) : ℝ := ∑ i, ((2*bit (b i)-1)*w i-w i^2/2)

lemma mom_one (w : ℝ) : ∑ a, Real.exp ((2*bit a-1)*w-w^2/2) ≤ 2 := by
  have := Real.cosh_le_exp_half_sq w
  rw [Real.cosh_eq] at this
  norm_num [bit, Real.exp_sub]
  rw [← add_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma mom {r : ℕ} {p : Bits m→ℝ} (hp : source r p) (w : Fin m→ℝ) :
    ∑ b, p b*Real.exp (score b w) ≤ 2^r := by
  simp only [score, Real.exp_sum]
  calc _ ≤ ∑ b : Bits m, 2^r/2^m*∏ i, Real.exp ((2*bit (b i)-1)*w i-w i^2/2) := by
        gcongr; exact hp.2.2 _
    _ = 2^r/2^m*∏ i, ∑ a, Real.exp ((2*bit a-1)*w i-w i^2/2) := by rw [Fintype.prod_sum, mul_sum]
    _ ≤ 2^r/2^m*∏ _i : Fin m, 2 := by gcongr; exact mom_one _
    _ = 2^r := by simp

def center (w : Fin m→ℝ) (j : Fin n) : ℝ :=
  max 0 (min 1 (avg (P j) fun i => (1+w i)/2))

lemma reading_mem (b : Bits m) (j : Fin n) :
    readings P b j ∈ Set.Icc (0:ℝ) 1 := by
  simp only [readings, avg, bit, sum_boole]
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)⟩

lemma dist_clip {y a : ℝ} (hy : y∈Set.Icc (0:ℝ) 1) : |max 0 (min 1 a)-y|≤|a-y| := by
  have := le_abs_self (a-y); have := neg_abs_le (a-y)
  rw [abs_le]; constructor <;> rcases max_cases 0 (min 1 a) with h|h <;> rcases min_cases 1 a with g|g <;> linarith [hy.1, hy.2]

def move (w : Fin m→ℝ) (P : Finset (Fin m)) (d : ℝ) (i : Fin m) :=
  if i∈P then w i+2*d else w i

lemma score_move (b : Bits m) (w : Fin m→ℝ) (P : Finset (Fin m)) (d : ℝ) :
    score b (move w P d) = score b w +
      (4*d*(∑ i ∈ P,bit (b i) - ∑ i ∈ P,(1+w i)/2)-2*(P.card*d^2)) := by
  have h : ∀ i, (2*bit (b i)-1)*move w P d i - move w P d i^2/2 =
      (2*bit (b i)-1)*w i - w i^2/2 + (if i∈P then 4*d*(bit (b i)-(1+w i)/2)-2*d^2 else 0) := by
    intro i; by_cases hp : i∈P <;> simp [move,hp]; ring
  simp only [score,h,sum_add_distrib,sum_ite_mem,univ_inter,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]

def step (ε : ℝ) (w : Fin m→ℝ) (a : Option (Fin n×Bool)) :=
  a.elim w fun a => move w (P a.1) (if a.2 then ε else -ε)

def states (ε : ℝ) : ℕ→Finset (Fin m→ℝ)
  | 0 => {0}
  | t+1 => (states ε t ×ˢ univ).image fun q => step P ε q.1 q.2

lemma mem_step (ε : ℝ) {t} {w : Fin m→ℝ} (hw : w∈states P ε t) (a) :
    step P ε w a ∈ states P ε (t+1) :=
  mem_image.2 ⟨(w,a), mem_product.2 ⟨hw, mem_univ _⟩, rfl⟩

lemma size_states (ε : ℝ) : ∀ t, (states P ε t).card ≤ (2*n+1)^t
  | 0 => by simp [states]
  | t+1 => card_image_le.trans <| by rw [card_product, pow_succ]; exact Nat.mul_le_mul (size_states ε t) (by simp [mul_comm])

lemma escaped {K ε : ℝ} (hK : 0<K) (hε : 0<ε)
    (hP : ∀ j,K≤((P j).card:ℝ)) (b : Bits m) (t : ℕ)
    (hbad : ∀ w∈states P ε t, ¬near ε (center P w) (readings P b)) :
    ∃ w∈states P ε (t+1), (t+1)*(2*ε^2*K) ≤ score b w := by
  have key (w) (hbad : ¬near ε (center P w) (readings P b)) : ∃ a, score b w+2*ε^2*K ≤ score b (step P ε w a) := by
    obtain ⟨j,hj⟩ : ∃ j, ε < |center P w j-readings P b j| := by simpa [near] using hbad
    have hc : 0<((P j).card:ℝ) := hK.trans_le (hP j)
    have hs (f : Fin m→ℝ) : avg (P j) f * (P j).card = ∑ i∈P j,f i := div_mul_cancel₀ _ hc.ne'
    rcases lt_abs.1 (hj.trans_le (dist_clip (reading_mem P b j))) with h|h <;> [use some (j,false); use some (j,true)] <;>
    · simp only [step, Option.elim, score_move, ←hs]
      have := mul_lt_mul_of_pos_right h hc
      simp [readings] at this ⊢
      nlinarith [mul_pos hε (sub_pos.2 this), mul_le_mul_of_nonneg_left (hP j) (sq_nonneg ε)]
  induction t with
  | zero =>
    obtain ⟨a,h⟩ := key 0 (hbad 0 (mem_singleton_self _))
    exact ⟨_,mem_step P ε (mem_singleton_self _) a,by simpa [score] using h⟩
  | succ t ih =>
    obtain ⟨w,hw,h1⟩ := ih fun w hw => hbad w (mem_step P ε hw none)
    obtain ⟨a,h⟩ := key w (hbad w hw)
    exact ⟨_,mem_step P ε hw a,by push_cast at *; linarith⟩

theorem OMA.solution : OMA.R_mo_198378_R1.H4 := by
  refine ⟨max 100 (101^⌈Real.exp 20000⌉₊), fun m n r P hP => ?_⟩
  rcases le_or_gt 20000 (Real.log n) with hn|hn
  · have h3 : (20000:ℝ) ≤ n := hn.trans (Real.log_le_self n.cast_nonneg)
    have h1 : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
    let t := Nat.log (2*n+1) (100*2^r)
    refine ⟨(states P (1/100) t).image (center P), fun z hz j => ?_, card_image_le.trans ((size_states P _ t).trans ((Nat.pow_log_le_self _ (by positivity)).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))), fun p hp => ?_⟩
    · obtain ⟨w,_,rfl⟩ := mem_image.1 hz
      exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    have hY : ((2*n+1:ℝ)^(t+1))^2 ≤ Real.exp ((t+1)*(2*(1/100)^2*Real.log n^2)) :=
      calc _ = ((2*n+1:ℝ)^2)^(t+1) := pow_right_comm _ _ _
        _ ≤ ((Real.exp (Real.log n)^2)^2)^(t+1) := by rw [Real.exp_log (by linarith)]; gcongr; nlinarith
        _ = Real.exp ((t+1)*(4*Real.log n)) := by rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hq : ∀ b w, 0 ≤ p b * Real.exp (score b w) := fun b w => mul_nonneg (hp.1 b) (Real.exp_pos _).le
    refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < ((2*n+1:ℝ)^(t+1))^2)
    calc _ ≤ ∑ w ∈ states P (1/100) (t+1), ∑ b, p b * Real.exp (score b w) := by
          rw [missed, sum_mul, sum_comm]
          gcongr with b
          split_ifs with hg
          · rw [zero_mul]; exact sum_nonneg fun w _ => hq b w
          · obtain ⟨w,hw,h⟩ := escaped P (pow_pos (by linarith) 2) (by norm_num) hP b t fun w hw hn => hg ⟨_,mem_image_of_mem _ hw,hn⟩
            exact (mul_le_mul_of_nonneg_left (hY.trans (Real.exp_le_exp.2 h)) (hp.1 b)).trans (single_le_sum (fun w _ => hq b w) hw)
      _ ≤ ∑ w ∈ states P (1/100) (t+1), 2^r := sum_le_sum fun w _ => mom hp w
      _ ≤ _ := by
        have hV : ((states P (1/100) (t+1)).card:ℝ) ≤ (2*n+1:ℝ)^(t+1) := by exact_mod_cast size_states P _ (t+1)
        have ht : (100*2^r:ℝ) < (2*n+1:ℝ)^(t+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by omega) _
        simp
        nlinarith [mul_le_mul_of_nonneg_right hV (by positivity : (0:ℝ) ≤ 2^r), mul_lt_mul_of_pos_left ht (by positivity : (0:ℝ) < (2*n+1)^(t+1))]
  · refine ⟨(univ : Finset (Fin n→Fin 101)).image fun a i => ((a i:ℕ):ℝ)/100, fun z hz j => ?_, card_image_le.trans ?_, fun p _ => (sum_eq_zero fun b _ => if_pos ?_).trans_le (by norm_num)⟩
    · obtain ⟨a,_,rfl⟩ := mem_image.1 hz
      simp [div_le_one, Nat.le_of_lt_succ (a j).2]
      positivity
    · calc _ = 101^n := by simp
        _ ≤ 101^⌈Real.exp 20000⌉₊ := Nat.pow_le_pow_right (by norm_num) (by exact_mod_cast (Real.le_exp_log n).trans ((Real.exp_le_exp.2 hn.le).trans (Nat.le_ceil _)))
        _ ≤ _ := (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · have h := reading_mem P b
      refine ⟨_, mem_image_of_mem _ (mem_univ fun i => (⟨⌊100*readings P b i⌋₊, (Nat.floor_lt (by linarith [(h i).1])).2 (by norm_num; linarith [(h i).2])⟩ : Fin 101)), fun i => ?_⟩
      have := Nat.floor_le (by linarith [(h i).1] : 0 ≤ 100*readings P b i)
      have := Nat.lt_floor_add_one (100*readings P b i)
      simp only [abs_le]
      constructor <;> linarith

end

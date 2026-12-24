import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1

/-!
# Exclusion of infinitely many lag-one returns

If a monotone unbounded order takes the value n at n+1, let L be the number
of consecutive occurrences of n. Clearing the denominators makes the scaled
tail one under the hypothesis of this reduction step. The amount left after
L equal terms is then fixed. A recurrence places it strictly between a lower
bound for a jump to n+1 and an upper bound for any jump to at least n+2.
The arithmetic separation uses that L(L+5)/4 is a half integer.
-/

section

open Finset Filter OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1

def denom (m k : ℕ) := (m+1).ascFactorial k

noncomputable def tm (f : ℕ → ℕ) (i : ℕ) : ℝ := ((denom (i+1) (f (i+1)) : ℕ) : ℝ)⁻¹

lemma dfirst (m k : ℕ) : denom m (k+1) = (m+1)*denom (m+1) k :=
  (Nat.succ_ascFactorial (m+1) k).symm

lemma fdiff (m k : ℕ) :
    (denom m k : ℝ)⁻¹ - (denom (m+1) k : ℝ)⁻¹ = (k : ℝ)/(denom m (k+1) : ℝ) :=
  frozen_difference m k

/-- The unnormalised residue parameter at the first jump after a lag-one plateau. -/
noncomputable def plateauRatio (n L : ℕ) : ℝ :=
  (denom n n : ℝ)/denom (n+L+1) (n-1)

noncomputable def postJumpTail (f : ℕ → ℕ) (n L : ℕ) : ℝ :=
  ∑' j, (denom n n : ℝ)*tm f ((n+L)+j)

lemma plateau_prefix_exact {f : ℕ → ℕ} {n L : ℕ} (hn : 4≤n)
    (held : ∀ j<L, f (n+j+1)=n) :
    (∑ j ∈ range L, (denom n n:ℝ)*tm f (n+j)) = ((n:ℝ)+1-plateauRatio n L)/((n:ℝ)-1) := by
  let k := n-1
  have kl : k+1=n := by dsimp [k]; omega
  have kp : (0:ℝ)<k := by exact_mod_cast (by dsimp [k]; omega : 0<k)
  have kr : (k:ℝ) = (n:ℝ)-1 := by exact_mod_cast (show (k:ℤ)=(n:ℤ)-1 by omega)
  let w (j : ℕ) : ℝ := (denom n n:ℝ)/k*(denom (n+j+1) k : ℝ)⁻¹
  have step (j : ℕ) (hj : j<L) : (denom n n:ℝ)*tm f (n+j) = w j - w (j+1) := by
    change (denom n n:ℝ)*(denom (n+j+1) (f (n+j+1)) : ℝ)⁻¹ = _
    rw [held j hj]
    dsimp [w]
    rw [← mul_sub, show n+(j+1)+1=n+j+1+1 by omega, fdiff, kl]
    field_simp [kp.ne']
  rw [sum_congr rfl (fun j hj => step j (mem_range.mp hj)), sum_range_sub']
  have start : w 0 = ((n:ℝ)+1)/k := by
    have df := dfirst n k
    rw [kl] at df
    have eq : (denom n n:ℝ)=((n:ℝ)+1)*denom (n+1) k := by exact_mod_cast df
    dsimp [w]; rw [eq]
    field_simp [kp.ne',show (denom (n+1) k:ℝ)≠0 by exact_mod_cast (denom_pos _ _).ne']
  have stop : w L = plateauRatio n L/k := by dsimp [w,plateauRatio,k]; ring
  rw [start,stop,kr]; ring

lemma plateau_ratio_succ {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    plateauRatio n (L+1) = plateauRatio n L * (((n:ℝ)+L+2)/(2*n+L+1)) := by
  let k := n-1
  let m := n+L+1
  have kr : (k:ℝ)+1=n := by exact_mod_cast (show k+1=n by dsimp [k]; omega)
  have mr : (m:ℝ)=(n:ℝ)+L+1 := by dsimp [m]; push_cast; ring
  have mult : ((m:ℝ)+1)*denom (m+1) k=((m:ℝ)+1+k)*denom m k := by
    exact_mod_cast Nat.succ_ascFactorial (m+1) k
  rw [show (m:ℝ)+1+k = 2*n+L+1 by linarith,
    show (m:ℝ)+1=(n:ℝ)+L+2 by linarith] at mult
  change (denom n n:ℝ)/denom (m+1) k = ((denom n n:ℝ)/denom m k)*_
  field_simp [show (denom (m+1) k:ℝ)≠0 by exact_mod_cast (denom_pos _ _).ne',
    show (denom m k:ℝ)≠0 by exact_mod_cast (denom_pos _ _).ne',
    show (2*(n:ℝ)+L+1)≠0 by positivity]
  linear_combination -(denom n n:ℝ)*mult

/-- Exact finite product used to separate the integer and half-integer cases. -/
theorem plateau_ratio_product {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    (2:ℝ)^L*plateauRatio n L = ((n:ℝ)+1)*
      ∏ j ∈ range L, (1+((j:ℝ)+3)/(2*n+j+1)) := by
  induction L with
  | zero =>
    simp only [pow_zero,one_mul,prod_range_zero,mul_one]
    dsimp [plateauRatio]
    have d := dfirst n (n-1)
    rw [show n-1+1=n by omega] at d
    apply (div_eq_iff (by exact_mod_cast (denom_pos (n+1) (n-1)).ne')).mpr
    exact_mod_cast d
  | succ L ih =>
    rw [pow_succ, plateau_ratio_succ hn, prod_range_succ]
    calc
      _ = ((2:ℝ)^L*plateauRatio n L)*(2*((n:ℝ)+L+2)/(2*n+L+1)) := by ring
      _ = _ := by
        rw [ih,mul_assoc]
        have eq : 2*((n:ℝ)+L+2)/(2*n+L+1)=1+((L:ℝ)+3)/(2*n+L+1) := by
          field_simp [show (2*(n:ℝ)+L+1)≠0 by positivity]; ring
        rw [eq]

noncomputable def plateauError (n L : ℕ) : ℝ :=
  (2:ℝ)^L*plateauRatio n L - ((n:ℝ)+1+L*(L+5)/4)

/-- The error from the exact half-integer main term has strictly positive cubic forcing. -/
lemma plateau_error_succ {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    plateauError n (L+1) = plateauError n L * (1+((L:ℝ)+3)/(2*n+L+1)) +
      ((L:ℝ)+1)*(L+2)*(L+3)/(4*(2*n+L+1)) := by
  unfold plateauError
  rw [pow_succ, plateau_ratio_succ hn]
  push_cast
  field_simp [show (2*(n:ℝ)+L+1)≠0 by positivity]
  ring

/-- The positive cubic recurrence has elementary quartic barriers. -/
theorem plateau_error_bounds {n : ℕ} (hn : 1 ≤ n) (L : ℕ) (square : L^2 ≤ n) :
    ((L:ℝ)*(L+1)*(L+2)*(L+3))/(48*n) ≤ plateauError n L ∧
    plateauError n L ≤ ((L:ℝ)*(L+1)*(L+2)*(L+3))/(16*n) := by
  induction L with
  | zero =>
    have base := plateau_ratio_product hn 0
    simp only [prod_range_zero,mul_one,pow_zero,one_mul] at base
    simp [plateauError,base]
  | succ L ih =>
    obtain ⟨lower,upper⟩ := ih ((Nat.pow_le_pow_left (by omega : L ≤ L+1) 2).trans square)
    let x := (L:ℝ)
    let N := (n:ℝ)
    let D := 2*N+x+1
    let C := (x+1)*(x+2)*(x+3)
    have xn : 0 ≤ x := by dsimp [x]; positivity
    have np : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0<n)
    have dp : 0 < D := by dsimp [D]; positivity
    have cp : 0 ≤ C := by dsimp [C]; positivity
    have xx : (x+1)^2 ≤ N := by dsimp [x,N]; exact_mod_cast square
    have xn1 : x+1 ≤ N := by nlinarith [sq_nonneg x]
    have du : D ≤ 3*N := by dsimp [D]; linarith
    have delta : x*(x+3)+4*N ≤ 4*D := by dsimp [D]; nlinarith
    have mulId : (L:ℝ)*(L+1)*(L+2)*(L+3) = x*C := by dsimp [C,x]; ring
    rw [mulId] at lower upper
    change x*C/(48*N) ≤ plateauError n L at lower
    change plateauError n L ≤ x*C/(16*N) at upper
    have recurrence := plateau_error_succ hn L
    change plateauError n (L+1)=plateauError n L*(1+(x+3)/D)+C/(4*D) at recurrence
    rw [recurrence]
    push_cast
    have bs : ((L:ℝ)+1)*((L+1)+1)*((L+1)+2)*((L+1)+3) = (x+4)*C := by dsimp [C,x]; ring
    rw [bs]
    change (x+4)*C/(48*N) ≤ _ ∧ _ ≤ (x+4)*C/(16*N)
    have posE : 0 ≤ plateauError n L := le_trans (by positivity) lower
    have mult : 0 ≤ 1+(x+3)/D := by positivity
    constructor
    · have inc : (4*C)/(48*N) ≤ C/(4*D) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hb := mul_le_mul_of_nonneg_right du cp
        linarith
      have growing := le_mul_of_one_le_right posE (le_add_of_nonneg_right (by positivity : 0≤(x+3)/D))
      calc
        _ = x*C/(48*N)+(4*C)/(48*N) := by ring
        _ ≤ _ := add_le_add (lower.trans growing) inc
    · apply (add_le_add (mul_le_mul_of_nonneg_right upper mult) (le_refl (C/(4*D)))).trans
      calc
        _ = (C*(x*D+x*(x+3)+4*N))/(16*N*D) := by
          field_simp [np.ne',dp.ne']; ring
        _ ≤ (C*((x+4)*D))/(16*N*D) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ cp
          linarith
        _ = _ := by field_simp [np.ne',dp.ne']

/-- A positive quartic correction pins down the only possible half-integer,
which puts the tail strictly between the two admissible jump scales. -/
theorem lag_one_discrete_gap {n L : ℕ} {R U e : ℝ}
    (hL : 1000 ≤ L) (hnL : L^8 ≤ n)
    (rpos : 0 < R-2) (rsmall : R-2 < 1/(n:ℝ))
    (uEq : U=(R-2)/((n:ℝ)-1))
    (expansion : e=(2:ℝ)^L*R-((n:ℝ)+1+(L:ℝ)*(L+5)/4))
    (elo : (L:ℝ)*(L+1)*(L+2)*(L+3)/(48*(n:ℝ)) ≤ e)
    (ehi : e ≤ (L:ℝ)*(L+1)*(L+2)*(L+3)/(16*(n:ℝ)))
    (jump : R/(((n:ℝ)+L+1+n)*((n:ℝ)+L+1+n+1)) ≤ U ∨
      U ≤ R/(((n:ℝ)+1)*((n:ℝ)+L+1+n)*((n:ℝ)+L+1+n+1))) : False := by
  let B : ℝ := 2^L
  let S : ℝ := (L:ℝ)*(L+5)/4
  let E : ℝ := B*(R-2)
  let m : ℝ := (n:ℝ)+L+1
  have hl : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have big : (L:ℝ)^8 ≤ n := by exact_mod_cast hnL
  have h2 : (1000000:ℝ) ≤ (L:ℝ)^2 := by nlinarith only [hl]
  have h4 : (1000000000000:ℝ) ≤ (L:ℝ)^4 := by nlinarith only [h2]
  have mid : 320*(L:ℝ)^4 < n := by nlinarith only [h4,big]
  have lg : (L:ℝ) ≤ (L:ℝ)^4 := le_self_pow₀ (by linarith) (by decide)
  have large : (L:ℝ)+2 ≤ n := by linarith
  have hn : (0:ℝ)<n := by linarith
  have hn1 : (0:ℝ)<(n:ℝ)-1 := by linarith
  have lo := (div_le_iff₀ (by positivity : 0 < 48*(n:ℝ))).mp elo
  have hi := (le_div_iff₀ (by positivity : 0 < 16*(n:ℝ))).mp ehi
  have low : (L:ℝ)^4 ≤ (L:ℝ)*(L+1)*(L+2)*(L+3) := by
    calc _ = (L:ℝ)*L*L*L := by ring
         _ ≤ _ := by gcongr <;> linarith
  have high : (L:ℝ)*(L+1)*(L+2)*(L+3) ≤ 8*(L:ℝ)^4 := by
    calc _ ≤ (L:ℝ)*(2*L)*(2*L)*(2*L) := by gcongr <;> linarith
         _ = _ := by ring
  have lb : (L:ℝ)^4 ≤ e*(1152*n) := by linarith
  have ub : e*n ≤ 5*(L:ℝ)^4 := by linarith
  have en : 1 < e*(n:ℝ) := by nlinarith only [lb,h4]
  have ep : 0<e := by nlinarith only [en,hn]
  have tiny : 64*e < 1 := by
    exact lt_of_mul_lt_mul_right (show (64*e)*(n:ℝ) < 1*(n:ℝ) by nlinarith only [ub,mid]) hn.le
  have excess : 1+S+e < 2*(n:ℝ)*e := by
    have hbig2 : 1000000*(L:ℝ)^2 ≤ (L:ℝ)^4 := by nlinarith only [h2]
    dsimp [S]
    nlinarith only [hbig2,h2,lb,tiny,sq_nonneg ((L:ℝ)-3)]
  have bp : 0 < B := by dsimp [B]; positivity
  have epos : 0 < E := mul_pos bp rpos
  have br : B*R = (n:ℝ)+1+S+e := by dsimp [B,S]; linarith only [expansion]
  have halfBound : 2*B < (n:ℝ)+1+S+e := by
    rw [←br]
    nlinarith only [mul_pos bp rpos]
  have raised : E < B/(n:ℝ) := by
    apply (lt_div_iff₀ hn).mpr
    have := mul_lt_mul_of_pos_left ((lt_div_iff₀ hn).mp rsmall) bp
    dsimp [E]
    nlinarith only [this]
  have bound : E-e < 1/2 := by
    have u : B/(n:ℝ) < 1/2+e :=
      (div_lt_iff₀ hn).mpr (by nlinarith only [halfBound,excess])
    linarith only [raised,u]
  have lower : -(1:ℝ)/2 < E-e := by linarith only [epos,tiny]
  have ev : 2 ∣ L*(L+5) := Nat.prime_two.dvd_mul.mpr (by omega)
  obtain ⟨k,hk⟩ := ev
  let Z : ℤ := 2*(n:ℤ)+2+k-4*2^L
  have hc : (L:ℝ)*(L+5) = 2*(k:ℝ) := by exact_mod_cast hk
  have heq : (Z:ℝ) = 2*(E-e) := by
    dsimp [Z,E,B]
    push_cast
    nlinarith only [hc,expansion]
  have zlo : (-1:ℤ)<Z := by
    exact_mod_cast (show (-1:ℝ)<(Z:ℝ) by linarith only [heq,lower])
  have zhi : Z<(1:ℤ) := by
    exact_mod_cast (show (Z:ℝ)<(1:ℝ) by linarith only [heq,bound])
  have zzero : Z=0 := by omega
  rw [zzero,Int.cast_zero] at heq
  have matched : E=e := by linarith only [heq]
  have untail := (eq_div_iff hn1.ne').mp uEq
  have mass : e = U*(B*((n:ℝ)-1)) := by
    rw [←matched]
    dsimp [E]
    rw [←untail]
    ring
  have up : 0 < U := by rw [uEq]; exact div_pos rpos hn1
  have rt : R<3 := by
    have one : (1:ℝ)/n < 1 := (div_lt_one hn).mpr (by linarith)
    linarith
  have light : B ≤ (n:ℝ) := by
    have sq : (L:ℝ)^2 ≤ (L:ℝ)^4 := by nlinarith only [h2]
    dsimp [S] at halfBound
    nlinarith only [halfBound,mid,sq,lg,h4,tiny]
  have heavy : (n:ℝ) ≤ 3*B := by
    have hS : 0 ≤ S := by dsimp [S]; positivity
    nlinarith only [br,hS,ep,mul_lt_mul_of_pos_right rt bp]
  have nd : 0 < m+(n:ℝ) := by dsimp [m]; positivity
  have nx : 0 < m+(n:ℝ)+1 := by positivity
  change R/((m+n)*(m+n+1)) ≤ U ∨ U ≤ R/(((n:ℝ)+1)*(m+n)*(m+n+1)) at jump
  rcases jump with j | j
  · have dBound : (m+n)*(m+n+1) ≤ 16*(n:ℝ)^2 := by
      calc _ ≤ (4*(n:ℝ))*(4*n) :=
             mul_le_mul (by dsimp [m]; linarith) (by dsimp [m]; linarith) nx.le (by positivity)
           _ = _ := by ring
    have two : 2 < U*(16*(n:ℝ)^2) := by
      calc (2:ℝ) < R := by linarith
           _ ≤ _ := ((div_le_iff₀ (mul_pos nd nx)).mp j).trans
             (mul_le_mul_of_nonneg_left dBound up.le)
    have boundScale : (n:ℝ)^2 ≤ 6*(B*((n:ℝ)-1)) := by
      have := mul_le_mul heavy (show (n:ℝ) ≤ 2*((n:ℝ)-1) by linarith) hn.le (by positivity)
      nlinarith only [this]
    have uBound := mul_le_mul_of_nonneg_left boundScale up.le
    nlinarith only [two,uBound,mass,tiny]
  · have dBound : 4*(n:ℝ)^3 ≤ ((n:ℝ)+1)*(m+n)*(m+n+1) := by
      calc _ = ((n:ℝ)*(2*n))*(2*n) := by ring
           _ ≤ _ := mul_le_mul
             (mul_le_mul (by linarith) (by dsimp [m]; linarith) (by positivity) (by positivity))
             (by dsimp [m]; linarith) (by positivity) (by positivity)
    have three : U*(4*(n:ℝ)^3)<3 :=
      ((mul_le_mul_of_nonneg_left dBound up.le).trans
        ((le_div_iff₀ (by positivity)).mp j)).trans_lt rt
    have boundScale : B*((n:ℝ)-1) ≤ (n:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul light (by linarith) hn1.le hn.le
    have uBound : e ≤ U*(n:ℝ)^2 := by
      rw [mass]
      exact mul_le_mul_of_nonneg_left boundScale up.le
    have scaled := mul_le_mul_of_nonneg_right uBound hn.le
    nlinarith only [three,scaled,en]


/-- The peak residue window first forces a long plateau, and its length is at
most an eighth power root of the return index for all sufficiently late returns. -/
theorem eventual_plateau_growth :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, n < 3*2^L → 2 < plateauRatio n L → 1000 ≤ L ∧ L^8 ≤ n := by
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 8
    (show (0:ℝ) ≤ 3/4 by norm_num) (show (3:ℝ)/4 < 1 by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (lim.eventually_lt_const (by norm_num : (0:ℝ)<1))
  let B := max 1000 M
  filter_upwards [eventually_ge_atTop (3*2^B), eventually_ge_atTop B,
    eventually_ge_atTop (4:ℕ)] with n hbig hB h4
  intro L h3 hR
  have hn : 1 ≤ n := by omega
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast h4
  have nonneg (i : ℕ) : 0 ≤ plateauRatio n i := by
    unfold plateauRatio
    positivity
  have hgeo (i : ℕ) (hi : i ≤ n) : plateauRatio n i ≤ ((n:ℝ)+1)*(3/4)^i := by
    induction i with
    | zero =>
      simpa using (plateau_ratio_product hn 0).le
    | succ i ih =>
      have hilen : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
      have fraction : ((n:ℝ)+i+2)/(2*n+i+1) ≤ 3/4 := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      rw [plateau_ratio_succ hn, pow_succ, ← mul_assoc]
      exact mul_le_mul (ih (by omega)) fraction (by positivity) (by positivity)
  have anti : Antitone (plateauRatio n) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [plateau_ratio_succ hn]
    apply mul_le_of_le_one_right (nonneg _)
    apply (div_le_one (by positivity)).mpr
    linarith
  have hBL : B ≤ L := by
    by_contra! s
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) s
    omega
  let K := min L n
  have hMK : M ≤ K := le_min ((le_max_right _ _).trans hBL) ((le_max_right _ _).trans hB)
  have hge : 2 < ((n:ℝ)+1)*(3/4)^K :=
    (hR.trans_le (anti (min_le_left _ _))).trans_le (hgeo K (min_le_right _ _))
  have hstrict : K^8 < n := by
    by_contra! hbad
    have b : (n:ℝ) ≤ (K:ℝ)^8 := by exact_mod_cast hbad
    have b' : (n:ℝ)+1 ≤ 2*(K:ℝ)^8 := by linarith
    have le := mul_le_mul_of_nonneg_right b' (show (0:ℝ) ≤ (3/4)^K by positivity)
    have hlate := hM K hMK
    change (K:ℝ)^8 * (3/4)^K < 1 at hlate
    linarith
  have hLn : L ≤ n := by
    by_contra! hnl
    rw [show K = n from min_eq_right hnl.le] at hstrict
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) n
    omega
  refine ⟨(le_max_left 1000 M).trans hBL,?_⟩
  simpa [K, min_eq_left hLn] using hstrict.le

/-- Solutions of the parent problem must eventually avoid lag one. -/
theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1.H1 := by
  intro f hm ht _ h
  filter_upwards [eventual_plateau_growth,h,eventually_ge_atTop 4] with n growth tailOne hn ret
  have ex : ∃ j, n < f (n+j+1) := (ht.eventually_gt_atTop n).exists_forall_of_atTop.imp fun N h => h _ (by omega)
  obtain ⟨L,held,jump⟩ : ∃ L, (∀ j<L, f (n+j+1)=n) ∧ n < f (n+L+1) :=
    ⟨_, fun j lower => by
      have := Nat.find_min ex lower
      have := hm (show n+1 ≤ n+j+1 by omega)
      omega, Nat.find_spec ex⟩
  let m := n+L+1
  let R := plateauRatio n L
  let U := postJumpTail f n L
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have km : (0:ℝ)<(n:ℝ)-1 := by linarith
  have mcast : (m:ℝ)=(n:ℝ)+L+1 := by dsimp [m]; push_cast; ring
  have sm : Summable (fun j => (denom n n:ℝ)*tm f (n+j)) := (frozen_tail_bound hm _ n 1 one_pos (by omega)).1
  have parts := sm.sum_add_tsum_nat_add L
  have shift : (∑' j, (denom n n : ℝ)*tm f (n+(j+L))) = U :=
    tsum_congr fun j => by rw [show n+(j+L)=n+L+j by omega]
  have scaled : (∑' j, (denom n n:ℝ)*tm f (n+j))=1 := (tailOne ret).1
  rw [shift,scaled,plateau_prefix_exact hn held] at parts
  change ((n:ℝ)+1-R)/((n:ℝ)-1)+U=1 at parts
  have exactU : U=(R-2)/((n:ℝ)-1) := by
    apply (eq_div_iff km.ne').mpr
    field_simp [km.ne'] at parts
    linarith
  obtain ⟨rsm, upper⟩ := frozen_tail_bound hm (denom n n) (n+L) n (by omega) jump
  have nn (j : ℕ) : 0≤(denom n n:ℝ)*tm f ((n+L)+j) := by unfold tm; positivity
  have upos : 0<U := rsm.tsum_pos nn 0
    (mul_pos (by exact_mod_cast denom_pos n n) (inv_pos.mpr (by exact_mod_cast denom_pos _ _)))
  have rpos : 0<R-2 := by rw [exactU] at upos; exact (div_pos_iff_of_pos_right km).mp upos
  have dn : (denom m n:ℝ)=((m:ℝ)+n)*denom m (n-1) := by
    have h : denom m (n-1+1) = (m+1+(n-1))*denom m (n-1) := rfl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show m+1+(n-1) = m+n by omega] at h
    exact_mod_cast h
  have dn1 : (denom m (n+1):ℝ) = ((m:ℝ)+n+1)*denom m n := by
    have q : denom m (n+1)=(m+n+1)*denom m n := by
      change (m+1+n)*denom m n = (m+n+1)*denom m n
      ring
    exact_mod_cast q
  have Rform : R=(denom n n:ℝ)/denom m (n-1) := rfl
  change U ≤ (denom n n:ℝ)/n*(denom m n :ℝ)⁻¹ at upper
  have lowjump : U ≤ R/((n:ℝ)*(m+n)) := by
    apply upper.trans_eq
    rw [dn,Rform]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have ub : R-2<1/(n:ℝ) := by
    rw [exactU] at lowjump
    have cross := (div_le_div_iff₀ km (by positivity)).mp lowjump
    apply (lt_div_iff₀ np).mpr
    have mlo : (2:ℝ)*n+1 ≤ m+n := by linarith [(L.cast_nonneg : (0:ℝ) ≤ L)]
    nlinarith [mul_le_mul_of_nonneg_left mlo (mul_nonneg rpos.le np.le)]
  obtain ⟨big,size⟩ := growth L (not_le.mp fun c => jump.ne' ((tailOne ret).2 L c)) (by linarith : 2 < R)
  obtain ⟨elo,ehi⟩ := plateau_error_bounds (by omega) L
    ((Nat.pow_le_pow_right (by omega) (by decide : 2≤8)).trans size)
  apply lag_one_discrete_gap big size rpos ub exactU rfl elo ehi
  rw [← mcast]
  by_cases eq : f m=n+1
  · left
    have h := rsm.le_tsum 0 (fun j _ => nn j)
    change (denom n n:ℝ)*(denom m (f m):ℝ)⁻¹ ≤ U at h
    apply le_trans (le_of_eq ?_) h
    rw [eq,dn1,dn,Rform]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · right
    obtain ⟨_,u⟩ := frozen_tail_bound hm (denom n n) (n+L) (n+1) (by omega) (by change f (n+L+1)≠n+1 at eq; omega)
    push_cast at u
    change U ≤ (denom n n:ℝ)/((n:ℝ)+1)*(denom m (n+1):ℝ)⁻¹ at u
    apply u.trans_eq
    rw [dn1,dn,Rform]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

end

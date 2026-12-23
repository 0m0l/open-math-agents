import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1

/-!
# arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H2.R1.H1.R1

The cubic case (p = 3) is resolved for every integer weight a ≥ 2 and row m ≥ 5
in the registered three-position window. The remaining lower powers are separated into concrete direct-proof leaves: quartic, quintic, and the two even exponents 2 and 6. The last outstanding family begins at power seven, retaining the stronger rank bound when the exponent is even. The proof
uses the first two binomial digits for bounded rows, and two exact discrete
summation-by-parts identities with explicit error bounds for the others.

For unimodality, Zhihong Li proved the stronger denominator comparison at integer powers (DOI:10.5281/zenodo.24098383). Here a finite weighted variance inequality, concavity of 1−(1−x)^p, and the binomial deletion and Pascal inequalities give a short independent proof throughout the real range p≥1. For the deletion comparison see Schubr ed. 6, Lemma 2.2. The adjacent digit argument adapts
@MatEE404's merged arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H1 step.
For peak location, the prior unit and selected weighted cases, see
Byun–Poznanović (arXiv:2604.14639) and Schubr, Location and uniqueness of the
maximum in generalized Glasby–Paseman sequences, edition 6 (December 2026).
This is a weighted reduction, not a proof of the conjecture for all powers.
-/
-- Credit: @damred

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem numPart0 :
    let ratio (m a i : ℝ) := i/(a*(m+1-i))
    let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
    let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
    let rev (m a r : ℕ) : ℝ := (num m a r:ℝ)/(term m a r:ℝ)
    (∀ (K : ℕ) (u S : ℕ → ℝ) (Y δ E : ℝ)
        (hy : Y < 1) (dy : 0 ≤ δ) (E0 : 0 ≤ E)
        (H0 : u 0=0) (S0 : S 0=1)
        (hu : ∀ i ≤ K, 0 ≤ u i ∧ u i ≤ Y)
        (diff : ∀ i < K, 0 ≤ u (i+1)-u i ∧ u (i+1)-u i ≤ δ)
        (rec : ∀ i < K, S (i+1)=1+u (i+1)*S i)
        (stable : Y*(δ/(1-Y)^2+E) ≤ E), 1 ≤ S K ∧ 0 ≤ 1/(1-u K)-S K ∧ 1/(1-u K)-S K ≤ E) ∧
    (∀ (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
        (hi : 0 ≤ i) (hi' : i ≤ R), 0 ≤ ratio m a i ∧ ratio m a i ≤ ratio m a R) ∧
    (∀ (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
        (hi : 0 ≤ i) (hi' : i+1 ≤ R), 0 ≤ (ratio m a (i+1))^3-(ratio m a i)^3 ∧
            (ratio m a (i+1))^3-(ratio m a i)^3 ≤ (6/R)*(ratio m a R)^3) ∧
    (∀ (m a i : ℕ) (ha : 0 < a) (hi : i ≤ m), 0 < term m a i) ∧
    (∀ (m a i : ℕ), 0 < num m a i) ∧
    (∀ (m a i : ℕ), num m a (i+1)=num m a i+term m a (i+1)) ∧
    (∀ (m a i : ℕ), (i+1)^3 * term m a (i+1) = (a*(m-i))^3 * term m a i) ∧
    (∀ (m a i : ℕ) (ha : 0 < a) (hi : i < m), rev m a (i+1) = 1+(ratio m a (i+1))^3 * rev m a i) ∧
    (∀ (m a : ℕ), rev m a 0 = 1) := by
  classical
  have ratio_enclosure (K : ℕ) (u S : ℕ → ℝ) (Y δ E : ℝ)
      (hy : Y < 1) (dy : 0 ≤ δ) (E0 : 0 ≤ E)
      (H0 : u 0=0) (S0 : S 0=1)
      (hu : ∀ i ≤ K, 0 ≤ u i ∧ u i ≤ Y)
      (diff : ∀ i < K, 0 ≤ u (i+1)-u i ∧ u (i+1)-u i ≤ δ)
      (rec : ∀ i < K, S (i+1)=1+u (i+1)*S i)
      (stable : Y*(δ/(1-Y)^2+E) ≤ E) :
      1 ≤ S K ∧ 0 ≤ 1/(1-u K)-S K ∧ 1/(1-u K)-S K ≤ E := by
    have H (i : ℕ) (hi : i ≤ K) : 1 ≤ S i ∧ 0 ≤ 1/(1-u i)-S i ∧ 1/(1-u i)-S i ≤ E := by
      induction i with
      | zero => simp [H0,S0,E0]
      | succ i ih =>
        have hi' : i < K := by omega
        obtain ⟨ss,lo,up⟩ := ih (by omega)
        obtain ⟨v0,vY⟩ := hu (i+1) hi
        obtain ⟨w0,wY⟩ := hu i (by omega)
        obtain ⟨dd,dm⟩ := diff i hi'
        have HP : 0 < 1-u (i+1) := by linarith
        have HQ : 0 < 1-u i := by linarith
        have R : 1/(1-u (i+1))-1/(1-u i) =
            (u (i+1)-u i)/((1-u (i+1))*(1-u i)) := by field_simp;ring
        have R0 : 0 ≤ 1/(1-u (i+1))-1/(1-u i) := by rw [R]; positivity
        have R1 : 1/(1-u (i+1))-1/(1-u i) ≤ δ/(1-Y)^2 := by
          rw [R]
          refine (div_le_div_of_nonneg_right dm (mul_nonneg HP.le HQ.le)).trans ?_
          apply div_le_div_of_nonneg_left dy (sq_pos_of_pos (by linarith))
          simpa [pow_two] using (mul_le_mul (by linarith : 1-Y≤1-u (i+1)) (by linarith : 1-Y≤1-u i) (by linarith : 0≤1-Y) HP.le)
        have I : 1/(1-u (i+1))-S (i+1) =
            u (i+1)*((1/(1-u (i+1))-1/(1-u i))+(1/(1-u i)-S i)) := by
          rw [rec i hi'];field_simp;ring
        refine ⟨?_,?_,?_⟩
        · rw [rec i hi'];linarith [mul_nonneg v0 (show 0 ≤ S i by linarith)]
        · rw [I];exact mul_nonneg v0 (add_nonneg R0 lo)
        · rw [I]
          exact (mul_le_mul vY (add_le_add R1 up) (add_nonneg R0 lo) ((hu 0 (Nat.zero_le _)).1.trans (hu 0 (Nat.zero_le _)).2)).trans stable
    exact H K le_rfl
  let ratio (m a i : ℝ) := i/(a*(m+1-i))
  have ratio_nonneg (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
      (hi : 0 ≤ i) (hi' : i ≤ R) : 0 ≤ ratio m a i ∧ ratio m a i ≤ ratio m a R := by
    have P : 0 < m+1-R := by linarith
    have Q : 0 < m+1-i := by linarith
    unfold ratio
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ R/(a*(m+1-i)) := div_le_div_of_nonneg_right hi' (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hR.le (by positivity) (by gcongr <;> linarith)
  have ratio_diff (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
      (hi : 0 ≤ i) (hi' : i+1 ≤ R) :
      0 ≤ ratio m a (i+1)-ratio m a i ∧
          ratio m a (i+1)-ratio m a i ≤ (2/R)*ratio m a R := by
    let U := m+1-R
    have u0 : 0 < U := by dsimp [U];linarith
    have h1 : U ≤ m+1-i := by dsimp [U];linarith
    have h2 : U ≤ m-i := by dsimp [U];linarith
    have q1 : 0 < m+1-i := by linarith
    have q2 : 0 < m-i := by linarith
    have eq : ratio m a (i+1)-ratio m a i = (m+1)/(a*(m-i)*(m+1-i)) := by
      unfold ratio
      rw [show m+1-(i+1)=m-i by ring]
      field_simp;ring
    have mx : m+1 ≤ 2*U := by dsimp [U];linarith
    have d0 : 0 < a*U*U := by positivity
    have dk : a*U*U ≤ a*(m-i)*(m+1-i) := by gcongr
    rw [eq]
    have mp : 0 < m+1 := by linarith
    refine ⟨div_nonneg mp.le (mul_pos (mul_pos ha q2) q1).le,?_⟩
    calc
      _ ≤ (2*U)/(a*(m-i)*(m+1-i)) := div_le_div_of_nonneg_right mx (by positivity)
      _ ≤ (2*U)/(a*U*U) := div_le_div_of_nonneg_left (by positivity) d0 dk
      _ = _ := by unfold ratio;change _ = (2/R)*(R/(a*U));field_simp <;> ring
  have ratio_cube_diff (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
      (hi : 0 ≤ i) (hi' : i+1 ≤ R) :
      0 ≤ (ratio m a (i+1))^3-(ratio m a i)^3 ∧
          (ratio m a (i+1))^3-(ratio m a i)^3 ≤ (6/R)*(ratio m a R)^3 := by
    let v := ratio m a (i+1);let w:=ratio m a i;let q:=ratio m a R
    obtain ⟨v0,vq⟩ := ratio_nonneg m a R (i+1) ha hR hU (by linarith) hi'
    obtain ⟨w0,wq⟩ := ratio_nonneg m a R i ha hR hU hi (by linarith)
    obtain ⟨D0,DU⟩ := ratio_diff m a R i ha hR hU hi hi'
    change 0 ≤ v-w at D0;change v-w ≤ (2/R)*q at DU
    change 0 ≤ v at v0;change 0 ≤ w at w0;change v ≤ q at vq;change w ≤ q at wq
    have P : 0 ≤ q := v0.trans vq
    have c2 : v^2+v*w+w^2 ≤ 3*q^2 := by
      nlinarith only [mul_self_le_mul_self v0 vq,mul_self_le_mul_self w0 wq,mul_le_mul vq wq w0 P]
    change 0 ≤ v^3-w^3 ∧ v^3-w^3 ≤ (6/R)*q^3
    rw [show v^3-w^3 = (v-w)*(v^2+v*w+w^2) by ring]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ ((2/R)*q)*(3*q^2) := mul_le_mul DU c2 (by positivity) (by positivity)
      _ = _ := by ring
  let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
  let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
  let rev (m a r : ℕ) : ℝ := (num m a r:ℝ)/(term m a r:ℝ)
  have term_pos (m a i : ℕ) (ha : 0 < a) (hi : i ≤ m) : 0 < term m a i := by
    unfold term
    exact pow_pos (mul_pos (Nat.choose_pos hi) (pow_pos ha _)) _
  have num_pos (m a i : ℕ) : 0 < num m a i := by
    have H := single_le_sum (f:=term m a) (fun u _ => Nat.zero_le _) (by simp : 0∈range (i+1))
    have J : term m a 0=1 := by simp [term]
    unfold num;omega
  have num_step (m a i : ℕ) : num m a (i+1)=num m a i+term m a (i+1) := by
    unfold num;rw [sum_range_succ]
  have term_step (m a i : ℕ) : (i+1)^3 * term m a (i+1) = (a*(m-i))^3 * term m a i := by
    have H : (i+1)*(m.choose (i+1)*a^(i+1))=(a*(m-i))*(m.choose i*a^i) := by
      calc _ = (m.choose (i+1)*(i+1))*(a^i*a) := by rw [pow_succ];ring
           _ = _ := by rw [Nat.choose_succ_right_eq];ring
    calc _ = ((i+1)*(m.choose (i+1)*a^(i+1)))^3 := by simp only [term,mul_pow]
         _ = _ := by rw [H];simp only [term,mul_pow]
  have reverse_step (m a i : ℕ) (ha : 0 < a) (hi : i < m) :
      rev m a (i+1) = 1+(ratio m a (i+1))^3 * rev m a i := by
    have p := term_pos m a i ha (by omega)
    have p' := term_pos m a (i+1) ha (by omega)
    have q : 0 < (term m a i:ℝ) := by exact_mod_cast p
    have q' : 0 < (term m a (i+1):ℝ) := by exact_mod_cast p'
    have A : 0 < (a:ℝ) := by exact_mod_cast ha
    have d : 0 < (m:ℝ)-(i:ℝ) := by
      have H : (i:ℝ) < m := by exact_mod_cast hi
      linarith
    have V := congrArg (fun z : ℕ => (z:ℝ)) (term_step m a i)
    push_cast [Nat.cast_sub (by omega : i ≤ m)] at V
    simp only [rev,num_step,Nat.cast_add]
    unfold ratio
    rw [show (m:ℝ)+1-((i:ℝ)+1)=(m:ℝ)-i by ring]
    field_simp [q.ne',q'.ne',A.ne',d.ne']
    nlinarith only [congrArg (fun z : ℝ => z*(num m a i:ℝ)) V]
  have rev_zero (m a : ℕ) : rev m a 0 = 1 := by simp [rev,num,term]
  exact ⟨@ratio_enclosure,@ratio_nonneg,@ratio_cube_diff,@term_pos,@num_pos,@num_step,@term_step,@reverse_step,@rev_zero⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem numPart1 :
    let ratio (m a i : ℝ) := i/(a*(m+1-i))
    let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
    let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
    let rev (m a r : ℕ) : ℝ := (num m a r:ℝ)/(term m a r:ℝ)
    (∀ (m a r : ℕ) (ha : 0 < a) (hr : 0 < r) (hrm : r ≤ m)
        (hU : (r:ℝ) ≤ (m:ℝ)+1-r) (hY : (ratio m a r)^3 < 1), let Y:ℝ := (ratio m a r)^3
        let E:ℝ := Y*(6/(r:ℝ)*Y)/(1-Y)^3
        1 ≤ rev m a r ∧ 0 ≤ 1/(rev m a r)-(1-Y) ∧ 1/(rev m a r)-(1-Y) ≤ E) ∧
    (∀ (m a r : ℕ) (ha : 0 < a) (hrm : r < m), let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
        (num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)) =
          1/((a:ℝ)+1)^3+(t0/((a:ℝ)+1))^3/(rev m a r)) ∧
    (∀ (A T RN t0 kap S : ℝ) (ha : 8 ≤ A) (ts : 1 ≤ T) (ss : 1 ≤ S)
        (tSide : A ≤ t0) (kSide : A < kap) (revLo : 0 ≤ 1/S-(1-(1/kap)^3))
        (mul1 : RN*T=1) (id : RN=1/A^3+(t0/A)^3/S), False) := by
  classical
  let ratio (m a i : ℝ) := i/(a*(m+1-i))
  let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
  let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
  let rev (m a r : ℕ) : ℝ := (num m a r:ℝ)/(term m a r:ℝ)
  obtain ⟨ratio_enclosure,ratio_nonneg,ratio_cube_diff,term_pos,num_pos,num_step,term_step,reverse_step,rev_zero⟩ := @numPart0
  change (∀ (K : ℕ) (u S : ℕ → ℝ) (Y δ E : ℝ)
      (hy : Y < 1) (dy : 0 ≤ δ) (E0 : 0 ≤ E)
      (H0 : u 0=0) (S0 : S 0=1)
      (hu : ∀ i ≤ K, 0 ≤ u i ∧ u i ≤ Y)
      (diff : ∀ i < K, 0 ≤ u (i+1)-u i ∧ u (i+1)-u i ≤ δ)
      (rec : ∀ i < K, S (i+1)=1+u (i+1)*S i)
      (stable : Y*(δ/(1-Y)^2+E) ≤ E), 1 ≤ S K ∧ 0 ≤ 1/(1-u K)-S K ∧ 1/(1-u K)-S K ≤ E) at ratio_enclosure
  change (∀ (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
      (hi : 0 ≤ i) (hi' : i ≤ R), 0 ≤ ratio m a i ∧ ratio m a i ≤ ratio m a R) at ratio_nonneg
  change (∀ (m a R i : ℝ) (ha : 0 < a) (hR : 0 < R) (hU : R ≤ m+1-R)
      (hi : 0 ≤ i) (hi' : i+1 ≤ R), 0 ≤ (ratio m a (i+1))^3-(ratio m a i)^3 ∧
          (ratio m a (i+1))^3-(ratio m a i)^3 ≤ (6/R)*(ratio m a R)^3) at ratio_cube_diff
  change (∀ (m a i : ℕ) (ha : 0 < a) (hi : i ≤ m), 0 < term m a i) at term_pos
  change (∀ (m a i : ℕ), 0 < num m a i) at num_pos
  change (∀ (m a i : ℕ), num m a (i+1)=num m a i+term m a (i+1)) at num_step
  change (∀ (m a i : ℕ), (i+1)^3 * term m a (i+1) = (a*(m-i))^3 * term m a i) at term_step
  change (∀ (m a i : ℕ) (ha : 0 < a) (hi : i < m), rev m a (i+1) = 1+(ratio m a (i+1))^3 * rev m a i) at reverse_step
  change (∀ (m a : ℕ), rev m a 0 = 1) at rev_zero
  have trueEnclosure (m a r : ℕ) (ha : 0 < a) (hr : 0 < r) (hrm : r ≤ m)
      (hU : (r:ℝ) ≤ (m:ℝ)+1-r) (hY : (ratio m a r)^3 < 1) :
      let Y:ℝ := (ratio m a r)^3
      let E:ℝ := Y*(6/(r:ℝ)*Y)/(1-Y)^3
      1 ≤ rev m a r ∧ 0 ≤ 1/(rev m a r)-(1-Y) ∧ 1/(rev m a r)-(1-Y) ≤ E := by
    let R : ℝ := r
    let Y : ℝ := (ratio m a R)^3
    let δ : ℝ := 6/R*Y
    let E : ℝ := Y*δ/(1-Y)^3
    let u := fun k : ℕ => (ratio m a k)^3
    have A : 0 < (a:ℝ) := by exact_mod_cast ha
    have RP : 0<R := by dsimp [R];exact_mod_cast hr
    have Y0 : 0 ≤ Y := by
      have H := (ratio_nonneg m a R R A RP hU RP.le le_rfl).1
      dsimp [Y];positivity
    have Y1 : Y < 1 := hY
    have P : 0 < 1-Y := by linarith
    have d0 : 0 ≤ δ := by dsimp [δ];positivity
    have e0 : 0 ≤ E := by dsimp [E];positivity
    have stable : Y*(δ/(1-Y)^2+E) ≤ E := by dsimp [E];field_simp <;> ring_nf <;> exact le_rfl
    obtain ⟨S,hL,hH⟩ := ratio_enclosure r u (rev m a) Y δ E Y1 d0 e0
        (by simp [u,ratio]) (rev_zero m a) (by
          intro k hk
          have K : (k:ℝ) ≤ R := by dsimp [R];exact_mod_cast hk
          have H := ratio_nonneg m a R k A RP hU (by positivity) K
          exact ⟨pow_nonneg H.1 _,pow_le_pow_left₀ H.1 H.2 3⟩) (by
          intro k hk
          have K : (k:ℝ)+1 ≤ R := by dsimp [R];exact_mod_cast (show k+1≤r by omega)
          simpa [u,Y,δ] using ratio_cube_diff m a R k A RP hU (by positivity) K) (by
          intro k hk;simpa [u] using reverse_step m a k ha (by omega)) stable
    change 1 ≤ rev m a r ∧ 0 ≤ 1/rev m a r-(1-Y) ∧ 1/rev m a r-(1-Y) ≤ E
    change 0 ≤ 1/(1-Y)-rev m a r at hL
    change 1/(1-Y)-rev m a r ≤ E at hH
    let S0 := rev m a r
    have sp : 0 < S0 := by dsimp [S0];linarith
    have eq : 1/S0-(1-Y) = (1/(1-Y)-S0)*(1-Y)/S0 := by field_simp <;> ring
    refine ⟨S,?_,?_⟩
    · change 0 ≤ 1/S0-(1-Y);rw [eq];positivity
    · change 1/S0-(1-Y) ≤ E
      rw [eq]
      apply (div_le_iff₀ sp).mpr
      calc
        _ ≤ E*(1-Y) := mul_le_mul_of_nonneg_right hH P.le
        _ ≤ E*S0 := by apply mul_le_mul_of_nonneg_left _ e0;dsimp [S0];linarith
  have numerator_ratio_id (m a r : ℕ) (ha : 0 < a) (hrm : r < m) :
      let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
      (num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)) =
        1/((a:ℝ)+1)^3+(t0/((a:ℝ)+1))^3/(rev m a r) := by
    let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
    have dp : 0 < (term m a r:ℝ) := by exact_mod_cast term_pos m a r ha (by omega)
    have np : 0 < (num m a r:ℝ) := by exact_mod_cast num_pos m a r
    have ap : 0 < (a:ℝ)+1 := by positivity
    have rp : 0 < (r:ℝ)+1 := by positivity
    have h1 := congrArg (fun z : ℕ => (z:ℝ)) (term_step m a r)
    push_cast [Nat.cast_sub (by omega : r ≤ m)] at h1
    have hT : (term m a (r+1):ℝ)=t0^3*(term m a r:ℝ) := by
      dsimp [t0]
      field_simp [rp.ne']
      linear_combination h1
    rw [num_step,Nat.cast_add,hT]
    unfold rev
    change _ = 1/((a:ℝ)+1)^3+(t0/((a:ℝ)+1))^3/((num m a r:ℝ)/(term m a r:ℝ))
    field_simp [dp.ne',np.ne',ap.ne'] <;> ring
  have wrong_side (A T RN t0 kap S : ℝ) (ha : 8 ≤ A) (ts : 1 ≤ T) (ss : 1 ≤ S)
      (tSide : A ≤ t0) (kSide : A < kap) (revLo : 0 ≤ 1/S-(1-(1/kap)^3))
      (mul1 : RN*T=1) (id : RN=1/A^3+(t0/A)^3/S) : False := by
    have a0 : 0<A := by linarith
    have k0 : 0<kap := by linarith
    have s0 : 0<S := by linarith
    have t1 : 1 ≤ t0/A := (one_le_div a0).mpr tSide
    have ww : 1 ≤ (t0/A)^3 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) t1 3
    have ks : (1/kap)^3 < 1/A^3 := by
      rw [div_pow,one_pow]
      exact one_div_lt_one_div_of_lt (pow_pos a0 3) (pow_lt_pow_left₀ kSide a0.le (by decide))
    have ws := div_le_div_of_nonneg_right ww s0.le
    have rn : 1 < RN := by linarith
    have H := mul_le_mul_of_nonneg_left ts (by linarith : 0≤RN)
    linarith
  exact ⟨@trueEnclosure,@numerator_ratio_id,@wrong_side⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem numPart2 :
    let ratio (m a i : ℝ) := i/(a*(m+1-i))
    (∀ (R U A a u t0 kap : ℝ) (hr : 1 ≤ R) (hU : R ≤ U) (hA : 8 ≤ A)
        (aA : A=a+1) (ul : -a-2 ≤ u)
        (tk : t0=a*(U-1)/(R+1)) (ck : kap=a*U/R) (kapid : kap=A+(a+u)/R), 0 < kap ∧ 0 ≤ t0 ∧ t0 ≤ kap ∧ (1/kap)^3 ≤ 2/A^3 ∧
        (R+1)*(1-t0/kap) ≤ 2 ∧ 1-u/A ≤ 17/8) ∧
    (∀ (n R A Y : ℝ) (hR : 1 ≤ R) (hA : 8 ≤ A) (hn : n=R+1)
        (hy : 0 ≤ Y) (Y1 : Y ≤ 2/A^3), n*(Y*(6/R*Y)/(1-Y)^3) ≤ 1/A^3) ∧
    (∀ (n A c t0 kap S E RN : ℝ) (hn : 10 ≤ n) (ha : 8 ≤ A)
        (hc0 : 0 ≤ c) (hc1 : c ≤ 17/8) (hs : 1 ≤ S) (hk : 0 < kap)
        (tRel : t0/A=1-c/n) (t0n : 0 ≤ t0) (t0le : t0 ≤ kap)
        (ratio : n*(1-t0/kap) ≤ 2)
        (revLo : 0 ≤ 1/S-(1-(1/kap)^3)) (revHi : 1/S-(1-(1/kap)^3) ≤ E)
        (Ebound : n*E ≤ 1/A^3) (calcRN : RN=1/A^3+(t0/A)^3/S), |n*(1-RN)-3*c| ≤ 14/n+7/A^3) := by
  classical
  let ratio (m a i : ℝ) := i/(a*(m+1-i))
  have geomBudget (R U A a u t0 kap : ℝ) (hr : 1 ≤ R) (hU : R ≤ U) (hA : 8 ≤ A)
      (aA : A=a+1) (ul : -a-2 ≤ u)
      (tk : t0=a*(U-1)/(R+1)) (ck : kap=a*U/R) (kapid : kap=A+(a+u)/R) :
      0 < kap ∧ 0 ≤ t0 ∧ t0 ≤ kap ∧ (1/kap)^3 ≤ 2/A^3 ∧
      (R+1)*(1-t0/kap) ≤ 2 ∧ 1-u/A ≤ 17/8 := by
    have P : 0<R := by linarith
    have A0 : 0<A := by linarith
    have a0 : 0<a := by linarith
    have U0 : 0<U := by linarith
    have kp : 0<kap := by rw [ck];positivity
    have tp : 0≤t0 := by rw [tk];exact div_nonneg (mul_nonneg a0.le (by linarith)) (by linarith)
    have rg : t0/kap = (R/(R+1))*(1-1/U) := by rw [tk,ck];field_simp <;> ring
    have t1 : t0/kap ≤ 1 := by
      rw [rg]
      apply (mul_le_mul (show R/(R+1)≤1 from (div_le_one (by linarith)).mpr (by linarith))
          (show 1-1/U≤1 by linarith [div_nonneg (show (0:ℝ)≤1 by norm_num) U0.le])
          (show 0≤1-1/U by have H := (div_le_one U0).mpr (show 1≤U by linarith);linarith)
          (show (0:ℝ)≤1 by norm_num)).trans
      norm_num
    have ratio : (R+1)*(1-t0/kap) ≤ 2 := by
      rw [rg]
      have id : (R+1)*(1-R/(R+1)*(1-1/U))=1+R/U := by field_simp <;> ring
      rw [id];linarith [(div_le_one U0).mpr hU]
    have k4 : (4/5)*A ≤ kap := by
      have lo : a ≤ kap := by rw [ck];exact (le_div_iff₀ P).mpr (mul_le_mul_of_nonneg_left hU a0.le)
      linarith
    have powB : (1/kap)^3 ≤ 2/A^3 := by
      rw [div_pow,one_pow]
      apply (div_le_div_iff₀ (pow_pos kp 3) (pow_pos A0 3)).mpr
      have F := pow_le_pow_left₀ (by positivity : 0 ≤ (4/5)*A) k4 3
      nlinarith only [F,pow_nonneg A0.le 3]
    have cmax : 1-u/A ≤ 17/8 := by
      have uA : -(9/8) ≤ u/A := (le_div_iff₀ A0).mpr (by linarith)
      linarith
    exact ⟨kp,tp,(div_le_one kp).mp t1,powB,ratio,cmax⟩
  have reverse_error (n R A Y : ℝ) (hR : 1 ≤ R) (hA : 8 ≤ A) (hn : n=R+1)
      (hy : 0 ≤ Y) (Y1 : Y ≤ 2/A^3) :
      n*(Y*(6/R*Y)/(1-Y)^3) ≤ 1/A^3 := by
    have P : 0<A := by linarith
    have Q : 0<R := by linarith
    have A3 : 512 ≤ A^3 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) hA 3]
    have B : Y*A^3 ≤ 2 := (le_div_iff₀ (pow_pos P 3)).mp Y1
    have small : Y ≤ 1/10 := by
      have H := mul_le_mul_of_nonneg_left A3 hy
      nlinarith
    have base : (1/2:ℝ) ≤ (1-Y)^3 := by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) (by linarith : 9/10 ≤ 1-Y) 3
      nlinarith
    have Pos : 0<1-Y := by linarith
    have H2 : (Y*A^3)^2 ≤ 4 := by nlinarith only [mul_self_le_mul_self (mul_nonneg hy (pow_pos P 3).le) B]
    have D : n*(Y*(6/R*Y)/(1-Y)^3)*A^3 ≤ 1 := by
      have hnr : n ≤ 2*R := by linarith
      have hq : 6*n*Y^2*A^3 ≤ R*(1-Y)^3 := by
        have hh := mul_le_mul_of_nonneg_right hnr (show 0≤6*Y^2*A^3 by positivity)
        have A32 : Y ≤ 2/512 := by
          apply Y1.trans
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) A3
        have E : 12*Y^2*A^3 ≤ 1/2 := by
          have hprod := mul_le_mul (by exact A32) B (by positivity : 0≤Y*A^3) (by norm_num : 0≤(2:ℝ)/512)
          nlinarith
        have EU := mul_le_mul_of_nonneg_left (E.trans base) Q.le
        nlinarith only [hh,EU]
      field_simp [Q.ne',Pos.ne']
      nlinarith only [hq]
    exact (le_div_iff₀ (pow_pos P 3)).mpr D
  have upper_ratio (n A c t0 kap S E RN : ℝ) (hn : 10 ≤ n) (ha : 8 ≤ A)
      (hc0 : 0 ≤ c) (hc1 : c ≤ 17/8) (hs : 1 ≤ S) (hk : 0 < kap)
      (tRel : t0/A=1-c/n) (t0n : 0 ≤ t0) (t0le : t0 ≤ kap)
      (ratio : n*(1-t0/kap) ≤ 2)
      (revLo : 0 ≤ 1/S-(1-(1/kap)^3)) (revHi : 1/S-(1-(1/kap)^3) ≤ E)
      (Ebound : n*E ≤ 1/A^3) (calcRN : RN=1/A^3+(t0/A)^3/S) :
      |n*(1-RN)-3*c| ≤ 14/n+7/A^3 := by
    have N : 0<n := by linarith
    have H : 0<A := by linarith
    have wt : 0 ≤ t0/A := div_nonneg t0n H.le
    have wl : t0/A ≤ 1 := by rw [tRel];linarith [div_nonneg hc0 N.le]
    have K : 0 ≤ t0/kap := div_nonneg t0n hk.le
    have K1 : t0/kap ≤ 1 := (div_le_one hk).mpr t0le
    have R0 : 0 ≤ n*(1-(t0/kap)^3) := by
      have HH := pow_le_pow_left₀ K K1 3
      exact mul_nonneg N.le (sub_nonneg.mpr (by simpa using HH))
    have R1 : n*(1-(t0/kap)^3) ≤ 6 := by
      have HH : 1+t0/kap+(t0/kap)^2 ≤ 3 := by
        nlinarith only [K1, mul_self_le_mul_self K K1]
      have Q := mul_le_mul_of_nonneg_left HH (mul_nonneg N.le (sub_nonneg.mpr K1))
      nlinarith only [Q,ratio]
    let e := 1/S-(1-(1/kap)^3)
    have e0 : 0 ≤ e := revLo
    have e1 : n*(t0/A)^3*e ≤ 1/A^3 := by
      have hh := pow_le_pow_left₀ wt wl 3
      norm_num1 at hh
      have QR := mul_le_mul_of_nonneg_right hh e0
      change e ≤ E at revHi
      calc n*(t0/A)^3*e = n*((t0/A)^3*e) := by ring
           _ ≤ n*e := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using QR) N.le
           _ ≤ n*E := mul_le_mul_of_nonneg_left revHi N.le
           _ ≤ _ := Ebound
    have eq : RN = (t0/A)^3+(1-(t0/kap)^3)/A^3+(t0/A)^3*e := by rw [calcRN];dsimp [e];ring
    have tpos : 0 ≤ c/n := div_nonneg hc0 N.le
    have tsmall : c/n ≤ 1 := sub_nonneg.mp (tRel ▸ wt)
    have Z0 : 0 ≤ n*((1-c/n)^3-(1-3*c/n)) := by
      have T : (1-c/n)^3-(1-3*c/n)=(c/n)^2*(3-c/n) := by ring
      rw [T];exact mul_nonneg N.le (mul_nonneg (sq_nonneg _) (by linarith))
    have Z1 : n*((1-c/n)^3-(1-3*c/n)) ≤ 14/n := by
      apply (le_div_iff₀ N).mpr
      have E0 : 0 ≤ c^3/n := by positivity
      have E1 : c^2 ≤ (17/8:ℝ)^2 := by nlinarith only [mul_self_le_mul_self hc0 hc1]
      have eq1 : n*((1-c/n)^3-(1-3*c/n))*n = 3*c^2-c^3/n := by field_simp;ring
      rw [eq1];linarith
    have divA := div_le_div_of_nonneg_right R1 (pow_pos H 3).le
    have divA0 := div_nonneg R0 (pow_pos H 3).le
    have Q0 : 0≤n*(t0/A)^3*e := by positivity
    have Ebase : n*(1-3*c/n)=n-3*c := by field_simp <;> ring
    have Etotal : n*(1-RN)-3*c =
        -(n*((1-c/n)^3-(1-3*c/n))+n*(1-(t0/kap)^3)/A^3+n*(t0/A)^3*e) := by
      rw [eq,← tRel]
      linear_combination -Ebase
    rw [Etotal,abs_neg,abs_of_nonneg (add_nonneg (add_nonneg Z0 divA0) Q0)]
    calc _ ≤ (14/n+6/A^3)+1/A^3 := add_le_add (add_le_add Z1 divA) e1
         _ = _ := by ring
  exact ⟨@geomBudget,@reverse_error,@upper_ratio⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem numPart3 :
    let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
    let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
    let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
    let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
    (∀ (m a r : ℕ) (ha : 7 ≤ a) (hm : 5 ≤ m)
        (hr : r ≤ middle a m), (2*r ≤ m+1) ∧ (-(a:ℤ)-2 ≤ (a:ℤ)*m-(2*a+1)*r)) ∧
    (∀ (m a r : ℕ) (ha : 0 < a)
        (H : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)), ((num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)))*
          ((((a:ℝ)+1)^3*(denom r a 3:ℝ))/(denom (r+1) a 3:ℝ))=1) ∧
    (∀ (m a R u : ℝ) (ha : 0<a) (hr : 0<R) (hu : u=a*m-(2*a+1)*R), a*(m-R)/(R+1)/(a+1)=1-(1-u/(a+1))/(R+1) ∧
        a*(m+1-R)/R=(a+1)+(a+u)/R) := by
  classical
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
  let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
  obtain ⟨ratio_enclosure,ratio_nonneg,ratio_cube_diff,term_pos,num_pos,num_step,term_step,reverse_step,rev_zero⟩ := @numPart0
  have windowGeometry (m a r : ℕ) (ha : 7 ≤ a) (hm : 5 ≤ m)
      (hr : r ≤ middle a m) :
      (2*r ≤ m+1) ∧ (-(a:ℤ)-2 ≤ (a:ℤ)*m-(2*a+1)*r) := by
    have P : 0 < 2*a+1 := by omega
    have R := (Nat.le_div_iff_mul_le P).mp hr
    have R' : (r:ℤ)*(2*a+1) ≤ (a:ℤ)*m+a+2 := by exact_mod_cast R
    constructor
    · by_contra! h
      have H := Nat.mul_le_mul_right (2*a+1) h
      nlinarith
    · linarith
  have peak_eq_nat (m a r : ℕ) :
      OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=(num m a r:ℝ)/(denom r a 3:ℝ) := by
    unfold OMA.S_arxiv_2604_14639.x num term denom
    push_cast
    rfl
  have actualTie (m a r : ℕ) (ha : 0 < a)
      (H : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)) :
      ((num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)))*
        ((((a:ℝ)+1)^3*(denom r a 3:ℝ))/(denom (r+1) a 3:ℝ))=1 := by
    have D (k : ℕ) : 0 < denom k a 3 := by
      unfold denom
      have HH := Finset.single_le_sum (f:=fun i => (k.choose i*a^i)^3) (fun i _ => Nat.zero_le _)
         (by simp : 0∈Finset.range (k+1))
      simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow] at HH
      omega
    have d0 : (denom r a 3:ℝ) ≠ 0 := by exact_mod_cast (D r).ne'
    have d1 : (denom (r+1) a 3:ℝ) ≠ 0 := by exact_mod_cast (D (r+1)).ne'
    have n0 : (num m a r:ℝ) ≠ 0 := by exact_mod_cast (num_pos m a r).ne'
    have a0 : (a:ℝ)+1 ≠ 0 := by positivity
    rw [peak_eq_nat,peak_eq_nat] at H
    have V := (div_eq_div_iff d0 d1).mp H
    field_simp [a0,n0,d1]
    nlinarith only [V]
  have centerAlgebra (m a R u : ℝ) (ha : 0<a) (hr : 0<R) (hu : u=a*m-(2*a+1)*R) :
      a*(m-R)/(R+1)/(a+1)=1-(1-u/(a+1))/(R+1) ∧
      a*(m+1-R)/R=(a+1)+(a+u)/R := by
    rw [hu]
    constructor <;> field_simp <;> ring
  exact ⟨@windowGeometry,@actualTie,@centerAlgebra⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem numPart4 :
    let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
    let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
    let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
    let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
    (∀ (m a r : ℕ) (ha : 7 ≤ a) (hm : 5 ≤ m) (hr : 9 ≤ r)
        (win : r ≤ middle a m)
        (tie : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1))
        (T : ℝ) (hT : T=((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ))
        (t1 : 1 ≤ T), let A : ℝ := (a:ℝ)+1
        let u : ℝ := (a:ℝ)*m-(2*a+1)*r
        let n : ℝ := (r:ℝ)+1
        let RN := (num m a (r+1):ℝ)/(A^3*(num m a r:ℝ))
        |n*(1-RN)-3*(1-u/A)| ≤ 14/n+7/A^3) := by
  classical
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let ratio (m a i : ℝ) := i/(a*(m+1-i))
  let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
  let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
  let rev (m a r : ℕ) : ℝ := (num m a r:ℝ)/(term m a r:ℝ)
  obtain ⟨trueEnclosure,numerator_ratio_id,wrong_side⟩ := @numPart1
  obtain ⟨geomBudget,reverse_error,upper_ratio⟩ := @numPart2
  obtain ⟨windowGeometry,actualTie,centerAlgebra⟩ := @numPart3
  change (∀ (m a r : ℕ) (ha : 0 < a) (hr : 0 < r) (hrm : r ≤ m)
      (hU : (r:ℝ) ≤ (m:ℝ)+1-r) (hY : (ratio m a r)^3 < 1), let Y:ℝ := (ratio m a r)^3
      let E:ℝ := Y*(6/(r:ℝ)*Y)/(1-Y)^3
      1 ≤ rev m a r ∧ 0 ≤ 1/(rev m a r)-(1-Y) ∧ 1/(rev m a r)-(1-Y) ≤ E) at trueEnclosure
  change (∀ (m a r : ℕ) (ha : 0 < a) (hrm : r < m), let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/((r:ℝ)+1)
      (num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)) =
        1/((a:ℝ)+1)^3+(t0/((a:ℝ)+1))^3/(rev m a r)) at numerator_ratio_id
  change (∀ (A T RN t0 kap S : ℝ) (ha : 8 ≤ A) (ts : 1 ≤ T) (ss : 1 ≤ S)
      (tSide : A ≤ t0) (kSide : A < kap) (revLo : 0 ≤ 1/S-(1-(1/kap)^3))
      (mul1 : RN*T=1) (id : RN=1/A^3+(t0/A)^3/S), False) at wrong_side
  change (∀ (R U A a u t0 kap : ℝ) (hr : 1 ≤ R) (hU : R ≤ U) (hA : 8 ≤ A)
      (aA : A=a+1) (ul : -a-2 ≤ u)
      (tk : t0=a*(U-1)/(R+1)) (ck : kap=a*U/R) (kapid : kap=A+(a+u)/R), 0 < kap ∧ 0 ≤ t0 ∧ t0 ≤ kap ∧ (1/kap)^3 ≤ 2/A^3 ∧
      (R+1)*(1-t0/kap) ≤ 2 ∧ 1-u/A ≤ 17/8) at geomBudget
  change (∀ (n R A Y : ℝ) (hR : 1 ≤ R) (hA : 8 ≤ A) (hn : n=R+1)
      (hy : 0 ≤ Y) (Y1 : Y ≤ 2/A^3), n*(Y*(6/R*Y)/(1-Y)^3) ≤ 1/A^3) at reverse_error
  change (∀ (n A c t0 kap S E RN : ℝ) (hn : 10 ≤ n) (ha : 8 ≤ A)
      (hc0 : 0 ≤ c) (hc1 : c ≤ 17/8) (hs : 1 ≤ S) (hk : 0 < kap)
      (tRel : t0/A=1-c/n) (t0n : 0 ≤ t0) (t0le : t0 ≤ kap)
      (ratio : n*(1-t0/kap) ≤ 2)
      (revLo : 0 ≤ 1/S-(1-(1/kap)^3)) (revHi : 1/S-(1-(1/kap)^3) ≤ E)
      (Ebound : n*E ≤ 1/A^3) (calcRN : RN=1/A^3+(t0/A)^3/S), |n*(1-RN)-3*c| ≤ 14/n+7/A^3) at upper_ratio
  change (∀ (m a r : ℕ) (ha : 7 ≤ a) (hm : 5 ≤ m)
      (hr : r ≤ middle a m), (2*r ≤ m+1) ∧ (-(a:ℤ)-2 ≤ (a:ℤ)*m-(2*a+1)*r)) at windowGeometry
  change (∀ (m a r : ℕ) (ha : 0 < a)
      (H : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)), ((num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)))*
        ((((a:ℝ)+1)^3*(denom r a 3:ℝ))/(denom (r+1) a 3:ℝ))=1) at actualTie
  change (∀ (m a R u : ℝ) (ha : 0<a) (hr : 0<R) (hu : u=a*m-(2*a+1)*R), a*(m-R)/(R+1)/(a+1)=1-(1-u/(a+1))/(R+1) ∧
      a*(m+1-R)/R=(a+1)+(a+u)/R) at centerAlgebra
  have windowNum (m a r : ℕ) (ha : 7 ≤ a) (hm : 5 ≤ m) (hr : 9 ≤ r)
      (win : r ≤ middle a m)
      (tie : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1))
      (T : ℝ) (hT : T=((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ))
      (t1 : 1 ≤ T) :
      let A : ℝ := (a:ℝ)+1
      let u : ℝ := (a:ℝ)*m-(2*a+1)*r
      let n : ℝ := (r:ℝ)+1
      let RN := (num m a (r+1):ℝ)/(A^3*(num m a r:ℝ))
      |n*(1-RN)-3*(1-u/A)| ≤ 14/n+7/A^3 := by
    let A : ℝ := (a:ℝ)+1
    let u : ℝ := (a:ℝ)*m-(2*a+1)*r
    let n : ℝ := (r:ℝ)+1
    let U : ℝ := (m:ℝ)+1-r
    let t0 : ℝ := (a:ℝ)*((m:ℝ)-r)/n
    let kap : ℝ := (a:ℝ)*U/r
    let Y := (1/kap)^3
    let E := Y*(6/(r:ℝ)*Y)/(1-Y)^3
    let S := rev m a r
    let RN := (num m a (r+1):ℝ)/(A^3*(num m a r:ℝ))
    have hrp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
    have hr1 : 1≤(r:ℝ) := by exact_mod_cast (show 1≤r by omega)
    have na : 10≤n := by
      have X : 9≤(r:ℝ) := by exact_mod_cast hr
      dsimp [n];linarith
    have AA : 8≤A := by
      have X : 7≤(a:ℝ) := by exact_mod_cast ha
      dsimp [A];linarith
    have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
    have A0 : 0<A := by linarith
    have N0 : 0<n := by linarith
    obtain ⟨rm,ul⟩ := windowGeometry m a r ha hm win
    have ur : (r:ℝ)≤U := by
      have L : 2*(r:ℝ) ≤ m+1 := by exact_mod_cast rm
      dsimp [U];linarith
    have uL : -(a:ℝ)-2 ≤ u := by dsimp [u];exact_mod_cast ul
    have U0 : 0<U := hrp.trans_le ur
    obtain ⟨tc,kc⟩ := centerAlgebra m a r u ap hrp rfl
    change t0/A=1-(1-u/A)/n at tc
    change kap=A+((a:ℝ)+u)/r at kc
    have dt : t0=(a:ℝ)*(U-1)/n := by dsimp [t0,U];ring
    obtain ⟨kp,tp,tk,Yub,diff,cb⟩ := geomBudget r U A a u t0 kap hr1 ur AA rfl uL dt rfl kc
    have Ys : Y<1 := by
      have B : 512≤A^3 := by
        calc (512:ℝ) = 8^3 := by norm_num
             _ ≤ A^3 := pow_le_pow_left₀ (by norm_num) AA 3
      have V : 2/A^3<1 := (div_lt_one (pow_pos A0 3)).mpr (by linarith)
      exact Yub.trans_lt V
    have ra : ratio m a r=1/kap := by
      change (r:ℝ)/((a:ℝ)*U)=1/((a:ℝ)*U/r)
      field_simp [hrp.ne',U0.ne',ap.ne'] <;> ring
    obtain ⟨S1,e0,eU⟩ := trueEnclosure m a r (by omega) (by omega) (by omega) ur (by rw [ra];exact Ys)
    rw [ra] at e0 eU
    have ecap := reverse_error n r A Y hr1 AA rfl (by dsimp [Y];positivity) Yub
    have numId := numerator_ratio_id m a r (by omega) (by omega)
    have mul1 : RN*T=1 := by rw [hT];exact actualTie m a r (by omega) tie
    by_cases side : u<A
    · have c0 : 0≤1-u/A := sub_nonneg.mpr ((div_le_one A0).mpr side.le)
      exact upper_ratio n A (1-u/A) t0 kap S E RN na AA c0 cb S1 kp tc tp tk diff e0 eU ecap numId
    · push_neg at side
      have ts : A≤t0 := by
        have c0 : 1-u/A ≤ 0 := sub_nonpos.mpr ((one_le_div A0).mpr side)
        have V : 1 ≤ t0/A := by rw [tc];linarith [div_nonpos_of_nonpos_of_nonneg c0 N0.le]
        exact (one_le_div A0).mp V
      have ks : A<kap := by rw [kc];linarith [div_pos (show 0<(a:ℝ)+u by linarith) hrp]
      exact (wrong_side A T RN t0 kap S AA t1 S1 ts ks e0 mul1 numId).elim
  exact @windowNum
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
theorem denAbsTransfer (w ℓ m u:ℝ) (P:0<ℓ) (L:9*ℓ^5 ≤ m) (U:|w|≤u) (B:u≤13*9*ℓ^5) :
    |w/m|≤13 := by
  have M:0 < m := lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos P 5)) L
  rw [abs_div,abs_of_pos M]
  apply (div_le_iff₀ M).mpr
  exact U.trans (B.trans (by linarith only [L]))
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart0 :
    let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
    let Inner := List (List ℤ)
    let val2 (p : Inner) (b t : ℝ) : ℝ :=
      horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
    let up2 (p : Inner) : ℚ :=
      horner (fun q => horner (fun a : ℤ => (a.natAbs : ℚ)) (1/1000) q) (1/7) p
    (∀ {α : Type} (f g : α → ℝ) (x X : ℝ) (l : List α)
        (hx : |x| ≤ X) (h : ∀ a ∈ l, |f a| ≤ g a), |horner f x l| ≤ horner g X l) ∧
    (∀ (p : Inner) (b t : ℝ) (hb : |b| ≤ 1/7) (ht : |t| ≤ 1/1000), |val2 p b t| ≤ (up2 p : ℝ)) := by
  classical
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  have real_horner_bound {α : Type} (f g : α → ℝ) (x X : ℝ) (l : List α)
      (hx : |x| ≤ X) (h : ∀ a ∈ l, |f a| ≤ g a) : |horner f x l| ≤ horner g X l := by
    induction l with
    | nil => simp [horner,List.foldr_cons,List.foldr_nil]
    | cons a l ih =>
      simp only [horner,List.foldr_cons,List.foldr_nil]
      refine (abs_add_le _ _).trans (add_le_add (h a (by simp)) ?_)
      rw [abs_mul]
      exact mul_le_mul hx (ih (fun u hu => h u (by simp [hu]))) (abs_nonneg _) ((abs_nonneg _).trans hx)
  have real_rat_horner {α : Type} (f : α → ℚ) (x : ℚ) (l : List α) :
      ((horner f x l : ℚ) : ℝ) = horner (fun a => (f a : ℝ)) (x : ℝ) l := by
    induction l with
    | nil => simp [horner,List.foldr_cons,List.foldr_nil]
    | cons a l ih => simp [horner,List.foldr_cons,List.foldr_nil, ih]
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let up2 (p : Inner) : ℚ :=
    horner (fun q => horner (fun a : ℤ => (a.natAbs : ℚ)) (1/1000) q) (1/7) p
  have val2_bound (p : Inner) (b t : ℝ) (hb : |b| ≤ 1/7) (ht : |t| ≤ 1/1000) :
      |val2 p b t| ≤ (up2 p : ℝ) := by
    unfold val2 up2
    rw [real_rat_horner]
    apply real_horner_bound
    · norm_num at hb ⊢
      exact hb
    · intro l hl
      rw [real_rat_horner]
      apply real_horner_bound
      · norm_num at ht ⊢
        exact ht
      · intro a ha
        simp
  exact ⟨@real_horner_bound,@val2_bound⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart1 :
    let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
    let Inner := List (List ℤ)
    let val2 (p : Inner) (b t : ℝ) : ℝ :=
      horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
    let rows : List (ℕ × Inner) := [
      (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
      (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
      (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
      (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
      (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
      (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
      (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
      (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
      (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
      (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
      (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
    ]
    let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
    let upper (y : ℝ) : ℝ := horner (fun r : ℕ × Inner => (r.1 : ℝ)) y rows
    let low (y : ℝ) := 1 + (40/49)*y+(43/49)*y^2
    let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
    let massCert (x b t : ℝ) := (shape x b)^2*(shape (x+t) b)^2*shape (x+2*t) b *
      shape 0 b*shape t b*(1+b)
    (∀ (y b t : ℝ) (hy : 0 ≤ y) (hb : |b| ≤ 1/7) (ht : |t| ≤ 1/1000), |raw y b t| ≤ upper y) ∧
    (∀ (y : ℝ) (hy : 0 ≤ y), upper y ≤ 13*9*(low y)^5) ∧
    (∀ (y b : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7), low y ≤ shape (y-1) b) ∧
    (∀ (y b t : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7) (ht : 0 ≤ t), 9 * (low y)^5 ≤ massCert (y-1) b t) := by
  classical
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let up2 (p : Inner) : ℚ :=
    horner (fun q => horner (fun a : ℤ => (a.natAbs : ℚ)) (1/1000) q) (1/7) p
  obtain ⟨real_horner_bound,val2_bound⟩ := @denPart0
  let rows : List (ℕ × Inner) := [
    (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
    (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
    (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
    (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
    (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
    (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
    (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
    (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
    (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
    (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
    (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
  ]
  let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
  let upper (y : ℝ) : ℝ := horner (fun r : ℕ × Inner => (r.1 : ℝ)) y rows
  have rows_ok : rows.all (fun r => decide (up2 r.2 ≤ (r.1 : ℚ))) = true := by
    norm_num [rows,List.all_cons,List.all_nil,up2,horner,List.foldr_cons,List.foldr_nil]
  have raw_bound (y b t : ℝ) (hy : 0 ≤ y) (hb : |b| ≤ 1/7) (ht : |t| ≤ 1/1000) :
      |raw y b t| ≤ upper y := by
    apply real_horner_bound _ _ y y rows (by simpa [abs_of_nonneg hy])
    intro r hr
    have hh := List.all_eq_true.mp rows_ok r hr
    have hq : up2 r.2 ≤ (r.1 : ℚ) := of_decide_eq_true hh
    exact (val2_bound r.2 b t hb ht).trans (by exact_mod_cast hq)
  let low (y : ℝ) := 1 + (40/49)*y+(43/49)*y^2
  have upper_bound (y : ℝ) (hy : 0 ≤ y) : upper y ≤ 13*9*(low y)^5 := by
    apply sub_nonneg.mp
    simp only [upper,horner,List.foldr_cons,List.foldr_nil,rows,low]
    ring_nf
    positivity
  let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  let massCert (x b t : ℝ) := (shape x b)^2*(shape (x+t) b)^2*shape (x+2*t) b *
    shape 0 b*shape t b*(1+b)
  have low_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ low y := by unfold low; positivity
  have low_mono (y d : ℝ) (hy : 0 ≤ y) (hd : 0 ≤ d) : low y ≤ low (y+d) := by
    apply sub_nonneg.mp
    unfold low; ring_nf; positivity
  have shape_lower (y b : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7) :
      low y ≤ shape (y-1) b := by
    have H1 : 0 ≤ (1/7-b)*(9/7+2*b)*y := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') (by linarith)) hy
    have H2 : 0 ≤ (1/7-b)*(6/7-b)*y^2 := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') (by linarith)) (sq_nonneg _)
    unfold low shape
    nlinarith [sq_nonneg b]
  have shifted_lower (y b d : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7) (hd : 0 ≤ d) :
      low y ≤ shape (y-1+d) b := by
    have H := (low_mono y d hy hd).trans (shape_lower (y+d) b (by positivity) hb hb')
    rw [show y-1+d=y+d-1 by ring]
    exact H
  have mass_lower (y b t : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7) (ht : 0 ≤ t) :
      9 * (low y)^5 ≤ massCert (y-1) b t := by
    have L := low_nonneg y hy
    have h0 := shape_lower y b hy hb hb'
    have h1 := shifted_lower y b t hy hb hb' ht
    have h2 := shifted_lower y b (2*t) hy hb hb' (by positivity)
    have st : 3 ≤ shape t b := by
      unfold shape
      have := mul_nonneg (by linarith : 0 ≤ 1-b) ht
      have hh := mul_nonneg (by nlinarith [sq_nonneg b] : 0 ≤ 1-b+b^2) (sq_nonneg t)
      nlinarith
    have sz : (3:ℝ) = shape 0 b := by simp [shape]
    have P0 := L.trans h0
    have P1 := L.trans h1
    have P2 := L.trans h2
    have PT : 0 ≤ shape t b := by linarith
    have PS : 0 ≤ shape 0 b := by linarith
    have PB : 0 ≤ 1+b := by linarith
    calc
      _ = (low y)^2*(low y)^2*low y*3*3*1 := by ring
      _ ≤ _ := by
        unfold massCert
        gcongr <;> (first | assumption | exact sz.le | positivity | linarith)
  exact ⟨@raw_bound,@upper_bound,@shape_lower,@mass_lower⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart2 :
    let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
    let Inner := List (List ℤ)
    let val2 (p : Inner) (b t : ℝ) : ℝ :=
      horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
    let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
    let n1Rows : List Inner := [[[3,3],[12,9],[18,9],[12,3],[3]],[[6],[9,-12],[-9,-27],[-21,-18],[-9,-3]],[[],[-21],[-36,18],[-9,27],[6,9]],[[],[],[27],[33,-12],[6,-9]],[[],[],[],[-15],[-9,3]],[[],[],[],[],[3]]]
    let n1 (y b t : ℝ) := horner (fun r => val2 r b t) y n1Rows
    let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
    let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
    let sqrD (y b : ℝ) := shape (y-1) b
    let num0 (y b : ℝ) := (y-1)*(3+(1-b)*(y-1))
    let kick (y b : ℝ) := (1-b*(y-1))^3
    (∀ (y b t : ℝ), t*n1 y b t = kick y b*(num0 (y+t) b*sqrD y b-num0 y b*sqrD (y+t) b)) ∧
    (∀ (y b t : ℝ), (y-1)*n2 y b t = n1 y b t*sqrD 1 b*sqrD (1+t) b
          - n1 1 b t*sqrD y b*sqrD (y+t) b) := by
  classical
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  let n1Rows : List Inner := [[[3,3],[12,9],[18,9],[12,3],[3]],[[6],[9,-12],[-9,-27],[-21,-18],[-9,-3]],[[],[-21],[-36,18],[-9,27],[6,9]],[[],[],[27],[33,-12],[6,-9]],[[],[],[],[-15],[-9,3]],[[],[],[],[],[3]]]
  let n1 (y b t : ℝ) := horner (fun r => val2 r b t) y n1Rows
  let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
  let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
  let sqrD (y b : ℝ) := shape (y-1) b
  let num0 (y b : ℝ) := (y-1)*(3+(1-b)*(y-1))
  let kick (y b : ℝ) := (1-b*(y-1))^3
  have cert_first (y b t : ℝ) :
      t*n1 y b t = kick y b*(num0 (y+t) b*sqrD y b-num0 y b*sqrD (y+t) b) := by
    simp only [n1,n1Rows,val2,horner,List.foldr_cons,List.foldr_nil,kick,num0,sqrD,shape]
    push_cast
    ring
  have cert_divided (y b t : ℝ) :
      (y-1)*n2 y b t = n1 y b t*sqrD 1 b*sqrD (1+t) b
        - n1 1 b t*sqrD y b*sqrD (y+t) b := by
    simp only [n1,n1Rows,n2,n2Rows,val2,horner,List.foldr_cons,List.foldr_nil,sqrD,shape]
    push_cast
    ring
  exact ⟨@cert_first,@cert_divided⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denTailInner :
    let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
    let Inner := List (List ℤ)
    let val2 (p : Inner) (b t : ℝ) : ℝ :=
      horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
    let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
    let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
    let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
    let sqrD (y b : ℝ) := shape (y-1) b
    let middleRows : List Inner := [[[0,162,414,498,354,132,24],[-81,711,1395,1092,516,132,24],[-567,1080,1107,-336,-588,-276,-24],[-1701,720,-738,-1635,-375,132,96],[-2835,1044,-810,447,1131,318,48],[-2835,2862,243,1434,-69,-498,-48],[-1701,3816,-1125,-228,-948,-78,120],[-567,2520,-2808,129,309,240,24],[-81,810,-1998,1365,195,-222,-24],[0,99,-540,852,-381,-78,48],[0,0,-36,126,-144,54]],[[162,918,1674,1617,783,186,12],[729,2799,2619,978,-234,-210,-60],[1404,1791,-3564,-4317,-2286,-402,-48],[2187,-1377,-6588,447,2592,1518,156],[4050,-585,792,7194,1134,-672,-372],[5967,153,1269,-1290,-4977,-480,120],[5184,-4131,-3618,-3039,918,2046,60],[2349,-6219,558,3489,1458,-498,-348],[432,-3177,4590,597,-2367,-78,168],[0,-540,2214,-2112,-243,714,-84],[0,0,198,-540,414,-36,-36]],[[432,1710,2592,1737,549,60],[1107,1629,-270,-2241,-1341,-300],[162,-5553,-7830,-4716,-873,-132],[-1566,-6732,4752,9072,5814,1248,144],[-1755,585,12933,-459,-5409,-3138,-360],[-2673,-1494,-2727,-12996,-126,2274,648],[-4428,-4527,-783,4941,7956,-600,-576],[-3348,1548,8073,1539,-3960,-2082,360],[-891,3897,324,-6741,909,1434],[0,1161,-3024,198,2529,-816,-72],[0,0,-432,810,-216,-216,72]],[[540,1746,1800,807,123],[270,-1044,-3771,-2631,-615],[-1890,-4446,-3483,21,48],[-1350,6264,10782,8601,3003,612],[810,8226,-4986,-11616,-8295,-1674,-36],[-270,-1710,-12933,3147,8115,3186,108],[-270,2862,6795,11487,-3975,-3150,-216],[1350,5868,-1656,-8535,-3540,2214,252],[810,-180,-7344,3531,3531,-378,-216],[0,-1170,810,3288,-2319,-198,108],[0,0,450,-360,-396,324,-36]],[[405,837,594,120],[-405,-2448,-2295,-600],[-675,-738,1431,438],[2025,4482,5292,3009,927],[1350,-5139,-9819,-9462,-2790,-126],[-405,-4851,5373,11460,5589,378],[1215,2916,6642,-7437,-6030,-756],[945,-2772,-7056,-1518,4599,882],[-135,-3060,4266,3408,-1296,-756],[0,405,1620,-2712,-72,378],[0,0,-180,-270,504,-126]],[[135,207,54],[-540,-873,-270],[81,1179,432],[432,1089,1269,594],[-1404,-3042,-4914,-2052,-162],[-405,3033,7236,4374,486],[216,1179,-5805,-5184,-972],[-783,-2007,972,4266,1134],[-324,1935,1134,-1620,-972],[0,216,-1350,216,486],[0,0,-54,324,-162]],[[27,9],[-108,-45],[270,126],[-27,171,135],[-162,-1035,-630,-90],[513,1845,1485,270],[-54,-1845,-1998,-540],[-54,792,1791,630],[243,-63,-864,-540],[0,-225,216,270],[0,0,72,-90]],[[],[],[],[],[-54,-54,-18],[108,162,54],[-162,-270,-108],[108,270,126],[-54,-162,-108],[0,54,54],[0,0,-18]]]
    let mid (y b t : ℝ) := horner (fun r => val2 r b t) y middleRows
    ∀ y b t : ℝ, t*mid y b t = n2 (y+t) b t*(sqrD y b)^2 - n2 y b t*sqrD (y+t) b*sqrD (y+2*t) b := by
  classical
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
  let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
  let sqrD (y b : ℝ) := shape (y-1) b
  let middleRows : List Inner := [[[0,162,414,498,354,132,24],[-81,711,1395,1092,516,132,24],[-567,1080,1107,-336,-588,-276,-24],[-1701,720,-738,-1635,-375,132,96],[-2835,1044,-810,447,1131,318,48],[-2835,2862,243,1434,-69,-498,-48],[-1701,3816,-1125,-228,-948,-78,120],[-567,2520,-2808,129,309,240,24],[-81,810,-1998,1365,195,-222,-24],[0,99,-540,852,-381,-78,48],[0,0,-36,126,-144,54]],[[162,918,1674,1617,783,186,12],[729,2799,2619,978,-234,-210,-60],[1404,1791,-3564,-4317,-2286,-402,-48],[2187,-1377,-6588,447,2592,1518,156],[4050,-585,792,7194,1134,-672,-372],[5967,153,1269,-1290,-4977,-480,120],[5184,-4131,-3618,-3039,918,2046,60],[2349,-6219,558,3489,1458,-498,-348],[432,-3177,4590,597,-2367,-78,168],[0,-540,2214,-2112,-243,714,-84],[0,0,198,-540,414,-36,-36]],[[432,1710,2592,1737,549,60],[1107,1629,-270,-2241,-1341,-300],[162,-5553,-7830,-4716,-873,-132],[-1566,-6732,4752,9072,5814,1248,144],[-1755,585,12933,-459,-5409,-3138,-360],[-2673,-1494,-2727,-12996,-126,2274,648],[-4428,-4527,-783,4941,7956,-600,-576],[-3348,1548,8073,1539,-3960,-2082,360],[-891,3897,324,-6741,909,1434],[0,1161,-3024,198,2529,-816,-72],[0,0,-432,810,-216,-216,72]],[[540,1746,1800,807,123],[270,-1044,-3771,-2631,-615],[-1890,-4446,-3483,21,48],[-1350,6264,10782,8601,3003,612],[810,8226,-4986,-11616,-8295,-1674,-36],[-270,-1710,-12933,3147,8115,3186,108],[-270,2862,6795,11487,-3975,-3150,-216],[1350,5868,-1656,-8535,-3540,2214,252],[810,-180,-7344,3531,3531,-378,-216],[0,-1170,810,3288,-2319,-198,108],[0,0,450,-360,-396,324,-36]],[[405,837,594,120],[-405,-2448,-2295,-600],[-675,-738,1431,438],[2025,4482,5292,3009,927],[1350,-5139,-9819,-9462,-2790,-126],[-405,-4851,5373,11460,5589,378],[1215,2916,6642,-7437,-6030,-756],[945,-2772,-7056,-1518,4599,882],[-135,-3060,4266,3408,-1296,-756],[0,405,1620,-2712,-72,378],[0,0,-180,-270,504,-126]],[[135,207,54],[-540,-873,-270],[81,1179,432],[432,1089,1269,594],[-1404,-3042,-4914,-2052,-162],[-405,3033,7236,4374,486],[216,1179,-5805,-5184,-972],[-783,-2007,972,4266,1134],[-324,1935,1134,-1620,-972],[0,216,-1350,216,486],[0,0,-54,324,-162]],[[27,9],[-108,-45],[270,126],[-27,171,135],[-162,-1035,-630,-90],[513,1845,1485,270],[-54,-1845,-1998,-540],[-54,792,1791,630],[243,-63,-864,-540],[0,-225,216,270],[0,0,72,-90]],[[],[],[],[],[-54,-54,-18],[108,162,54],[-162,-270,-108],[108,270,126],[-54,-162,-108],[0,54,54],[0,0,-18]]]
  let mid (y b t : ℝ) := horner (fun r => val2 r b t) y middleRows
  change ∀ y b t : ℝ, t*mid y b t = n2 (y+t) b t*(sqrD y b)^2 - n2 y b t*sqrD (y+t) b*sqrD (y+2*t) b
  intro y b t
  simp only [n2,n2Rows,sqrD,shape,mid,middleRows,val2,horner,List.foldr_cons,List.foldr_nil]
  push_cast
  ring
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denTailOuter :
    let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
    let Inner := List (List ℤ)
    let val2 (p : Inner) (b t : ℝ) : ℝ :=
      horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
    let rows : List (ℕ × Inner) := [
      (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
      (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
      (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
      (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
      (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
      (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
      (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
      (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
      (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
      (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
      (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
    ]
    let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
    let kick (y b : ℝ) := (1-b*(y-1))^3
    let middleRows : List Inner := [[[0,162,414,498,354,132,24],[-81,711,1395,1092,516,132,24],[-567,1080,1107,-336,-588,-276,-24],[-1701,720,-738,-1635,-375,132,96],[-2835,1044,-810,447,1131,318,48],[-2835,2862,243,1434,-69,-498,-48],[-1701,3816,-1125,-228,-948,-78,120],[-567,2520,-2808,129,309,240,24],[-81,810,-1998,1365,195,-222,-24],[0,99,-540,852,-381,-78,48],[0,0,-36,126,-144,54]],[[162,918,1674,1617,783,186,12],[729,2799,2619,978,-234,-210,-60],[1404,1791,-3564,-4317,-2286,-402,-48],[2187,-1377,-6588,447,2592,1518,156],[4050,-585,792,7194,1134,-672,-372],[5967,153,1269,-1290,-4977,-480,120],[5184,-4131,-3618,-3039,918,2046,60],[2349,-6219,558,3489,1458,-498,-348],[432,-3177,4590,597,-2367,-78,168],[0,-540,2214,-2112,-243,714,-84],[0,0,198,-540,414,-36,-36]],[[432,1710,2592,1737,549,60],[1107,1629,-270,-2241,-1341,-300],[162,-5553,-7830,-4716,-873,-132],[-1566,-6732,4752,9072,5814,1248,144],[-1755,585,12933,-459,-5409,-3138,-360],[-2673,-1494,-2727,-12996,-126,2274,648],[-4428,-4527,-783,4941,7956,-600,-576],[-3348,1548,8073,1539,-3960,-2082,360],[-891,3897,324,-6741,909,1434],[0,1161,-3024,198,2529,-816,-72],[0,0,-432,810,-216,-216,72]],[[540,1746,1800,807,123],[270,-1044,-3771,-2631,-615],[-1890,-4446,-3483,21,48],[-1350,6264,10782,8601,3003,612],[810,8226,-4986,-11616,-8295,-1674,-36],[-270,-1710,-12933,3147,8115,3186,108],[-270,2862,6795,11487,-3975,-3150,-216],[1350,5868,-1656,-8535,-3540,2214,252],[810,-180,-7344,3531,3531,-378,-216],[0,-1170,810,3288,-2319,-198,108],[0,0,450,-360,-396,324,-36]],[[405,837,594,120],[-405,-2448,-2295,-600],[-675,-738,1431,438],[2025,4482,5292,3009,927],[1350,-5139,-9819,-9462,-2790,-126],[-405,-4851,5373,11460,5589,378],[1215,2916,6642,-7437,-6030,-756],[945,-2772,-7056,-1518,4599,882],[-135,-3060,4266,3408,-1296,-756],[0,405,1620,-2712,-72,378],[0,0,-180,-270,504,-126]],[[135,207,54],[-540,-873,-270],[81,1179,432],[432,1089,1269,594],[-1404,-3042,-4914,-2052,-162],[-405,3033,7236,4374,486],[216,1179,-5805,-5184,-972],[-783,-2007,972,4266,1134],[-324,1935,1134,-1620,-972],[0,216,-1350,216,486],[0,0,-54,324,-162]],[[27,9],[-108,-45],[270,126],[-27,171,135],[-162,-1035,-630,-90],[513,1845,1485,270],[-54,-1845,-1998,-540],[-54,792,1791,630],[243,-63,-864,-540],[0,-225,216,270],[0,0,72,-90]],[[],[],[],[],[-54,-54,-18],[108,162,54],[-162,-270,-108],[108,270,126],[-54,-162,-108],[0,54,54],[0,0,-18]]]
    let mid (y b t : ℝ) := horner (fun r => val2 r b t) y middleRows
    ∀ y b t : ℝ, raw y b t = kick y b*mid y b t := by
  classical
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let rows : List (ℕ × Inner) := [
    (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
    (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
    (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
    (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
    (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
    (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
    (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
    (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
    (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
    (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
    (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
  ]
  let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
  let kick (y b : ℝ) := (1-b*(y-1))^3
  let middleRows : List Inner := [[[0,162,414,498,354,132,24],[-81,711,1395,1092,516,132,24],[-567,1080,1107,-336,-588,-276,-24],[-1701,720,-738,-1635,-375,132,96],[-2835,1044,-810,447,1131,318,48],[-2835,2862,243,1434,-69,-498,-48],[-1701,3816,-1125,-228,-948,-78,120],[-567,2520,-2808,129,309,240,24],[-81,810,-1998,1365,195,-222,-24],[0,99,-540,852,-381,-78,48],[0,0,-36,126,-144,54]],[[162,918,1674,1617,783,186,12],[729,2799,2619,978,-234,-210,-60],[1404,1791,-3564,-4317,-2286,-402,-48],[2187,-1377,-6588,447,2592,1518,156],[4050,-585,792,7194,1134,-672,-372],[5967,153,1269,-1290,-4977,-480,120],[5184,-4131,-3618,-3039,918,2046,60],[2349,-6219,558,3489,1458,-498,-348],[432,-3177,4590,597,-2367,-78,168],[0,-540,2214,-2112,-243,714,-84],[0,0,198,-540,414,-36,-36]],[[432,1710,2592,1737,549,60],[1107,1629,-270,-2241,-1341,-300],[162,-5553,-7830,-4716,-873,-132],[-1566,-6732,4752,9072,5814,1248,144],[-1755,585,12933,-459,-5409,-3138,-360],[-2673,-1494,-2727,-12996,-126,2274,648],[-4428,-4527,-783,4941,7956,-600,-576],[-3348,1548,8073,1539,-3960,-2082,360],[-891,3897,324,-6741,909,1434],[0,1161,-3024,198,2529,-816,-72],[0,0,-432,810,-216,-216,72]],[[540,1746,1800,807,123],[270,-1044,-3771,-2631,-615],[-1890,-4446,-3483,21,48],[-1350,6264,10782,8601,3003,612],[810,8226,-4986,-11616,-8295,-1674,-36],[-270,-1710,-12933,3147,8115,3186,108],[-270,2862,6795,11487,-3975,-3150,-216],[1350,5868,-1656,-8535,-3540,2214,252],[810,-180,-7344,3531,3531,-378,-216],[0,-1170,810,3288,-2319,-198,108],[0,0,450,-360,-396,324,-36]],[[405,837,594,120],[-405,-2448,-2295,-600],[-675,-738,1431,438],[2025,4482,5292,3009,927],[1350,-5139,-9819,-9462,-2790,-126],[-405,-4851,5373,11460,5589,378],[1215,2916,6642,-7437,-6030,-756],[945,-2772,-7056,-1518,4599,882],[-135,-3060,4266,3408,-1296,-756],[0,405,1620,-2712,-72,378],[0,0,-180,-270,504,-126]],[[135,207,54],[-540,-873,-270],[81,1179,432],[432,1089,1269,594],[-1404,-3042,-4914,-2052,-162],[-405,3033,7236,4374,486],[216,1179,-5805,-5184,-972],[-783,-2007,972,4266,1134],[-324,1935,1134,-1620,-972],[0,216,-1350,216,486],[0,0,-54,324,-162]],[[27,9],[-108,-45],[270,126],[-27,171,135],[-162,-1035,-630,-90],[513,1845,1485,270],[-54,-1845,-1998,-540],[-54,792,1791,630],[243,-63,-864,-540],[0,-225,216,270],[0,0,72,-90]],[[],[],[],[],[-54,-54,-18],[108,162,54],[-162,-270,-108],[108,270,126],[-54,-162,-108],[0,54,54],[0,0,-18]]]
  let mid (y b t : ℝ) := horner (fun r => val2 r b t) y middleRows
  change ∀ y b t : ℝ, raw y b t = kick y b*mid y b t
  intro y b t
  simp only [raw,rows,kick,mid,middleRows,val2,horner,List.foldr_cons,List.foldr_nil]
  push_cast
  ring
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart3 :
    let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
    let Inner := List (List ℤ)
    let val2 (p : Inner) (b t : ℝ) : ℝ :=
      horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
    let rows : List (ℕ × Inner) := [
      (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
      (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
      (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
      (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
      (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
      (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
      (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
      (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
      (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
      (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
      (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
    ]
    let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
    let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
    let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
    let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
    let sqrD (y b : ℝ) := shape (y-1) b
    let kick (y b : ℝ) := (1-b*(y-1))^3
    (∀ (y b t : ℝ), t*raw y b t = kick y b*(n2 (y+t) b t*(sqrD y b)^2
          -n2 y b t*sqrD (y+t) b*sqrD (y+2*t) b)) := by
  classical
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let rows : List (ℕ × Inner) := [
    (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
    (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
    (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
    (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
    (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
    (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
    (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
    (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
    (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
    (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
    (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
  ]
  let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
  let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
  let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
  let sqrD (y b : ℝ) := shape (y-1) b
  let kick (y b : ℝ) := (1-b*(y-1))^3
  let middleRows : List Inner := [[[0,162,414,498,354,132,24],[-81,711,1395,1092,516,132,24],[-567,1080,1107,-336,-588,-276,-24],[-1701,720,-738,-1635,-375,132,96],[-2835,1044,-810,447,1131,318,48],[-2835,2862,243,1434,-69,-498,-48],[-1701,3816,-1125,-228,-948,-78,120],[-567,2520,-2808,129,309,240,24],[-81,810,-1998,1365,195,-222,-24],[0,99,-540,852,-381,-78,48],[0,0,-36,126,-144,54]],[[162,918,1674,1617,783,186,12],[729,2799,2619,978,-234,-210,-60],[1404,1791,-3564,-4317,-2286,-402,-48],[2187,-1377,-6588,447,2592,1518,156],[4050,-585,792,7194,1134,-672,-372],[5967,153,1269,-1290,-4977,-480,120],[5184,-4131,-3618,-3039,918,2046,60],[2349,-6219,558,3489,1458,-498,-348],[432,-3177,4590,597,-2367,-78,168],[0,-540,2214,-2112,-243,714,-84],[0,0,198,-540,414,-36,-36]],[[432,1710,2592,1737,549,60],[1107,1629,-270,-2241,-1341,-300],[162,-5553,-7830,-4716,-873,-132],[-1566,-6732,4752,9072,5814,1248,144],[-1755,585,12933,-459,-5409,-3138,-360],[-2673,-1494,-2727,-12996,-126,2274,648],[-4428,-4527,-783,4941,7956,-600,-576],[-3348,1548,8073,1539,-3960,-2082,360],[-891,3897,324,-6741,909,1434],[0,1161,-3024,198,2529,-816,-72],[0,0,-432,810,-216,-216,72]],[[540,1746,1800,807,123],[270,-1044,-3771,-2631,-615],[-1890,-4446,-3483,21,48],[-1350,6264,10782,8601,3003,612],[810,8226,-4986,-11616,-8295,-1674,-36],[-270,-1710,-12933,3147,8115,3186,108],[-270,2862,6795,11487,-3975,-3150,-216],[1350,5868,-1656,-8535,-3540,2214,252],[810,-180,-7344,3531,3531,-378,-216],[0,-1170,810,3288,-2319,-198,108],[0,0,450,-360,-396,324,-36]],[[405,837,594,120],[-405,-2448,-2295,-600],[-675,-738,1431,438],[2025,4482,5292,3009,927],[1350,-5139,-9819,-9462,-2790,-126],[-405,-4851,5373,11460,5589,378],[1215,2916,6642,-7437,-6030,-756],[945,-2772,-7056,-1518,4599,882],[-135,-3060,4266,3408,-1296,-756],[0,405,1620,-2712,-72,378],[0,0,-180,-270,504,-126]],[[135,207,54],[-540,-873,-270],[81,1179,432],[432,1089,1269,594],[-1404,-3042,-4914,-2052,-162],[-405,3033,7236,4374,486],[216,1179,-5805,-5184,-972],[-783,-2007,972,4266,1134],[-324,1935,1134,-1620,-972],[0,216,-1350,216,486],[0,0,-54,324,-162]],[[27,9],[-108,-45],[270,126],[-27,171,135],[-162,-1035,-630,-90],[513,1845,1485,270],[-54,-1845,-1998,-540],[-54,792,1791,630],[243,-63,-864,-540],[0,-225,216,270],[0,0,72,-90]],[[],[],[],[],[-54,-54,-18],[108,162,54],[-162,-270,-108],[108,270,126],[-54,-162,-108],[0,54,54],[0,0,-18]]]
  let mid (y b t : ℝ) := horner (fun r => val2 r b t) y middleRows
  have first : ∀y b t:ℝ, t*mid y b t = n2 (y+t) b t*(sqrD y b)^2 - n2 y b t*sqrD (y+t) b*sqrD (y+2*t) b := @denTailInner
  have second : ∀y b t:ℝ, raw y b t = kick y b*mid y b t := @denTailOuter
  have cert_last (y b t : ℝ) :
      t*raw y b t = kick y b*(n2 (y+t) b t*(sqrD y b)^2
        -n2 y b t*sqrD (y+t) b*sqrD (y+2*t) b) := by
    rw [second y b t,←first y b t]
    ring
  exact @cert_last
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart4 :
    let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
    let Inner := List (List ℤ)
    let val2 (p : Inner) (b t : ℝ) : ℝ :=
      horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
    let rows : List (ℕ × Inner) := [
      (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
      (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
      (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
      (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
      (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
      (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
      (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
      (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
      (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
      (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
      (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
    ]
    let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
    let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
    let massCert (x b t : ℝ) := (shape x b)^2*(shape (x+t) b)^2*shape (x+2*t) b *
      shape 0 b*shape t b*(1+b)
    let n1Rows : List Inner := [[[3,3],[12,9],[18,9],[12,3],[3]],[[6],[9,-12],[-9,-27],[-21,-18],[-9,-3]],[[],[-21],[-36,18],[-9,27],[6,9]],[[],[],[27],[33,-12],[6,-9]],[[],[],[],[-15],[-9,3]],[[],[],[],[],[3]]]
    let n1 (y b t : ℝ) := horner (fun r => val2 r b t) y n1Rows
    let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
    let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
    let sqrD (y b : ℝ) := shape (y-1) b
    let num0 (y b : ℝ) := (y-1)*(3+(1-b)*(y-1))
    let vG (b x : ℝ) := num0 (x+1) b/sqrD (x+1) b
    let vF (b t x : ℝ) := n1 (x+1) b t/(sqrD (x+1) b*sqrD (x+1+t) b)
    let vH (b t x : ℝ) := n2 (x+1) b t/
      ((sqrD (x+1) b)^2*sqrD (x+1+t) b*sqrD 1 b*sqrD (1+t) b*(1+b))
    let vJ (b t x : ℝ) := raw (x+1) b t / massCert x b t
    (∀ (b t x : ℝ) (hX : -1 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1/7)
        (ht : 0 ≤ t) (ht' : t ≤ 1/1000), |vJ b t x| ≤ 13) ∧
    (∀ (b t x : ℝ) (hX : -1 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1/7) (ht : 0 ≤ t), x*(1+b)*shape x b*vG b x=(1+b)*x^2*(3+(1-b)*x) ∧
        (1-b*x)^3*(vG b (x+t)-vG b x)=t*vF b t x ∧
        vF b t x-vF b t 0=x*(1+b)*shape x b*vH b t x ∧
        (1-b*x)^3*(vH b t (x+t)-vH b t x)=t*vJ b t x) ∧
    (∀ (b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/7) (ht : 0 < t) (ht' : t ≤ 1/1000), |vF b t 0-1| ≤ t) := by
  classical
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let rows : List (ℕ × Inner) := [
    (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
    (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
    (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
    (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
    (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
    (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
    (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
    (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
    (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
    (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
    (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
  ]
  let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
  let low (y : ℝ) := 1 + (40/49)*y+(43/49)*y^2
  let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  let massCert (x b t : ℝ) := (shape x b)^2*(shape (x+t) b)^2*shape (x+2*t) b *
    shape 0 b*shape t b*(1+b)
  let n1Rows : List Inner := [[[3,3],[12,9],[18,9],[12,3],[3]],[[6],[9,-12],[-9,-27],[-21,-18],[-9,-3]],[[],[-21],[-36,18],[-9,27],[6,9]],[[],[],[27],[33,-12],[6,-9]],[[],[],[],[-15],[-9,3]],[[],[],[],[],[3]]]
  let n1 (y b t : ℝ) := horner (fun r => val2 r b t) y n1Rows
  let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
  let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
  let sqrD (y b : ℝ) := shape (y-1) b
  let num0 (y b : ℝ) := (y-1)*(3+(1-b)*(y-1))
  let kick (y b : ℝ) := (1-b*(y-1))^3
  let upper (y : ℝ) : ℝ := horner (fun r : ℕ × Inner => (r.1 : ℝ)) y rows
  obtain ⟨raw_bound,upper_bound,shape_lower,mass_lower⟩ := @denPart1
  obtain ⟨cert_first,cert_divided⟩ := @denPart2
  have cert_last := @denPart3
  change (∀ (y b t : ℝ) (hy : 0 ≤ y) (hb : |b| ≤ 1/7) (ht : |t| ≤ 1/1000), |raw y b t| ≤ upper y) at raw_bound
  change (∀ (y : ℝ) (hy : 0 ≤ y), upper y ≤ 13*9*(low y)^5) at upper_bound
  change (∀ (y b : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7), low y ≤ shape (y-1) b) at shape_lower
  change (∀ (y b t : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1/7) (ht : 0 ≤ t), 9 * (low y)^5 ≤ massCert (y-1) b t) at mass_lower
  change (∀ (y b t : ℝ), t*n1 y b t = kick y b*(num0 (y+t) b*sqrD y b-num0 y b*sqrD (y+t) b)) at cert_first
  change (∀ (y b t : ℝ), (y-1)*n2 y b t = n1 y b t*sqrD 1 b*sqrD (1+t) b
        - n1 1 b t*sqrD y b*sqrD (y+t) b) at cert_divided
  change (∀ (y b t : ℝ), t*raw y b t = kick y b*(n2 (y+t) b t*(sqrD y b)^2
        -n2 y b t*sqrD (y+t) b*sqrD (y+2*t) b)) at cert_last
  let vG (b x : ℝ) := num0 (x+1) b/sqrD (x+1) b
  let vF (b t x : ℝ) := n1 (x+1) b t/(sqrD (x+1) b*sqrD (x+1+t) b)
  let vH (b t x : ℝ) := n2 (x+1) b t/
    ((sqrD (x+1) b)^2*sqrD (x+1+t) b*sqrD 1 b*sqrD (1+t) b*(1+b))
  let vJ (b t x : ℝ) := raw (x+1) b t / massCert x b t
  have sqrPos (y b : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) (hu : b ≤ 1/7) : 0 < sqrD y b := by
    have H := shape_lower y b hy hb hu
    have L : 0 < low y := by unfold low;positivity
    exact lt_of_lt_of_le L H
  have sharedShape (y b t : ℝ) :
      massCert (y-1) b t =
      (sqrD y b)^2*(sqrD (y+t) b)^2*sqrD (y+2*t) b*sqrD 1 b*sqrD (1+t) b*(1+b) := by
    dsimp only [massCert,sqrD]
    rw [show y+t-1=y-1+t by ring,show y+2*t-1=y-1+2*t by ring,show (1:ℝ)-1=0 by ring,show 1+t-1=t by ring]
  have absJ (b t x : ℝ) (hX : -1 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1/7)
      (ht : 0 ≤ t) (ht' : t ≤ 1/1000) : |vJ b t x| ≤ 13 := by
    have hy : 0 ≤ x+1 := by linarith
    have L : 9*(low (x+1))^5 ≤ massCert x b t := by
      calc _ ≤ massCert ((x+1)-1) b t := mass_lower (x+1) b t hy hb hu ht
           _ = _ := congrArg (fun z:ℝ=>massCert z b t) (by ring)
    change |raw (x+1) b t/massCert x b t|≤13
    refine denAbsTransfer (raw (x+1) b t) (low (x+1)) (massCert x b t) (upper (x+1)) ?_ L ?_ ?_
    · dsimp only [low];positivity
    · exact raw_bound (x+1) b t hy (by simpa only [abs_of_nonneg hb] using hu) (by simpa only [abs_of_nonneg ht] using ht')
    · exact upper_bound (x+1) hy
  have analyticIds (b t x : ℝ) (hX : -1 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1/7) (ht : 0 ≤ t) :
      x*(1+b)*shape x b*vG b x=(1+b)*x^2*(3+(1-b)*x) ∧
      (1-b*x)^3*(vG b (x+t)-vG b x)=t*vF b t x ∧
      vF b t x-vF b t 0=x*(1+b)*shape x b*vH b t x ∧
      (1-b*x)^3*(vH b t (x+t)-vH b t x)=t*vJ b t x := by
    let y := x+1
    have hy : 0 ≤ y := by dsimp [y];linarith
    have hpos : 0 < 1+b := by linarith
    have p := sqrPos y b hy hb hu
    have q := sqrPos (y+t) b (by positivity) hb hu
    have z := sqrPos (y+2*t) b (by positivity) hb hu
    have v := sqrPos 1 b (by norm_num) hb hu
    have w := sqrPos (1+t) b (by positivity) hb hu
    have xy : x=y-1 := by dsimp [y];ring
    have sh : shape x b = sqrD y b := by rw [xy]
    have mg := sharedShape y b t
    rw [← xy] at mg
    have f1 := cert_first y b t
    have f2 := cert_divided y b t
    have f3 := cert_last y b t
    have tick : (x+t)+1=y+t := by dsimp [y];ring
    have tick2 : (y+t)+t=y+2*t := by ring
    have kx : (1-b*x)^3=kick y b := by rw [xy]
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [vG];rw [sh];change (x*(1+b)*sqrD y b)*(num0 y b/sqrD y b)=_
      field_simp [p.ne'];rw [xy];unfold num0;ring
    · rw [kx];simp only [vG,vF,tick];change _*(num0 (y+t) b/sqrD (y+t) b-num0 y b/sqrD y b)=_
      change _ = t*(n1 y b t/(sqrD y b*sqrD (y+t) b))
      field_simp [p.ne',q.ne'];linear_combination -f1
    · rw [sh];simp only [vF,vH,zero_add];change n1 y b t/(sqrD y b*sqrD (y+t) b)-n1 1 b t/(sqrD 1 b*sqrD (1+t) b)=_
      change _ = x*(1+b)*sqrD y b*(n2 y b t/((sqrD y b)^2*sqrD (y+t) b*sqrD 1 b*sqrD (1+t) b*(1+b)))
      rw [xy];field_simp [p.ne',q.ne',v.ne',w.ne',hpos.ne'];linear_combination -f2
    · rw [kx];simp only [vJ,vH,tick,tick2,mg]
      change kick y b* (n2 (y+t) b t/((sqrD (y+t) b)^2*sqrD (y+2*t) b*sqrD 1 b*sqrD (1+t) b*(1+b))-
             n2 y b t/((sqrD y b)^2*sqrD (y+t) b*sqrD 1 b*sqrD (1+t) b*(1+b)))=
             t*(raw y b t/((sqrD y b)^2*(sqrD (y+t) b)^2*sqrD (y+2*t) b*sqrD 1 b*sqrD (1+t) b*(1+b)))
      generalize e0 : sqrD y b = d0 at p f3 ⊢
      generalize e1 : sqrD (y+t) b = d1 at q f3 ⊢
      generalize e2 : sqrD (y+2*t) b = d2 at z f3 ⊢
      generalize e3 : sqrD 1 b = d3 at v ⊢
      generalize e4 : sqrD (1+t) b = d4 at w ⊢
      field_simp [p.ne',q.ne',z.ne',v.ne',w.ne',hpos.ne']
      linear_combination -f3
  have center_error (b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/7) (ht : 0 < t) (ht' : t ≤ 1/1000) :
      |vF b t 0-1| ≤ t := by
    have E := (analyticIds b t 0 (by norm_num) hb hu ht.le).2.1
    have pos := sqrPos (t+1) b (by positivity) hb hu
    have pos' : 0 < shape t b := by
      change 0<shape (t+1-1) b at pos
      rwa [show t+1-1=t by ring] at pos
    have at0 : vG b 0 = 0 := by simp [vG,num0]
    have atT : vG b t = t*(3+(1-b)*t)/shape t b := by dsimp only [vG,num0,sqrD];rw [show t+1-1=t by ring]
    rw [at0] at E
    simp only [mul_zero,sub_zero,one_pow,one_mul,zero_add] at E
    rw [atT] at E
    have eq : vF b t 0=(3+(1-b)*t)/shape t b := by
      apply mul_left_cancel₀ ht.ne'
      rw [← E];ring
    have cpos : 0 ≤ 1-b+b^2 := by nlinarith [sq_nonneg b]
    have cmax : 1-b+b^2 ≤ 1 := by nlinarith [mul_nonneg hb (show 0≤1-b by linarith)]
    have ds : 3 ≤ shape t b := by
      unfold shape;nlinarith [mul_nonneg (show 0≤1-b by linarith) ht.le,mul_nonneg cpos (sq_nonneg t)]
    have lo : 0 ≤ shape t b-(3+(1-b)*t) := by
      unfold shape;nlinarith [mul_nonneg (show 0≤1-b by linarith) ht.le,mul_nonneg cpos (sq_nonneg t)]
    have hi : shape t b-(3+(1-b)*t) ≤ t*shape t b := by
      have H := mul_le_mul_of_nonneg_right cmax (sq_nonneg t)
      have H2 := mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) ht.le
      have H3 := mul_le_mul_of_nonneg_left ds ht.le
      unfold shape at H3 ⊢
      nlinarith only [H,H2,H3,mul_nonneg hb ht.le]
    rw [eq,abs_le]
    constructor
    · have H := (le_div_iff₀ pos').mpr (by nlinarith only [hi] : (1-t)*shape t b ≤ 3+(1-b)*t)
      linarith
    · have H := (div_le_one pos').mpr (by linarith only [lo] : 3+(1-b)*t ≤ shape t b)
      linarith
  exact ⟨@absJ,@analyticIds,@center_error⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart5 :
    let W (n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^3
    let M (n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W n a k : ℕ) : ℝ)
    let ex (n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W n a k : ℝ)*f k)/M n a
    (∀ (n a:ℕ)(g:ℕ→ℝ), (∑k∈range (n+1),((a^3*k^3*W n a k:ℕ):ℝ)*g k)=
      ∑k∈range (n+1),(((n-k)^3*W n a k:ℕ):ℝ)*g (k+1)) ∧
    (∀ (n a : ℕ) (f g : ℕ → ℝ) (E : ∀ k ≤ n, f k=g k), ex n a f=ex n a g) ∧
    (∀ (n a : ℕ) (ha : 0 < a) (c : ℝ), ex n a (fun _ => c)=c) ∧
    (∀ (n a : ℕ) (f g : ℕ → ℝ), ex n a (fun k => f k+g k)=ex n a f+ex n a g) ∧
    (∀ (n a : ℕ) (f g : ℕ → ℝ), ex n a (fun k => f k-g k)=ex n a f-ex n a g) ∧
    (∀ (n a : ℕ) (c : ℝ) (f : ℕ → ℝ), ex n a (fun k => c*f k)=c*ex n a f) ∧
    (∀ (n a : ℕ) (ha : 0 < a) (c : ℝ) (f : ℕ → ℝ)
        (H : ∀ k ≤ n, |f k| ≤ c), |ex n a f| ≤ c) := by
  classical
  let W (n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^3
  have weightStep (n a k:ℕ)(K:k<n):
    a^3*(k+1)^3*W n a (k+1)=(n-k)^3*W n a k:=by
    have E:n-(k+1)+1=n-k:=by omega
    have J:(a*(k+1))*(n.choose (k+1)*a^(n-(k+1)))=(n-k)*(n.choose k*a^(n-k)):=by
      calc (a*(k+1))*(n.choose (k+1)*a^(n-(k+1)))=(n.choose (k+1)*(k+1))*(a^(n-(k+1))*a):=by ring
           _=(n-k)*(n.choose k*a^(n-k)):=by rw [Nat.choose_succ_right_eq,←pow_succ,E];ring
    calc a^3*(k+1)^3*W n a (k+1)=((a*(k+1))*(n.choose (k+1)*a^(n-(k+1))))^3:=by simp only [W,mul_pow]
         _=((n-k)*(n.choose k*a^(n-k)))^3:=by rw [J]
         _=(n-k)^3*W n a k:=by simp only [W,mul_pow]
  have weightBalance (n a:ℕ)(g:ℕ→ℝ):
    (∑k∈range (n+1),((a^3*k^3*W n a k:ℕ):ℝ)*g k)=
    ∑k∈range (n+1),(((n-k)^3*W n a k:ℕ):ℝ)*g (k+1):=by
    calc (∑k∈range (n+1),((a^3*k^3*W n a k:ℕ):ℝ)*g k)=
          ∑k∈range n,((a^3*(k+1)^3*W n a (k+1):ℕ):ℝ)*g (k+1):=by rw [sum_range_succ'];simp
         _=∑k∈range n,(((n-k)^3*W n a k:ℕ):ℝ)*g (k+1):=by
           apply sum_congr rfl;intro k hk;rw [weightStep n a k (mem_range.mp hk)]
         _=∑k∈range (n+1),(((n-k)^3*W n a k:ℕ):ℝ)*g (k+1):=by rw [sum_range_succ];simp
  have massPos (n a:ℕ)(A:0<a):0<(∑k∈range (n+1),W n a k):=by
    have B:W n a 0≤∑k∈range (n+1),W n a k:=single_le_sum (f:=W n a) (fun i _=>Nat.zero_le _) (by simp)
    have V:0<W n a 0:=by simp [W];positivity
    omega
  let M (n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W n a k : ℕ) : ℝ)
  let ex (n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W n a k : ℝ)*f k)/M n a
  let center (h : ℝ) (k : ℕ) : ℝ := k/h-1
  have M_pos (n a : ℕ) (ha : 0 < a) : 0 < M n a := by
    unfold M
    exact_mod_cast massPos n a ha
  have ex_congr (n a : ℕ) (f g : ℕ → ℝ) (E : ∀ k ≤ n, f k=g k) : ex n a f=ex n a g := by
    unfold ex
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [E k (by have := mem_range.mp hk;omega)]
  have ex_const (n a : ℕ) (ha : 0 < a) (c : ℝ) : ex n a (fun _ => c)=c := by
    have H := M_pos n a ha
    unfold ex
    rw [← sum_mul]
    have E : (∑ k ∈ range (n+1), (W n a k : ℝ))=M n a := by simp [M]
    rw [E]; field_simp
  have ex_add (n a : ℕ) (f g : ℕ → ℝ) :
      ex n a (fun k => f k+g k)=ex n a f+ex n a g := by simp [ex,mul_add,sum_add_distrib,add_div]
  have ex_sub (n a : ℕ) (f g : ℕ → ℝ) :
      ex n a (fun k => f k-g k)=ex n a f-ex n a g := by simp [ex,mul_sub,sum_sub_distrib,sub_div]
  have ex_scale (n a : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      ex n a (fun k => c*f k)=c*ex n a f := by
    unfold ex
    rw [← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk;ring
  have ex_bound (n a : ℕ) (ha : 0 < a) (c : ℝ) (f : ℕ → ℝ)
      (H : ∀ k ≤ n, |f k| ≤ c) : |ex n a f| ≤ c := by
    dsimp only [ex]
    rw [abs_div,abs_of_pos (M_pos n a ha)]
    apply (div_le_iff₀ (M_pos n a ha)).mpr
    calc
      _ ≤ ∑ k ∈ range (n+1), |(W n a k : ℝ)*f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range (n+1), (W n a k : ℝ)*c := by
        apply sum_le_sum;intro k hk
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (W n a k : ℝ))]
        exact mul_le_mul_of_nonneg_left (H k (by have := mem_range.mp hk;omega)) (by positivity)
      _ = _ := by rw [← sum_mul];simp [M,mul_comm]
  exact ⟨@weightBalance,@ex_congr,@ex_const,@ex_add,@ex_sub,@ex_scale,@ex_bound⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart6 :
    let W (n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^3
    let M (n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W n a k : ℕ) : ℝ)
    let ex (n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W n a k : ℝ)*f k)/M n a
    let center (h : ℝ) (k : ℕ) : ℝ := k/h-1
    let shape0 (b x : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
    (∀ (n a : ℕ) (ha : 0 < a) (h T : ℝ) (hh : 0 < h)
        (N : (n:ℝ)=((a:ℝ)+1)*h) (G F H J : ℝ → ℝ)
        (mom : ex n a (fun k => (1+center h k)^3)=T)
        (grel : ∀ x ≥ -1, x*(1+1/(a:ℝ))*shape0 (1/(a:ℝ)) x*G x =
           (1+1/(a:ℝ))*x^2*(3+(1-1/(a:ℝ))*x))
        (frel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^3*(G (x+1/h)-G x) = (1/h)*F x)
        (hrel : ∀ x ≥ -1, F x-F 0=x*(1+1/(a:ℝ))*shape0 (1/(a:ℝ)) x*H x)
        (jrel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^3*(H (x+1/h)-H x)=(1/h)*J x), (n:ℝ)*(T-1)=F 0+(1/h)*ex n a (fun k => J (center h k))) := by
  classical
  let W (n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^3
  let M (n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W n a k : ℕ) : ℝ)
  let ex (n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W n a k : ℝ)*f k)/M n a
  let center (h : ℝ) (k : ℕ) : ℝ := k/h-1
  obtain ⟨weightBalance,ex_congr,ex_const,ex_add,ex_sub,ex_scale,ex_bound⟩ := @denPart5
  change (∀ (n a:ℕ)(g:ℕ→ℝ), (∑k∈range (n+1),((a^3*k^3*W n a k:ℕ):ℝ)*g k)=
    ∑k∈range (n+1),(((n-k)^3*W n a k:ℕ):ℝ)*g (k+1)) at weightBalance
  change (∀ (n a : ℕ) (f g : ℕ → ℝ) (E : ∀ k ≤ n, f k=g k), ex n a f=ex n a g) at ex_congr
  change (∀ (n a : ℕ) (ha : 0 < a) (c : ℝ), ex n a (fun _ => c)=c) at ex_const
  change (∀ (n a : ℕ) (f g : ℕ → ℝ), ex n a (fun k => f k+g k)=ex n a f+ex n a g) at ex_add
  change (∀ (n a : ℕ) (f g : ℕ → ℝ), ex n a (fun k => f k-g k)=ex n a f-ex n a g) at ex_sub
  change (∀ (n a : ℕ) (c : ℝ) (f : ℕ → ℝ), ex n a (fun k => c*f k)=c*ex n a f) at ex_scale
  have exBalance (n a : ℕ) (g : ℕ → ℝ) :
      ex n a (fun k => (a:ℝ)^3*(k:ℝ)^3*g k) =
      ex n a (fun k => ((n-k:ℕ):ℝ)^3*g (k+1)) := by
    have H := weightBalance n a g
    push_cast at H
    unfold ex
    congr 1
    calc
      _ = ∑ k ∈ range (n+1), (a:ℝ)^3*(k:ℝ)^3*(W n a k:ℝ)*g k := by
        apply sum_congr rfl;intro k hk;ring
      _ = _ := H
      _ = _ := by apply sum_congr rfl;intro k hk;ring
  have center_succ (h : ℝ) (k : ℕ) : center h (k+1)=center h k+1/h := by
    simp only [center,Nat.cast_add,Nat.cast_one,add_div];ring
  have shiftBalance (n a : ℕ) (ha : 0 < a) (h : ℝ) (hh : 0 < h)
      (N : (n:ℝ)=((a:ℝ)+1)*h) (g : ℝ → ℝ) :
      ex n a (fun k => (1+center h k)^3*g (center h k)) =
      ex n a (fun k => (1-(1/(a:ℝ))*center h k)^3*g (center h k+1/h)) := by
    have A : 0 < (a:ℝ) := by exact_mod_cast ha
    have Z : ((a:ℝ)*h)^3 ≠ 0 := by positivity
    apply mul_left_cancel₀ Z
    rw [← ex_scale, ← ex_scale]
    let F : ℕ → ℝ := fun k => g (center h k)
    calc
      _ = ex n a (fun k => (a:ℝ)^3*(k:ℝ)^3*F k) := by
        apply ex_congr
        intro k hk
        have E : (a:ℝ)*h*(1+center h k)=(a:ℝ)*k := by unfold center;field_simp;ring
        calc _ = ((a:ℝ)*h*(1+center h k))^3*F k := by dsimp [F];ring
             _ = _ := by rw [E];ring
      _ = _ := exBalance n a F
      _ = _ := by
        apply ex_congr
        intro k hk
        have E : (a:ℝ)*h*(1-(1/(a:ℝ))*center h k)=((n-k:ℕ):ℝ) := by
          rw [Nat.cast_sub hk,N]
          unfold center;field_simp;ring
        dsimp [F];rw [center_succ,← E];ring
  let shape0 (b x : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  have stein (n a : ℕ) (ha : 0 < a) (h : ℝ) (hh : 0 < h)
      (N : (n:ℝ)=((a:ℝ)+1)*h) (g : ℝ → ℝ) :
      ex n a (fun k => (center h k)*(1+1/(a:ℝ))*shape0 (1/(a:ℝ)) (center h k)*g (center h k)) =
      ex n a (fun k => (1-(1/(a:ℝ))*center h k)^3*(g (center h k+1/h)-g (center h k))) := by
    let b := 1/(a:ℝ)
    let x := center h
    calc
      _ = ex n a (fun k => (1+x k)^3*g (x k)-(1-b*x k)^3*g (x k)) := by
        apply ex_congr;intro k hk;dsimp [x,b,shape0];ring
      _ = _ := ex_sub n a _ _
      _ = ex n a (fun k => (1-b*x k)^3*g (x k+1/h))-ex n a (fun k => (1-b*x k)^3*g (x k)) := by
        rw [shiftBalance n a ha h hh N g]
      _ = _ := by
        rw [← ex_sub]
        apply ex_congr;intro k hk;dsimp [x,b];ring
  have twoSteinSteps (n a : ℕ) (ha : 0 < a) (h T : ℝ) (hh : 0 < h)
      (N : (n:ℝ)=((a:ℝ)+1)*h) (G F H J : ℝ → ℝ)
      (mom : ex n a (fun k => (1+center h k)^3)=T)
      (grel : ∀ x ≥ -1, x*(1+1/(a:ℝ))*shape0 (1/(a:ℝ)) x*G x =
         (1+1/(a:ℝ))*x^2*(3+(1-1/(a:ℝ))*x))
      (frel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^3*(G (x+1/h)-G x) = (1/h)*F x)
      (hrel : ∀ x ≥ -1, F x-F 0=x*(1+1/(a:ℝ))*shape0 (1/(a:ℝ)) x*H x)
      (jrel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^3*(H (x+1/h)-H x)=(1/h)*J x) :
      (n:ℝ)*(T-1)=F 0+(1/h)*ex n a (fun k => J (center h k)) := by
    let x := center h;let b := 1/(a:ℝ)
    let B := fun z : ℝ => (1-b*z)^3
    let C := fun z : ℝ => (1+b)*shape0 b z
    have P : 0 < (a:ℝ) := by exact_mod_cast ha
    have X (k : ℕ) : -1 ≤ x k := by dsimp [x,center];linarith [div_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hh.le]
    have posmom : ex n a (fun k => B (x k))=T := by
      have H' := shiftBalance n a ha h hh N (fun _ => 1)
      simpa only [mul_one] using H'.symm.trans (by simpa only [mul_one] using mom)
    have f1 : ex n a (fun k => x k*C (x k)*G (x k))=(1+(a:ℝ))*(T-1) := by
      calc
        _ = ex n a (fun k => ((1+x k)^3+(a:ℝ)*B (x k))-(1+(a:ℝ))) := by
          apply ex_congr;intro k hk
          have G' := grel (x k) (X k)
          change x k*((1+b)*shape0 b (x k))*G (x k) = _
          rw [← mul_assoc, G']
          dsimp [B,b];field_simp;ring
        _ = _ := by
          rw [ex_sub,ex_add,ex_scale,ex_const _ _ ha,mom,posmom]
          ring
    have ste (g : ℝ→ℝ) : ex n a (fun k => x k*C (x k)*g (x k))=
        ex n a (fun k => B (x k)*(g (x k+1/h)-g (x k))) := by
      simpa only [C,B,b,x,mul_assoc] using stein n a ha h hh N g
    have B1 : (1+(a:ℝ))*(T-1)=(1/h)*ex n a (fun k => F (x k)) := by
      calc
        _ = _ := f1.symm
        _ = _ := ste G
        _ = ex n a (fun k => (1/h)*F (x k)) := by apply ex_congr;intro k hk;exact frel _ (X k)
        _ = _ := ex_scale _ _ _ _
    have B2 : ex n a (fun k => F (x k))-F 0=(1/h)*ex n a (fun k => J (x k)) := by
      calc
        _ = ex n a (fun k => F (x k)-F 0) := by rw [ex_sub,ex_const _ _ ha]
        _ = ex n a (fun k => x k*C (x k)*H (x k)) := by
          apply ex_congr;intro k hk;simpa only [C,b,mul_assoc] using hrel _ (X k)
        _ = _ := ste H
        _ = ex n a (fun k => (1/h)*J (x k)) := by apply ex_congr;intro k hk;exact jrel _ (X k)
        _ = _ := ex_scale _ _ _ _
    change (n:ℝ)*(T-1)=F 0+(1/h)*ex n a (fun k => J (x k))
    rw [N]
    have B1' : ((a:ℝ)+1)*h*(T-1)=ex n a (fun k => F (x k)) := by
      calc _ = h*((1+(a:ℝ))*(T-1)) := by ring
           _ = h*((1/h)*ex n a (fun k => F (x k))) := by rw [B1]
           _ = _ := by field_simp
    rw [B1']
    linarith only [B2]
  exact @twoSteinSteps
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart7 :
    let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
    let W (n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^3
    let M (n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W n a k : ℕ) : ℝ)
    let ex (n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W n a k : ℝ)*f k)/M n a
    let center (h : ℝ) (k : ℕ) : ℝ := k/h-1
    (∀ (r a : ℕ) (ha : 0 < a) (h : ℝ) (hh : 0 < h)
        (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h), ex (r+1) a (fun k => (1+center h k)^3) =
           ((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ)) := by
  classical
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let W (n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^3
  let M (n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W n a k : ℕ) : ℝ)
  let ex (n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W n a k : ℝ)*f k)/M n a
  let center (h : ℝ) (k : ℕ) : ℝ := k/h-1
  let mass (n a : ℕ) := ∑ k ∈ range (n+1), W n a k
  have massDenom (n a : ℕ) : mass n a = denom n a 3 := by
    let f := fun j => (n.choose j * a^j)^3
    calc
      mass n a = ∑ k ∈ range (n+1), f (n+1-1-k) := by
        unfold mass
        apply sum_congr rfl
        intro k hk
        have h : k ≤ n := by have := mem_range.mp hk; omega
        simp only [f,Nat.add_sub_cancel]
        rw [Nat.choose_symm h]
      _ = _ := sum_range_reflect f (n+1)
  have momentStep (n a k : ℕ) : (k+1)^3*W (n+1) a (k+1) = (n+1)^3*W n a k := by
    have E : (n+1)-(k+1) = n-k := by omega
    have V : (k+1)*((n+1).choose (k+1)*a^((n+1)-(k+1))) =
        (n+1)*(n.choose k*a^(n-k)) := by
      rw [E]
      calc
        _ = ((n+1).choose (k+1)*(k+1))*a^(n-k) := by ring
        _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring
    calc
      (k+1)^3*W (n+1) a (k+1) = ((k+1)*((n+1).choose (k+1)*a^((n+1)-(k+1))))^3 := by simp only [W,mul_pow]
      _ = _ := by rw [V]; simp only [W,mul_pow]
  have cubicMoment (n a : ℕ) :
      (∑ k ∈ range (n+2), k^3*W (n+1) a k) = (n+1)^3 * denom n a 3 := by
    rw [← massDenom]
    unfold mass
    calc
      _ = ∑ k ∈ range (n+1), (k+1)^3*W (n+1) a (k+1) := by
        have T := Finset.sum_range_succ' (fun k => k^3*W (n+1) a k) (n+1)
        change (∑ k ∈ range (n+1+1), k^3*W (n+1) a k) =
          (∑ k ∈ range (n+1), (k+1)^3*W (n+1) a (k+1)) + (0:ℕ)^3*W (n+1) a 0 at T
        rw [show (0:ℕ)^3=0 by decide, Nat.zero_mul, Nat.add_zero] at T
        exact T
      _ = ∑ k ∈ range (n+1), (n+1)^3*W n a k := by
        apply sum_congr rfl
        intro k hk
        exact momentStep n a k
      _ = _ := by rw [mul_sum]
  have M_denom (n a : ℕ) : M n a = (denom n a 3 : ℝ) := by
    unfold M
    exact_mod_cast massDenom n a
  have trueT (r a : ℕ) (ha : 0 < a) (h : ℝ) (hh : 0 < h)
      (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h) :
      ex (r+1) a (fun k => (1+center h k)^3) =
         ((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ) := by
    have E := cubicMoment r a
    have M0 : (∑ k ∈ range (r+2), (k:ℝ)^3*(W (r+1) a k:ℝ)) =
        ((r+1:ℕ):ℝ)^3*(denom r a 3:ℝ) := by exact_mod_cast E
    have Q : ∑ k ∈ range (r+2), (W (r+1) a k:ℝ)*(1+center h k)^3 =
        (1/h^3)*(∑ k ∈ range (r+2), (k:ℝ)^3*(W (r+1) a k:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      unfold center
      field_simp;ring
    unfold ex
    rw [M_denom,Q,M0,N]
    field_simp <;> ring
  exact @trueT
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem denPart8 :
    let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
    (∀ (r a : ℕ) (ha : 7 ≤ a) (h : ℝ) (hh : 3750 ≤ h)
        (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h), let T := ((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ)
        |((r+1:ℕ):ℝ)*(T-1)-1| ≤ 14/h) := by
  classical
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let horner {α R : Type} [Semiring R] (f : α → R) (x : R) (l : List α) : R := l.foldr (fun a z => f a + x*z) 0
  let Inner := List (List ℤ)
  let val2 (p : Inner) (b t : ℝ) : ℝ :=
    horner (fun q => horner (fun a : ℤ => (a : ℝ)) t q) b p
  let rows : List (ℕ × Inner) := [
    (45, [[0,162,414,498,354,132,24],[-81,1197,2637,2586,1578,528,96],[-810,3699,6534,4434,2022,516,120],[-3645,6255,7182,1131,-237,-168,120],[-9720,7155,1692,-4374,-1242,18,288],[-17010,9234,-3294,-2466,1611,576,360],[-20412,16254,-3564,3780,1863,-486,216],[-17010,23598,-6264,4194,-1611,-1170,288],[-9720,22680,-13554,2502,-1791,-234,360],[-3645,13905,-16083,5106,183,-102,168],[-810,5247,-10458,6906,-393,-606,96],[-81,1107,-3726,4299,-1380,-294,120],[0,99,-648,1230,-813,84,48],[0,0,-36,126,-144,54]]),
    (472, [[162,918,1674,1617,783,186,12],[1215,5067,6399,4335,1053,-48,-96],[4320,9837,2646,-2796,-4311,-1662,-408],[10935,5319,-20682,-14991,-6579,-492,-300],[24300,-7317,-35658,207,4923,3330,-324],[46494,-14634,-16146,26793,4536,738,-1224],[68040,-23814,2322,13041,-13473,-702,-972],[70470,-50490,-1350,-11565,-9720,5796,-396],[49410,-73116,11124,-2664,4752,5328,-1224],[22275,-61857,40257,2922,-1647,492,-996],[5832,-30087,43200,-12729,-6912,2220,-204],[675,-7821,21168,-16944,279,2928,-408],[0,-837,4644,-7044,3006,516,-336],[0,0,306,-918,846,-198,-36]]),
    (775, [[432,1710,2592,1737,549,60],[1917,4005,2484,-1881,-2043,-678,-36],[1620,-8955,-17523,-17370,-6183,-942,180],[-6642,-39096,-21573,-3060,8244,2712,756],[-23976,-44280,44226,34263,14499,-2034,72],[-48762,-15444,91449,-9099,-14769,-9846,540],[-81648,-1512,41148,-70551,-216,324,2268],[-106920,9018,9639,-22167,41013,-1980,432],[-96552,56484,33048,14958,14769,-15408,540],[-54891,91215,3321,-24372,-4986,-5790,2268],[-17604,66051,-50733,-20511,18207,-570,504],[-2430,22878,-45306,15435,14607,-6504,180],[0,3078,-13878,15138,-1449,-3462,756],[0,0,-1134,2808,-1890,54,180]]),
    (763, [[540,1746,1800,807,123],[594,-936,-6147,-5421,-1893,-180],[-4887,-14733,-19116,-4299,1650,1098,36],[-11421,4284,20619,31248,11736,2424,-168],[-1755,74322,42444,8313,-16014,-3858,-816],[21735,92772,-74412,-56058,-22245,5946,564],[43659,43236,-136503,33765,25431,12666,-960],[68013,36000,-38151,105546,-18960,-5556,-1992],[84699,36504,-23490,5838,-58485,8220,1020],[66555,-23508,-74511,-2493,-1080,16872,-1416],[28080,-60399,-19647,58926,-4497,-1068,-1536],[4860,-34308,37314,23010,-29892,3372,492],[0,-6372,21600,-12054,-8904,6630,-624],[0,0,2376,-4536,1638,810,-360]]),
    (621, [[405,837,594,120],[-810,-5175,-5913,-2661,-369],[-3429,-7785,4617,7260,2754,180],[6075,19224,36261,12816,945,-906,-12],[22653,90,-18999,-39606,-13869,-3048,60],[14769,-95130,-51732,-6897,23832,5100,588],[-6075,-102654,94608,61410,18333,-8538,-912],[-12609,-38862,121167,-64965,-29133,-6942,1344],[-22950,-55341,-405,-87630,38592,8202,312],[-34587,-62235,36963,24156,37449,-12792,-924],[-23436,-1197,81657,-24240,-13221,-5604,1644],[-5670,24066,11718,-55005,17190,3282,-276],[0,7938,-16632,-6090,17955,-5160,-24],[0,0,-3024,3780,630,-1710,360]]),
    (362, [[135,207,54],[-1350,-2763,-1890,-360],[-729,6741,8505,3501,369],[4428,17001,999,-4689,-2025,-60],[-7182,-16884,-39150,-15714,-3303,300],[-27297,99,19872,39600,12834,2346],[-17793,84384,41985,-2376,-24498,-4812,-252],[-4644,62325,-89046,-43227,-2691,8052,576],[-10287,12807,-56619,71694,18162,-1410,-972],[-4347,48960,24975,28080,-36117,-2964,684],[6048,45423,-44091,-23931,-2358,8346,-252],[3402,1386,-44982,34056,5535,-2784,-324],[0,-5670,1512,19530,-13482,816,288],[0,0,2268,-756,-2646,1566,-180]]),
    (141, [[27,9],[-432,-639,-162],[2052,3906,2268,360],[2538,-5076,-6606,-2247,-123],[-3213,-16425,-4635,273,615],[7533,14112,29484,12912,3219],[20790,-1593,-19692,-30552,-9078,-990],[9180,-51048,-19989,12804,17178,2430,36],[5400,-15624,59184,14106,-8466,-4320,-108],[12285,387,1143,-43536,-1290,3528,216],[6048,-29673,-12465,10209,14421,-1836,-252],[0,-15624,29862,1149,-7149,-756,216],[0,1512,8316,-14826,3129,954,-108],[0,0,-756,-1512,2394,-702,36]]),
    (30, [[],[-81,-27],[567,702,162],[-1863,-2970,-1242,-120],[-2241,2178,2358,600],[1998,9243,4752,1614],[-5427,-10125,-17307,-7653,-1413],[-9315,2574,15705,16698,3762,126],[-1323,20646,1080,-13350,-7047,-378],[-3159,-4320,-23301,4143,6516,756],[-5616,1179,12483,9996,-4113,-882],[-1620,11052,-3834,-7350,-162,756],[0,972,-6912,4062,1044,-378],[0,0,-216,1512,-990,126]]),
    (4, [[],[],[81,27],[-378,-315,-54],[1026,1116,270],[810,-126,27],[-999,-3843,-2808,-864],[2457,5472,7533,2592,162],[2106,-2709,-8667,-5184,-486],[-540,-4662,5076,5454,972],[1350,4194,1917,-3996,-1134],[1215,-2637,-3024,810,972],[0,-1053,2160,324,-486],[0,0,324,-594,162]]),
    (1, [[],[],[],[-27,-9],[108,45],[-270,-126],[-135,-333,-189],[324,1359,738,90],[-675,-2169,-1647,-270],[-108,1845,2052,540],[216,-468,-1737,-630],[-405,-261,702,540],[0,387,-108,-270],[0,0,-126,90]]),
    (1, [[],[],[],[],[],[],[],[54,54,18],[-108,-162,-54],[162,270,108],[-108,-270,-126],[54,162,108],[0,-54,-54],[0,0,18]])
  ]
  let raw (y b t : ℝ) : ℝ := horner (fun r : ℕ × Inner => val2 r.2 b t) y rows
  let shape (x b : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  let massCert (x b t : ℝ) := (shape x b)^2*(shape (x+t) b)^2*shape (x+2*t) b *
    shape 0 b*shape t b*(1+b)
  let n1Rows : List Inner := [[[3,3],[12,9],[18,9],[12,3],[3]],[[6],[9,-12],[-9,-27],[-21,-18],[-9,-3]],[[],[-21],[-36,18],[-9,27],[6,9]],[[],[],[27],[33,-12],[6,-9]],[[],[],[],[-15],[-9,3]],[[],[],[],[],[3]]]
  let n1 (y b t : ℝ) := horner (fun r => val2 r b t) y n1Rows
  let n2Rows : List Inner := [[[-18,-42,-24,-6],[-72,-144,-72,-18],[-108,-156,-39,-12],[-72,-24,39,-6],[-18,54,18,-18],[0,24,-21,-12],[0,0,-9]],[[-54,-63,-24,-3],[-135,-63,0,9],[-81,198,123,39],[27,288,3,6],[27,45,-144,9],[0,-45,-30,39],[0,0,18,9]],[[-27,-27,-6],[54,63,18],[216,162,51],[162,-144,-105,-36],[27,-225,63,18],[0,-9,114,-18],[0,0,0,-18]],[[-9,-3],[18,9],[-27,-15],[-117,-120,-45],[-63,99,54,9],[0,57,-54,-9],[0,0,-18,9]],[[],[],[],[],[27,27,9],[0,-27,-9],[0,0,9]]]
  let n2 (y b t : ℝ) := horner (fun r => val2 r b t) y n2Rows
  let sqrD (y b : ℝ) := shape (y-1) b
  let num0 (y b : ℝ) := (y-1)*(3+(1-b)*(y-1))
  let vG (b x : ℝ) := num0 (x+1) b/sqrD (x+1) b
  let vF (b t x : ℝ) := n1 (x+1) b t/(sqrD (x+1) b*sqrD (x+1+t) b)
  let vH (b t x : ℝ) := n2 (x+1) b t/
    ((sqrD (x+1) b)^2*sqrD (x+1+t) b*sqrD 1 b*sqrD (1+t) b*(1+b))
  let vJ (b t x : ℝ) := raw (x+1) b t / massCert x b t
  let W (n a k:ℕ):ℕ:=(n.choose k*a^(n-k))^3
  let M (n a : ℕ) : ℝ := ((∑ k ∈ range (n+1), W n a k : ℕ) : ℝ)
  let ex (n a : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (n+1), (W n a k : ℝ)*f k)/M n a
  let center (h : ℝ) (k : ℕ) : ℝ := k/h-1
  let shape0 (b x : ℝ) := 3+3*(1-b)*x+(1-b+b^2)*x^2
  obtain ⟨absJ,analyticIds,center_error⟩ := @denPart4
  obtain ⟨weightBalance,ex_congr,ex_const,ex_add,ex_sub,ex_scale,ex_bound⟩ := @denPart5
  have twoSteinSteps := @denPart6
  have trueT := @denPart7
  change (∀ (b t x : ℝ) (hX : -1 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1/7)
      (ht : 0 ≤ t) (ht' : t ≤ 1/1000), |vJ b t x| ≤ 13) at absJ
  change (∀ (b t x : ℝ) (hX : -1 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1/7) (ht : 0 ≤ t), x*(1+b)*shape x b*vG b x=(1+b)*x^2*(3+(1-b)*x) ∧
      (1-b*x)^3*(vG b (x+t)-vG b x)=t*vF b t x ∧
      vF b t x-vF b t 0=x*(1+b)*shape x b*vH b t x ∧
      (1-b*x)^3*(vH b t (x+t)-vH b t x)=t*vJ b t x) at analyticIds
  change (∀ (b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/7) (ht : 0 < t) (ht' : t ≤ 1/1000), |vF b t 0-1| ≤ t) at center_error
  change (∀ (n a : ℕ) (ha : 0 < a) (c : ℝ) (f : ℕ → ℝ)
      (H : ∀ k ≤ n, |f k| ≤ c), |ex n a f| ≤ c) at ex_bound
  change (∀ (n a : ℕ) (ha : 0 < a) (h T : ℝ) (hh : 0 < h)
      (N : (n:ℝ)=((a:ℝ)+1)*h) (G F H J : ℝ → ℝ)
      (mom : ex n a (fun k => (1+center h k)^3)=T)
      (grel : ∀ x ≥ -1, x*(1+1/(a:ℝ))*shape0 (1/(a:ℝ)) x*G x =
         (1+1/(a:ℝ))*x^2*(3+(1-1/(a:ℝ))*x))
      (frel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^3*(G (x+1/h)-G x) = (1/h)*F x)
      (hrel : ∀ x ≥ -1, F x-F 0=x*(1+1/(a:ℝ))*shape0 (1/(a:ℝ)) x*H x)
      (jrel : ∀ x ≥ -1, (1-(1/(a:ℝ))*x)^3*(H (x+1/h)-H x)=(1/h)*J x), (n:ℝ)*(T-1)=F 0+(1/h)*ex n a (fun k => J (center h k))) at twoSteinSteps
  change (∀ (r a : ℕ) (ha : 0 < a) (h : ℝ) (hh : 0 < h)
      (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h), ex (r+1) a (fun k => (1+center h k)^3) =
         ((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ)) at trueT
  have trueDenError (r a : ℕ) (ha : 7 ≤ a) (h : ℝ) (hh : 3750 ≤ h)
      (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h) :
      let T := ((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ)
      |((r+1:ℕ):ℝ)*(T-1)-1| ≤ 14/h := by
    let T:=((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ)
    let b:=1/(a:ℝ)
    let t:=1/h
    let G:=vG b
    let F:=vF b t
    let H:=vH b t
    let J:=vJ b t
    let n:=r+1
    have a0 : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
    have h0 : 0<h := by linarith
    have b0 : 0≤b := by dsimp [b];positivity
    have bu : b≤1/7 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast ha)
    have t0 : 0<t := by dsimp [t];positivity
    have tu : t≤1/1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have A (x:ℝ) (hx:-1≤x) := analyticIds b t x hx b0 bu t0.le
    have Q : (n:ℝ)*(T-1)=F 0+t*ex n a (fun k => J (center h k)) := by
      apply twoSteinSteps n a (by omega) h T h0 N G F H J
      · exact trueT r a (by omega) h h0 N
      · intro x hx;exact (A x hx).1
      · intro x hx;exact (A x hx).2.1
      · intro x hx;exact (A x hx).2.2.1
      · intro x hx;exact (A x hx).2.2.2
    have f0 : |F 0-1| ≤ t := center_error b t b0 bu t0 tu
    have jb : |ex n a (fun k=>J (center h k))| ≤ 13 := by
      apply ex_bound n a (by omega)
      intro k hk
      have Hk : -1 ≤ center h k := by unfold center;linarith [div_nonneg (Nat.cast_nonneg k (α:=ℝ)) h0.le]
      exact absJ b t (center h k) Hk b0 bu t0.le tu
    have rhs : 14/h = 14*t := by dsimp [t];ring
    rw [rhs]
    change |(n:ℝ)*(T-1)-1| ≤ 14*t
    rw [Q]
    calc
      _ = |(F 0-1)+t*ex n a (fun k=>J (center h k))| := by congr 1;ring
      _ ≤ |F 0-1|+|t*ex n a (fun k=>J (center h k))| := abs_add_le _ _
      _ ≤ t+t*13 := by
        rw [abs_mul,abs_of_pos t0]
        exact add_le_add f0 (mul_le_mul_of_nonneg_left jb t0.le)
      _ = _ := by ring
  exact @trueDenError
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart0 :
    let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
    (∀ (r s a p:ℕ)(R:1≤r)(T:r ≤ s)(A:0<a)
        (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]), a^p∣s^p-r^p) ∧
    (∀ (r s a p:ℕ)(R:2≤r)(T:r ≤ s)(A:0<a)
        (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]), r^p+(a^p)*(r.choose 2)^p≡s^p+(a^p)*(s.choose 2)^p [MOD (a^p)^2]) ∧
    (∀ (p:ℕ)(P:9≤p), 4*p^2≤2^p) ∧
    (∀ (r s p:ℕ)(R:0<r)(S:s=r+2)(O:r%2=1)(P:0<p)(B:s≤2*p)(Z:2^p∣s^p-r^p), p≤8) ∧
    (∀ (w p:ℕ)(P:0<p)(Z:2^p∣1+w^p), 2^p∣1+w) ∧
    (∀ (m l a r:ℕ)(hl:0<l)(ha:0<a)(hx:OMA.S_arxiv_2604_14639.x m l a r=OMA.S_arxiv_2604_14639.x m l a (r+1)), denom r a l ≡ denom (r+1) a l [MOD a^(l*(r+1))]) ∧
    (∀ (r a : ℕ) (ha : 0 < a) (hr : 2 ≤ r)
        (H : denom r a 3 ≡ denom (r+1) a 3 [MOD a^(3*(r+1))]), ∃ j : ℕ, 3*r^2+3*r+1=a^3*j ∧ a^3 ∣ 4*j+r^3*(3*r^2+1)) ∧
    (∀ (a r : ℕ) (ha : a ∣ 3*r^2+3*r+1), a%6=1) := by
  classical
  let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
  let cut (n A p k:ℕ):ℕ:=∑ j ∈ range k,(n.choose j)^p*A^j
  have trunc (n a p k:ℕ)(K:k≤n+1):denom n a p ≡ cut n (a^p) p k [MOD (a^p)^k]:=by
    let A:=a^p
    have E:denom n a p=cut n A p (n+1):=by
      unfold denom cut;apply sum_congr rfl;intro i hi
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm i p]
    rw [E]
    have F:n+1=k+(n+1-k):=by omega
    unfold cut
    nth_rw 1 [F]
    rw [sum_range_add]
    have Z:A^k∣∑ j ∈ range (n+1-k),n.choose (k+j)^p*A^(k+j):=by
      apply Finset.dvd_sum
      intro j hj
      exact dvd_mul_of_dvd_right (pow_dvd_pow A (by omega)) _
    have M:(∑j ∈range (n+1-k),n.choose (k+j)^p*A^(k+j))≡0 [MOD A^k]:=Nat.modEq_zero_iff_dvd.mpr Z
    simpa only [add_zero] using M.add_left (∑j ∈range k,n.choose j^p*A^j)
  have firstDigit (r s a p:ℕ)(R:1≤r)(T:r ≤ s)(A:0<a)
      (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]):a^p∣s^p-r^p:=by
    let B:=a^p
    have M:denom r a p≡denom s a p [MOD B^2]:=by
      apply H.of_dvd
      dsimp [B];rw [pow_mul];exact pow_dvd_pow _ (by omega)
    have V:cut r B p 2≡cut s B p 2 [MOD B^2]:=(trunc r a p 2 (by omega)).symm.trans (M.trans (trunc s a p 2 (by omega)))
    have expand(n:ℕ):cut n B p 2=1+n^p*B:=by simp [cut,sum_range_succ]
    rw [expand,expand] at V
    have I:=Nat.ModEq.add_left_cancel' 1 V
    rw [pow_two] at I
    exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left T _)).mp (Nat.ModEq.mul_right_cancel' (pow_pos A p).ne' I)
  have secondDigit (r s a p:ℕ)(R:2≤r)(T:r ≤ s)(A:0<a)
      (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]):
      r^p+(a^p)*(r.choose 2)^p≡s^p+(a^p)*(s.choose 2)^p [MOD (a^p)^2]:=by
    let B:=a^p
    have M:denom r a p≡denom s a p [MOD B^3]:=by
      apply H.of_dvd;dsimp [B];rw [pow_mul];exact pow_dvd_pow _ (by omega)
    have V:cut r B p 3≡cut s B p 3 [MOD B^3]:=(trunc r a p 3 (by omega)).symm.trans (M.trans (trunc s a p 3 (by omega)))
    have expand(n:ℕ):cut n B p 3=1+B*(n^p+B*(n.choose 2)^p):=by simp [cut,sum_range_succ];ring
    rw [expand,expand] at V
    have I:=Nat.ModEq.add_left_cancel' 1 V
    rw [show B^3=B*B^2 by ring] at I
    exact Nat.ModEq.mul_left_cancel' (pow_pos A p).ne' I
  have expDominates (p:ℕ)(P:9≤p):4*p^2≤2^p:=by
    induction p,P using Nat.le_induction with
    | base=>decide
    | succ p h ih=>rw [pow_succ 2 p];nlinarith only [ih,h,Nat.mul_le_mul_right p h]
  have twoOddBound (r s p:ℕ)(R:0<r)(S:s=r+2)(O:r%2=1)(P:0<p)(B:s≤2*p)(Z:2^p∣s^p-r^p):p≤8:=by
    have T:r<s:=by omega
    have SO:s%2=1:=by omega
    have S2:¬2∣s:=by omega
    have evenSum:2∣s^p+r^p:=by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,Nat.pow_mod s,Nat.pow_mod r,SO,O]
      simp
    have key:2^(p+1)∣s^(2*p)-r^(2*p):=by
      rw [Nat.mul_comm 2 p,pow_mul,pow_mul,Nat.pow_two_sub_pow_two,pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_dvd_mul evenSum Z
    have pp:2*p≠0:=by omega
    have NZ:s^(2*p)-r^(2*p)≠0:=Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left T pp)
    have vs:padicValNat 2 (s-r)=1:=by rw [show s-r=2 by omega];exact padicValNat.self (by decide)
    have pv:padicValNat 2 (2*p)=1+padicValNat 2 p:=by rw [padicValNat.mul (by decide) P.ne',padicValNat.self (by decide)]
    have H:=padicValNat.pow_two_sub_pow T (by omega : 2∣s-r) S2 pp (show Even (2*p) from ⟨p,by omega⟩)
    rw [vs,pv] at H
    have L: p+1≤padicValNat 2 (s^(2*p)-r^(2*p)):=(padicValNat_dvd_iff_le NZ).mp key
    have u:p≤padicValNat 2 (s+r)+padicValNat 2 p:=by omega
    have V:=Nat.pow_le_pow_right (by decide : 0<2) u
    rw [pow_add] at V
    have F:2^(padicValNat 2 (s+r)) ≤ s+r:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have G:2^(padicValNat 2 p)≤p:=Nat.le_of_dvd P pow_padicValNat_dvd
    have bound:=V.trans (Nat.mul_le_mul F G)
    by_contra! D
    have J:=expDominates p D
    nlinarith only [bound,J,Nat.mul_le_mul_right p B,S,P]
  have stripOddPow (w p:ℕ)(P:0<p)(Z:2^p∣1+w^p):2^p∣1+w:=by
    by_cases W:2∣w
    · have V:2∣w^p:=dvd_pow W P.ne'
      have U:2∣1+w^p:=(dvd_pow_self 2 P.ne').trans Z
      omega
    · rcases Nat.even_or_odd p with ev|op
      · obtain ⟨i,I⟩:=ev
        have Q:2≤p:=by omega
        have U:4∣1+w^p:=(pow_dvd_pow (2:ℕ) Q).trans Z
        have J:1+(w^i)^2 ≡0 [MOD 4]:=Nat.modEq_zero_iff_dvd.mpr (by simpa only [I,pow_add,pow_two] using U)
        have V:=Nat.mod_lt (w^i) (by decide : 0<4)
        change (1+(w^i)^2)%4=0 at J
        rw [Nat.add_mod,Nat.pow_mod] at J
        interval_cases h:w^i%4 <;> norm_num [h] at J
      · have hp:Prime (2:ℤ):=by decide
        have a:(2:ℤ)∣(w:ℤ)-(-1):=by
          have E:2∣w+1:=by omega
          simp only [sub_neg_eq_add];exact_mod_cast E
        have b:¬(2:ℤ)∣(w:ℤ):=by exact_mod_cast W
        have c:¬(2:ℤ)∣(p:ℤ):=by have O:=Nat.odd_iff.mp op;exact_mod_cast (show ¬2∣p by omega)
        have E:=emultiplicity_pow_sub_pow_of_prime (x:=(w:ℤ)) (y:=(-1:ℤ)) hp a b (n:=p) c
        have Zi:(2:ℤ)^p∣(w:ℤ)^p-(-1)^p:=by
          rw [op.neg_one_pow,sub_neg_eq_add];exact_mod_cast (by simpa [add_comm] using Z : (2:ℕ)^p∣w^p+1)
        have U:=pow_dvd_iff_le_emultiplicity.mp Zi
        rw [E] at U
        have V:(2:ℤ)^p∣(w:ℤ)-(-1):=pow_dvd_iff_le_emultiplicity.mpr U
        simp only [sub_neg_eq_add] at V
        exact_mod_cast (by simpa [add_comm] using V : (2:ℤ)^p∣1+(w:ℤ))
  have gpDigits (m l a r:ℕ)(hl:0<l)(ha:0<a)(hx:OMA.S_arxiv_2604_14639.x m l a r=OMA.S_arxiv_2604_14639.x m l a (r+1)):
    denom r a l ≡ denom (r+1) a l [MOD a^(l*(r+1))]:=by
    let s:=r+1
    have hrs:r<s:=by dsimp [s];omega
    set N : ℕ → ℕ := fun t => ∑ i ∈ Finset.range (t + 1), (m.choose i * a ^ i) ^ l with hN
    set D : ℕ → ℕ := fun t => ∑ i ∈ Finset.range (t + 1), (t.choose i * a ^ i) ^ l with hD
    show D r ≡ D s [MOD a ^ (l * (r + 1))]
    have hDpos : ∀ t, 1 ≤ D t := by
      intro t
      simp only [hD]
      rw [Finset.sum_range_succ']
      simp
    have hreal : ∀ t, OMA.S_arxiv_2604_14639.x m l (a : ℝ) t = (N t : ℝ) / (D t : ℝ) := by
      intro t
      unfold OMA.S_arxiv_2604_14639.x
      simp only [hN, hD]
      push_cast
      rfl
    rw [hreal, hreal] at hx
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by have := hDpos r; omega))
      (Nat.cast_ne_zero.mpr (by have := hDpos (r+1); omega))] at hx
    have hnat : N r * D s = N s * D r := by exact_mod_cast hx
    have hNs : ∃ E, N s = N r + a ^ (l * (r + 1)) * E := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun i => (m.choose i * a ^ i) ^ l)
        (show r + 1 ≤ s + 1 by omega)
      have hdv : a ^ (l * (r + 1)) ∣ ∑ i ∈ Finset.Ico (r + 1) (s + 1), (m.choose i * a ^ i) ^ l := by
        apply Finset.dvd_sum
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [mul_pow, ← pow_mul]
        apply Dvd.dvd.mul_left
        apply pow_dvd_pow a
        rw [mul_comm i l]
        exact Nat.mul_le_mul_left l hi.1
      obtain ⟨E, hE⟩ := hdv
      exact ⟨E, by simp only [hN]; rw [← hsplit, hE]⟩
    have hNr : ∃ K, N r = 1 + a * K := by
      have hdv : a ∣ ∑ i ∈ Finset.range r, (m.choose (i + 1) * a ^ (i + 1)) ^ l := by
        apply Finset.dvd_sum
        intro i _
        exact Dvd.dvd.trans (Dvd.dvd.mul_left (dvd_pow_self a (Nat.succ_ne_zero i)) _)
          (dvd_pow_self _ (by omega))
      obtain ⟨K, hK⟩ := hdv
      refine ⟨K, ?_⟩
      simp only [hN]
      rw [Finset.sum_range_succ', hK]
      simp [add_comm]
    obtain ⟨E, hE⟩ := hNs
    obtain ⟨K, hK⟩ := hNr
    rw [Nat.modEq_iff_dvd]
    have hcop : IsCoprime ((N r : ℕ) : ℤ) ((a : ℤ) ^ (l * (r + 1))) := by
      apply IsCoprime.pow_right
      rw [hK]
      push_cast
      exact ⟨1, -(K : ℤ), by ring⟩
    have hmul : ((a : ℤ) ^ (l * (r + 1))) ∣ (N r : ℤ) * ((D s : ℤ) - D r) := by
      refine ⟨E * D r, ?_⟩
      have h1 : ((N r * D s : ℕ) : ℤ) = ((N s * D r : ℕ) : ℤ) := by rw [hnat]
      rw [hE] at h1
      push_cast at h1
      linear_combination h1
    push_cast
    exact hcop.symm.dvd_of_dvd_mul_left hmul
  have chooseDiff (r : ℕ) (hr : 1 ≤ r) :
      4*((((r+1).choose 2:ℕ):ℤ)^3-((r.choose 2:ℕ):ℤ)^3) = (r:ℤ)^3*(3*(r:ℤ)^2+1) := by
    have E := Nat.choose_succ_right_eq r 1
    simp only [Nat.choose_one_right] at E
    have E' : ((r.choose 2:ℕ):ℤ)*2=(r:ℤ)*((r-1:ℕ):ℤ) := by exact_mod_cast E
    rw [Nat.cast_sub hr] at E'
    have B : (r+1).choose 2 = r.choose 2+r := by rw [Nat.choose_succ_succ];simp [Nat.add_comm]
    rw [B]
    push_cast
    calc
      _ = 3*(r:ℤ)*(((r.choose 2:ℕ):ℤ)*2)^2+
           6*(r:ℤ)^2*(((r.choose 2:ℕ):ℤ)*2)+4*(r:ℤ)^3 := by ring
      _ = _ := by rw [E']; norm_num1; ring
  have twoCubicDigits (r a : ℕ) (ha : 0 < a) (hr : 2 ≤ r)
      (H : denom r a 3 ≡ denom (r+1) a 3 [MOD a^(3*(r+1))]) :
      ∃ j : ℕ, 3*r^2+3*r+1=a^3*j ∧ a^3 ∣ 4*j+r^3*(3*r^2+1) := by
    have P := firstDigit r (r+1) a 3 (by omega) (by omega) ha H
    have E : (r+1)^3-r^3=3*r^2+3*r+1 := by
      have V : (r+1)^3 = r^3+(3*r^2+3*r+1) := by ring
      omega
    rw [E] at P
    obtain ⟨j,hj⟩ := P
    refine ⟨j,hj,?_⟩
    have U := secondDigit r (r+1) a 3 hr (by omega) ha H
    obtain ⟨k,hk⟩ := U.dvd
    push_cast at hk
    have hj' : 3*(r:ℤ)^2+3*r+1=(a:ℤ)^3*j := by exact_mod_cast hj
    have ha0 : (a:ℤ)^3 ≠ 0 := by positivity
    have hh : (j:ℤ)+((((r+1).choose 2:ℕ):ℤ)^3-((r.choose 2:ℕ):ℤ)^3)=(a:ℤ)^3*k := by
      apply mul_left_cancel₀ ha0
      linear_combination hk - hj'
    have hh' : (a:ℤ)^3 ∣ 4*(j:ℤ)+(r:ℤ)^3*(3*(r:ℤ)^2+1) := by
      refine ⟨4*k,?_⟩
      rw [← chooseDiff r (by omega)]
      linear_combination 4*hh
    exact_mod_cast hh'
  have primeDigit (p r : ℕ) (hp : p.Prime) (hd : p ∣ 3*r^2+3*r+1) : p%6=1 := by
    letI : Fact p.Prime := ⟨hp⟩
    have hz0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz0
    let x : ZMod p := r
    have hpol : 3*x^2+3*x+1=0 := hz0
    have x0 : x ≠ 0 := by intro hx; simp [hx] at hpol
    let z := (x+1)/x
    have z3 : z^3=1 := by
      dsimp [z]
      field_simp [x0]
      linear_combination hpol
    have z1 : z ≠ 1 := by
      intro hx
      dsimp [z] at hx
      have H := (div_eq_iff x0).mp hx
      simpa using H
    have x3 : p%3 ≠ 0 := by
      intro h
      have h1 := Nat.dvd_of_mod_eq_zero h
      have h2 := dvd_trans h1 hd
      omega
    have h3 : p%3 ≠ 2 := by
      intro h
      have e : p = 3*(p/3)+2 := by omega
      have H : z^2=z := by
        calc z^2 = z^(3*(p/3)+2) := by rw [pow_add,pow_mul,z3,one_pow,one_mul]
             _ = z^p := by rw [← e]
             _ = z := ZMod.pow_card z
      have hc : z*(z-1)=0 := by linear_combination H
      rcases mul_eq_zero.mp hc with hz | hz
      · simp [hz] at z3
      · exact z1 (sub_eq_zero.mp hz)
    rcases hp.eq_two_or_odd with h | h <;> omega
  have allPrimeDigit (a r : ℕ) (ha : a ∣ 3*r^2+3*r+1) : a%6=1 := by
    induction a using Nat.recOnMul with
    | zero => simp at ha
    | one => decide
    | prime p hp => exact primeDigit p r hp ha
    | mul u v iu iv =>
      have h1 : u ∣ 3*r^2+3*r+1 := dvd_trans (dvd_mul_right _ _) ha
      have h2 : v ∣ 3*r^2+3*r+1 := dvd_trans (dvd_mul_left _ _) ha
      rw [Nat.mul_mod,iu h1,iv h2]
  exact ⟨@firstDigit,@secondDigit,@expDominates,@twoOddBound,@stripOddPow,@gpDigits,@twoCubicDigits,@allPrimeDigit⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart1 :
    let above (q x:ℕ):Prop:=4^q*x^(q*(q-1))<q^(x*(q-1))
    letI (q x:ℕ):Decidable (above q x):=by unfold above;infer_instance
    (∀ (q x y p:ℕ)[Fact q.Prime](Q:3≤q)(O:Odd q)(Y:0<y)(X:y<x)(P:0<p)
        (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p), q^(p*(q-1))<2^q*x^(q*((q-1)/2))) ∧
    (∀ (q x:ℕ)(Q:3≤q)(H:q≤x), (x+1)^q<3*x^q) ∧
    (∀ (q a x:ℕ)(Q:3≤q)(A:q≤a)(L:a≤x)(T:above q a), above q x) := by
  classical
  have valTimes (q p:ℕ) [Fact q.Prime](Q:3≤q)(P:0<p):q*padicValNat q p≤p:=by
    let v:=padicValNat q p
    have B:q^v≤p:=Nat.le_of_dvd P pow_padicValNat_dvd
    by_cases Z:v=0
    · change q*v≤p;rw [Z];simp
    · have aux (n:ℕ):q*(n+1)≤q^(n+1):=by
        induction n with
        | zero=>simp
        | succ n ih=>
          have N:1≤q^(n+1):=Nat.one_le_pow _ _ (by omega)
          rw [show n+1+1=(n+1)+1 by omega,pow_succ]
          nlinarith only [ih,N,Nat.mul_le_mul_right q (show 1≤n+1 by omega),Nat.mul_le_mul_left (q^(n+1)) (show 2≤q by omega)]
      have V:v=v-1+1:=by omega
      change q*v≤p
      exact (by simpa only [←V] using aux (v-1) : q*v≤q^v).trans B
  have ferDiff (q x y:ℕ)[Fact q.Prime](Y:y≤x)(X:¬q∣x)(H:¬q∣y):q∣x^(q-1)-y^(q-1):=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.pow_le_pow_left Y _),Nat.cast_pow,Nat.cast_pow,
      ZMod.pow_card_sub_one_eq_one (show (x:ZMod q)≠0 from fun h=>X ((ZMod.natCast_eq_zero_iff x q).mp h)),
      ZMod.pow_card_sub_one_eq_one (show (y:ZMod q)≠0 from fun h=>H ((ZMod.natCast_eq_zero_iff y q).mp h)),sub_self]
  have valLift (q x y p:ℕ)[Fact q.Prime](Q:3≤q)(O:Odd q)(X:y<x)(P:0<p)
      (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p):
      p≤padicValNat q (x^(q-1)-y^(q-1))+padicValNat q p:=by
    have Pr:q.Prime:=Fact.out
    have D:q∣x^p-y^p:=(dvd_pow_self q P.ne').trans Z
    have one:¬q∣q-1:=Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have LP:=padicValNat.pow_sub_pow O (Nat.pow_lt_pow_left X P.ne') D (fun h=>qx (Pr.dvd_of_dvd_pow h)) (show q-1≠0 by omega)
    have LQ:=padicValNat.pow_sub_pow O (Nat.pow_lt_pow_left X (show q-1≠0 by omega)) (ferDiff q x y X.le qx qy)
      (fun h=>qx (Pr.dvd_of_dvd_pow h)) P.ne'
    rw [←pow_mul,←pow_mul,mul_comm p (q-1)] at LP
    rw [←pow_mul,←pow_mul] at LQ
    rw [padicValNat.eq_zero_of_not_dvd one,add_zero] at LP
    rw [←LQ,LP]
    exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left X P.ne'))).mp Z
  have halfFactor (q x y k:ℕ)[Fact q.Prime](Q:3≤q)(K:0<k)(H:q-1=k*2)
     (Y:0<y)(X:y<x)(qy:¬q∣y):q^(padicValNat q (x^(q-1)-y^(q-1)))<2*x^k:=by
    let a:=x^k;let b:=y^k
    have B:0<b:=pow_pos Y _
    have lt:b<a:=Nat.pow_lt_pow_left X K.ne'
    have ea:x^(q-1)-y^(q-1)=(a+b)*(a-b):=by
      rw [H,pow_mul,pow_mul,Nat.pow_two_sub_pow_two]
    have none:¬(q∣a+b ∧ q∣a-b):=by
      rintro ⟨u,v⟩
      have D:q∣(a+b)-(a-b):=Nat.dvd_sub u v
      rw [show (a+b)-(a-b)=2*b by omega] at D
      rcases (show q.Prime from Fact.out).dvd_mul.mp D with T|T
      · exact Nat.not_dvd_of_pos_of_lt (by decide) Q T
      · exact qy ((show q.Prime from Fact.out).dvd_of_dvd_pow T)
    rw [ea,padicValNat.mul (by omega) (by omega)]
    by_cases za:q∣a+b
    · have zb:¬q∣a-b:=fun c=>none ⟨za,c⟩
      rw [padicValNat.eq_zero_of_not_dvd zb,add_zero]
      have V:q^(padicValNat q (a+b))≤a+b:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      change q^(padicValNat q (a+b))<2*a;omega
    · rw [padicValNat.eq_zero_of_not_dvd za,zero_add]
      have V:q^(padicValNat q (a-b))≤a-b:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      change q^(padicValNat q (a-b))<2*a;omega
  have size (q x y p:ℕ)[Fact q.Prime](Q:3≤q)(O:Odd q)(Y:0<y)(X:y<x)(P:0<p)
      (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p):
      q^(p*(q-1))<2^q*x^(q*((q-1)/2)):=by
    have E:q-1=(q-1)/2*2:=by obtain ⟨v,V⟩:=O;omega
    have H:=halfFactor q x y ((q-1)/2) Q (by omega) E Y X qy
    have C:=valLift q x y p Q O X P qx qy Z
    have V:=valTimes q p Q P
    have L:p*(q-1)≤padicValNat q (x^(q-1)-y^(q-1))*q:=by
      have cmp:=Nat.mul_le_mul_right q C
      nlinarith only [cmp,V,Nat.sub_add_cancel (show 1≤q by omega)]
    calc q^(p*(q-1))≤q^(padicValNat q (x^(q-1)-y^(q-1))*q):=Nat.pow_le_pow_right (by omega) L
         _<(2*x^((q-1)/2))^q:=by rw [pow_mul];exact Nat.pow_lt_pow_left H (by omega)
         _=2^q*x^(q*((q-1)/2)):=by rw [mul_pow,←pow_mul,Nat.mul_comm ((q-1)/2) q]
  have growth (q x:ℕ)(Q:3≤q)(H:q≤x):(x+1)^q<3*x^q:=by
    have P:(0:ℝ)<x:=by exact_mod_cast (show 0<x by omega)
    have Z:((1:ℝ)/(x:ℝ)+1)^q ≤ Real.exp (1/(x:ℝ))^q:=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    have B:((q:ℝ)*(1/(x:ℝ)))≤1:=by rw [mul_one_div];exact (div_le_one P).mpr (by exact_mod_cast H)
    rw [←Real.exp_nat_mul] at Z
    have M:=Z.trans_lt ((Real.exp_le_exp.mpr B).trans_lt Real.exp_one_lt_three)
    have T:=mul_lt_mul_of_pos_right M (pow_pos P q)
    rw [←mul_pow,add_mul,one_mul,div_mul_cancel₀ _ P.ne'] at T
    have T':((x:ℝ)+1)^q<3*(x:ℝ)^q:=by simpa only [add_comm (1:ℝ) (x:ℝ)] using T
    exact_mod_cast T'
  let above (q x:ℕ):Prop:=4^q*x^(q*(q-1))<q^(x*(q-1))
  letI (q x:ℕ):Decidable (above q x):=by unfold above;infer_instance
  have step (q x:ℕ)(Q:3≤q)(H:q≤x)(T:above q x):above q (x+1):=by
    have G:=growth q x Q H
    have P:0<q-1:=by omega
    have C:((x+1)^q)^(q-1)<(q*x^q)^(q-1):=by apply Nat.pow_lt_pow_left _ P.ne';nlinarith only [G,Nat.mul_le_mul_right (x^q) Q]
    unfold above at T ⊢
    rw [add_mul,one_mul,pow_add,pow_mul (x+1)]
    calc 4^q * ((x+1)^q)^(q-1) < 4^q*(q*x^q)^(q-1):=Nat.mul_lt_mul_of_pos_left C (by positivity)
         _=q^(q-1)*(4^q*x^(q*(q-1))):=by rw [mul_pow,pow_mul x];ring
         _≤q^(x*(q-1))*q^(q-1):=by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ T.le
  have mono (q a x:ℕ)(Q:3≤q)(A:q≤a)(L:a≤x)(T:above q a):above q x:=by
    induction x,L using Nat.le_induction with
    | base=>exact T
    | succ x h ih=>exact step q x Q (A.trans h) ih
  exact ⟨@size,@growth,@mono⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart2 :
    let above (q x:ℕ):Prop:=4^q*x^(q*(q-1))<q^(x*(q-1))
    letI (q x:ℕ):Decidable (above q x):=by unfold above;infer_instance
    (∀ (q x:ℕ)(Q:q.Prime)(O:3≤q)(X:15≤x)(T:q<x), above q x) ∧
    (∀ (q x y p:ℕ)(Q:q=3∨q=5∨q=7∨q=11∨q=13)(X:x<15)(Y:0<y)(T:y<x)(A:q<x)
        (F:x≤2*p)(PP:p<32)(qx:¬q∣x)(qy:¬q∣y), ¬q^p∣x^p-y^p) ∧
    (∀ (q x y p:ℕ)[Fact q.Prime](Q:3≤q)(Y:0<y)(T:y<x)(P:0<p)
        (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p), 2*p<x) := by
  classical
  let above (q x:ℕ):Prop:=4^q*x^(q*(q-1))<q^(x*(q-1))
  letI (q x:ℕ):Decidable (above q x):=by unfold above;infer_instance
  obtain ⟨size,growth,mono⟩ := @arithPart1
  have fee (n:ℕ)(N:4≤n):4*(12:ℕ)^n < 17^n:=by
    induction n,N using Nat.le_induction with
    | base=>decide
    | succ n h ih=>
      rw [pow_succ,pow_succ]
      nlinarith only [ih,Nat.zero_le (12^n),Nat.zero_le (17^n)]
  have bigSeed (q:ℕ)(Q:17≤q):above q (q+1):=by
    have P:0<q-1:=by omega
    have H:=growth q q (by omega) le_rfl
    have A:4^q*3^(q-1)<q^(q-1):=by
      calc 4^q*3^(q-1) =4*12^(q-1):=by
             nth_rw 1 [show q=q-1+1 by omega];rw [pow_succ,show (12:ℕ)=4*3 by decide,mul_pow];ring
           _<17^(q-1):=fee _ (by omega)
           _≤q^(q-1):=Nat.pow_le_pow_left Q _
    unfold above
    calc 4^q*(q+1)^(q*(q-1)) <4^q*(3*q^q)^(q-1):=by rw [pow_mul];exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left H P.ne') (by positivity)
         _= (4^q*3^(q-1))*(q^q)^(q-1):=by rw [mul_pow];ring
         _< q^(q-1)*(q^q)^(q-1):=Nat.mul_lt_mul_of_pos_right A (by positivity)
         _=q^((q+1)*(q-1)):=by rw [←pow_mul,←pow_add];congr 1;ring
  have smallSeeds :above 3 15 ∧ above 5 15 ∧ above 7 15 ∧ above 11 15 ∧ above 13 15:=by decide
  have large (q x:ℕ)(Q:q.Prime)(O:3≤q)(X:15≤x)(T:q<x):above q x:=by
    by_cases B:17≤q
    · exact mono q (q+1) x O (by omega) (by omega) (bigSeed q B)
    · apply mono q 15 x O (by interval_cases q <;> first | decide | contradiction) X
      obtain ⟨a,b,c,d,e⟩:=smallSeeds
      interval_cases q <;> first | assumption | norm_num at Q
  let finiteOdd (q x y p:ℕ):Bool:=decide (x<15 → 0<y → y<x → q<x → x≤2*p → x%q≠0 → y%q≠0 → ¬q^p∣x^p-y^p)
  let finiteOddQ (q:ℕ):Bool:=(List.range 15).all fun x=>(List.range x).all fun y=>(List.range 32).all fun p=>finiteOdd q x y p
  have finiteOddPrimes :finiteOddQ 3=true ∧ finiteOddQ 5=true ∧ finiteOddQ 7=true ∧ finiteOddQ 11=true ∧ finiteOddQ 13=true:=by decide
  have small (q x y p:ℕ)(Q:q=3∨q=5∨q=7∨q=11∨q=13)(X:x<15)(Y:0<y)(T:y<x)(A:q<x)
      (F:x≤2*p)(PP:p<32)(qx:¬q∣x)(qy:¬q∣y):¬q^p∣x^p-y^p:=by
    obtain ⟨v3,v5,v7,v11,v13⟩:=finiteOddPrimes
    have G:finiteOddQ q=true:=by
      rcases Q with h|h|h|h|h
      · exact h.symm ▸ v3
      · exact h.symm ▸ v5
      · exact h.symm ▸ v7
      · exact h.symm ▸ v11
      · exact h.symm ▸ v13
    have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp G x (List.mem_range.mpr X)) y (List.mem_range.mpr T)) p (List.mem_range.mpr PP)
    exact of_decide_eq_true z X Y T A F (fun h=>qx (Nat.dvd_of_mod_eq_zero h)) (fun h=>qy (Nat.dvd_of_mod_eq_zero h))
  have smallLargeP (q x:ℕ)(D:q=3∨q=5∨q=7∨q=11∨q=13)(X:x≤14):
    2^q*x^(q*((q-1)/2))<q^(32*(q-1)):=by
    calc 2^q*x^(q*((q-1)/2))≤2^q*14^(q*((q-1)/2)):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left X _)
         _<q^(32*(q-1)):=by rcases D with h|h|h|h|h <;> subst q <;> decide
  have oddCutoff (q x y p:ℕ)[Fact q.Prime](Q:3≤q)(Y:0<y)(T:y<x)(P:0<p)
      (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p):2*p<x:=by
    have PR:q.Prime:=Fact.out
    have O:Odd q:=PR.odd_of_ne_two (by omega)
    have E:q-1=2*((q-1)/2):=by obtain ⟨v,V⟩:=O;omega
    have Pow:y^p<x^p:=Nat.pow_lt_pow_left T P.ne'
    have nz:0<y^p:=pow_pos Y _
    have sub:q^p≤x^p-y^p:=Nat.le_of_dvd (by omega) Z
    have A:q<x:=by by_contra! h;have M:=Nat.pow_le_pow_left h p;omega
    have H:=size q x y p Q O Y T P qx qy Z
    by_contra! Bad
    by_cases X:15≤x
    · have V:=large q x PR Q X A
      unfold above at V
      have E2:q*((q-1)/2)*2=q*(q-1):=by
        calc q*((q-1)/2)*2=q*(((q-1)/2)*2):=by ring
             _=q*(q-1):=by congr 1;omega
      have H4:(2:ℕ)^(q*2)=4^q:=by rw [Nat.mul_comm q 2,pow_mul];norm_num
      have W:q^(x*(q-1)) <4^q*x^(q*(q-1)):=by
        calc q^(x*(q-1)) ≤q^((2*p)*(q-1)):=Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (q-1) Bad)
             _=(q^(p*(q-1)))^2:=by rw [←pow_mul];congr 1;ring
             _<(2^q*x^(q*((q-1)/2)))^2:=Nat.pow_lt_pow_left H (by decide)
             _=4^q*x^(q*(q-1)):=by simp only [mul_pow,←pow_mul,H4,E2]
      omega
    · have bound:q≤13:=by omega
      have D:q=3∨q=5∨q=7∨q=11∨q=13:=by interval_cases q <;> first | decide | norm_num at PR
      by_cases cap:32≤p
      · have R:=smallLargeP q x D (by omega)
        have V:=Nat.pow_le_pow_right (show 0<q by omega) (Nat.mul_le_mul_right (q-1) cap)
        omega
      · exact small q x y p D (by omega) Y T A Bad (by omega) qx qy Z
  exact ⟨@large,@small,@oddCutoff⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithLiteral0 :
  (∀ s : Fin 7, (12*(3*s.val^2+3*s.val+1)+7^3*(3*s.val+2))%7=0 →
    ∃ i : Fin ([30990, 37609]:List Nat).length, let R := ([30990, 37609]:List Nat).get i
      R%7=s.val ∧ (12*(3*R^2+3*R+1)+7^3*(3*R+2))%(7^6)=0 ∧ Nat.Coprime 7 (36*(2*R+1)) ∧ 3750*(7+1)≤R ∧ R<7^6) ∧
  (∀ s : Fin 13, (12*(3*s.val^2+3*s.val+1)+13^3*(3*s.val+2))%13=0 →
    ∃ i : Fin ([2671206, 2557653]:List Nat).length, let R := ([2671206, 2557653]:List Nat).get i
      R%13=s.val ∧ (12*(3*R^2+3*R+1)+13^3*(3*R+2))%(13^6)=0 ∧ Nat.Coprime 13 (36*(2*R+1)) ∧ 3750*(13+1)≤R ∧ R<13^6) ∧
  (∀ s : Fin 19, (12*(3*s.val^2+3*s.val+1)+19^3*(3*s.val+2))%19=0 →
    ∃ i : Fin ([18051541, 9391317]:List Nat).length, let R := ([18051541, 9391317]:List Nat).get i
      R%19=s.val ∧ (12*(3*R^2+3*R+1)+19^3*(3*R+2))%(19^6)=0 ∧ Nat.Coprime 19 (36*(2*R+1)) ∧ 3750*(19+1)≤R ∧ R<19^6) ∧
  (∀ s : Fin 25, (12*(3*s.val^2+3*s.val+1)+25^3*(3*s.val+2))%25=0 →
    ∃ i : Fin ([]:List Nat).length, let R := ([]:List Nat).get i
      R%25=s.val ∧ (12*(3*R^2+3*R+1)+25^3*(3*R+2))%(25^6)=0 ∧ Nat.Coprime 25 (36*(2*R+1)) ∧ 3750*(25+1)≤R ∧ R<25^6) ∧
  (∀ s : Fin 31, (12*(3*s.val^2+3*s.val+1)+31^3*(3*s.val+2))%31=0 →
    ∃ i : Fin ([363799857, 153908140]:List Nat).length, let R := ([363799857, 153908140]:List Nat).get i
      R%31=s.val ∧ (12*(3*R^2+3*R+1)+31^3*(3*R+2))%(31^6)=0 ∧ Nat.Coprime 31 (36*(2*R+1)) ∧ 3750*(31+1)≤R ∧ R<31^6) ∧
  (∀ s : Fin 37, (12*(3*s.val^2+3*s.val+1)+37^3*(3*s.val+2))%37=0 →
    ∃ i : Fin ([1238190943, 1541341778]:List Nat).length, let R := ([1238190943, 1541341778]:List Nat).get i
      R%37=s.val ∧ (12*(3*R^2+3*R+1)+37^3*(3*R+2))%(37^6)=0 ∧ Nat.Coprime 37 (36*(2*R+1)) ∧ 3750*(37+1)≤R ∧ R<37^6) ∧
  (∀ s : Fin 43, (12*(3*s.val^2+3*s.val+1)+43^3*(3*s.val+2))%43=0 →
    ∃ i : Fin ([5941437167, 4067381034]:List Nat).length, let R := ([5941437167, 4067381034]:List Nat).get i
      R%43=s.val ∧ (12*(3*R^2+3*R+1)+43^3*(3*R+2))%(43^6)=0 ∧ Nat.Coprime 43 (36*(2*R+1)) ∧ 3750*(43+1)≤R ∧ R<43^6) ∧
  (∀ s : Fin 49, (12*(3*s.val^2+3*s.val+1)+49^3*(3*s.val+2))%49=0 →
    ∃ i : Fin ([1822057623, 13172660373]:List Nat).length, let R := ([1822057623, 13172660373]:List Nat).get i
      R%49=s.val ∧ (12*(3*R^2+3*R+1)+49^3*(3*R+2))%(49^6)=0 ∧ Nat.Coprime 49 (36*(2*R+1)) ∧ 3750*(49+1)≤R ∧ R<49^6) ∧
  (∀ s : Fin 55, (12*(3*s.val^2+3*s.val+1)+55^3*(3*s.val+2))%55=0 →
    ∃ i : Fin ([]:List Nat).length, let R := ([]:List Nat).get i
      R%55=s.val ∧ (12*(3*R^2+3*R+1)+55^3*(3*R+2))%(55^6)=0 ∧ Nat.Coprime 55 (36*(2*R+1)) ∧ 3750*(55+1)≤R ∧ R<55^6) ∧
  (∀ s : Fin 61, (12*(3*s.val^2+3*s.val+1)+61^3*(3*s.val+2))%61=0 →
    ∃ i : Fin ([19524779659, 36288940316]:List Nat).length, let R := ([19524779659, 36288940316]:List Nat).get i
      R%61=s.val ∧ (12*(3*R^2+3*R+1)+61^3*(3*R+2))%(61^6)=0 ∧ Nat.Coprime 61 (36*(2*R+1)) ∧ 3750*(61+1)≤R ∧ R<61^6) ∧
  (∀ s : Fin 67, (12*(3*s.val^2+3*s.val+1)+67^3*(3*s.val+2))%67=0 →
    ∃ i : Fin ([34552823339, 18214541195]:List Nat).length, let R := ([34552823339, 18214541195]:List Nat).get i
      R%67=s.val ∧ (12*(3*R^2+3*R+1)+67^3*(3*R+2))%(67^6)=0 ∧ Nat.Coprime 67 (36*(2*R+1)) ∧ 3750*(67+1)≤R ∧ R<67^6) ∧
  (∀ s : Fin 73, (12*(3*s.val^2+3*s.val+1)+73^3*(3*s.val+2))%73=0 →
    ∃ i : Fin ([100624726305, 63320653089]:List Nat).length, let R := ([100624726305, 63320653089]:List Nat).get i
      R%73=s.val ∧ (12*(3*R^2+3*R+1)+73^3*(3*R+2))%(73^6)=0 ∧ Nat.Coprime 73 (36*(2*R+1)) ∧ 3750*(73+1)≤R ∧ R<73^6) ∧
  (∀ s : Fin 79, (12*(3*s.val^2+3*s.val+1)+79^3*(3*s.val+2))%79=0 →
    ∃ i : Fin ([95983616096, 45817358537]:List Nat).length, let R := ([95983616096, 45817358537]:List Nat).get i
      R%79=s.val ∧ (12*(3*R^2+3*R+1)+79^3*(3*R+2))%(79^6)=0 ∧ Nat.Coprime 79 (36*(2*R+1)) ∧ 3750*(79+1)≤R ∧ R<79^6) ∧
  (∀ s : Fin 85, (12*(3*s.val^2+3*s.val+1)+85^3*(3*s.val+2))%85=0 →
    ∃ i : Fin ([]:List Nat).length, let R := ([]:List Nat).get i
      R%85=s.val ∧ (12*(3*R^2+3*R+1)+85^3*(3*R+2))%(85^6)=0 ∧ Nat.Coprime 85 (36*(2*R+1)) ∧ 3750*(85+1)≤R ∧ R<85^6) ∧
  (∀ s : Fin 91, (12*(3*s.val^2+3*s.val+1)+91^3*(3*s.val+2))%91=0 →
    ∃ i : Fin ([127432898234, 108258111267, 222998889625, 203824102658]:List Nat).length, let R := ([127432898234, 108258111267, 222998889625, 203824102658]:List Nat).get i
      R%91=s.val ∧ (12*(3*R^2+3*R+1)+91^3*(3*R+2))%(91^6)=0 ∧ Nat.Coprime 91 (36*(2*R+1)) ∧ 3750*(91+1)≤R ∧ R<91^6) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithLiteral1 :
  (∀ s : Fin 97, (12*(3*s.val^2+3*s.val+1)+97^3*(3*s.val+2))%97=0 →
    ∃ i : Fin ([440242748900, 462143513716]:List Nat).length, let R := ([440242748900, 462143513716]:List Nat).get i
      R%97=s.val ∧ (12*(3*R^2+3*R+1)+97^3*(3*R+2))%(97^6)=0 ∧ Nat.Coprime 97 (36*(2*R+1)) ∧ 3750*(97+1)≤R ∧ R<97^6) ∧
  (∀ s : Fin 103, (12*(3*s.val^2+3*s.val+1)+103^3*(3*s.val+2))%103=0 →
    ∃ i : Fin ([1025453549836, 865129161940]:List Nat).length, let R := ([1025453549836, 865129161940]:List Nat).get i
      R%103=s.val ∧ (12*(3*R^2+3*R+1)+103^3*(3*R+2))%(103^6)=0 ∧ Nat.Coprime 103 (36*(2*R+1)) ∧ 3750*(103+1)≤R ∧ R<103^6) ∧
  (∀ s : Fin 109, (12*(3*s.val^2+3*s.val+1)+109^3*(3*s.val+2))%109=0 →
    ∃ i : Fin ([443461461417, 1373396884074]:List Nat).length, let R := ([443461461417, 1373396884074]:List Nat).get i
      R%109=s.val ∧ (12*(3*R^2+3*R+1)+109^3*(3*R+2))%(109^6)=0 ∧ Nat.Coprime 109 (36*(2*R+1)) ∧ 3750*(109+1)≤R ∧ R<109^6) ∧
  (∀ s : Fin 115, (12*(3*s.val^2+3*s.val+1)+115^3*(3*s.val+2))%115=0 →
    ∃ i : Fin ([]:List Nat).length, let R := ([]:List Nat).get i
      R%115=s.val ∧ (12*(3*R^2+3*R+1)+115^3*(3*R+2))%(115^6)=0 ∧ Nat.Coprime 115 (36*(2*R+1)) ∧ 3750*(115+1)≤R ∧ R<115^6) ∧
  (∀ s : Fin 121, (12*(3*s.val^2+3*s.val+1)+121^3*(3*s.val+2))%121=0 →
    ∃ i : Fin ([]:List Nat).length, let R := ([]:List Nat).get i
      R%121=s.val ∧ (12*(3*R^2+3*R+1)+121^3*(3*R+2))%(121^6)=0 ∧ Nat.Coprime 121 (36*(2*R+1)) ∧ 3750*(121+1)≤R ∧ R<121^6) ∧
  (∀ s : Fin 127, (12*(3*s.val^2+3*s.val+1)+127^3*(3*s.val+2))%127=0 →
    ∃ i : Fin ([2594040087760, 4049425189798]:List Nat).length, let R := ([2594040087760, 4049425189798]:List Nat).get i
      R%127=s.val ∧ (12*(3*R^2+3*R+1)+127^3*(3*R+2))%(127^6)=0 ∧ Nat.Coprime 127 (36*(2*R+1)) ∧ 3750*(127+1)≤R ∧ R<127^6) ∧
  (∀ s : Fin 133, (12*(3*s.val^2+3*s.val+1)+133^3*(3*s.val+2))%133=0 →
    ∃ i : Fin ([5023525617605, 428766393564, 32475148196, 972616777924]:List Nat).length, let R := ([5023525617605, 428766393564, 32475148196, 972616777924]:List Nat).get i
      R%133=s.val ∧ (12*(3*R^2+3*R+1)+133^3*(3*R+2))%(133^6)=0 ∧ Nat.Coprime 133 (36*(2*R+1)) ∧ 3750*(133+1)≤R ∧ R<133^6) ∧
  (∀ s : Fin 139, (12*(3*s.val^2+3*s.val+1)+139^3*(3*s.val+2))%139=0 →
    ∃ i : Fin ([2868641070954, 1338679196254]:List Nat).length, let R := ([2868641070954, 1338679196254]:List Nat).get i
      R%139=s.val ∧ (12*(3*R^2+3*R+1)+139^3*(3*R+2))%(139^6)=0 ∧ Nat.Coprime 139 (36*(2*R+1)) ∧ 3750*(139+1)≤R ∧ R<139^6) ∧
  (∀ s : Fin 145, (12*(3*s.val^2+3*s.val+1)+145^3*(3*s.val+2))%145=0 →
    ∃ i : Fin ([]:List Nat).length, let R := ([]:List Nat).get i
      R%145=s.val ∧ (12*(3*R^2+3*R+1)+145^3*(3*R+2))%(145^6)=0 ∧ Nat.Coprime 145 (36*(2*R+1)) ∧ 3750*(145+1)≤R ∧ R<145^6) ∧
  (∀ s : Fin 151, (12*(3*s.val^2+3*s.val+1)+151^3*(3*s.val+2))%151=0 →
    ∃ i : Fin ([4735876990215, 2178904482772]:List Nat).length, let R := ([4735876990215, 2178904482772]:List Nat).get i
      R%151=s.val ∧ (12*(3*R^2+3*R+1)+151^3*(3*R+2))%(151^6)=0 ∧ Nat.Coprime 151 (36*(2*R+1)) ∧ 3750*(151+1)≤R ∧ R<151^6) ∧
  (∀ s : Fin 157, (12*(3*s.val^2+3*s.val+1)+157^3*(3*s.val+2))%157=0 →
    ∃ i : Fin ([6738256900533, 9485820594378]:List Nat).length, let R := ([6738256900533, 9485820594378]:List Nat).get i
      R%157=s.val ∧ (12*(3*R^2+3*R+1)+157^3*(3*R+2))%(157^6)=0 ∧ Nat.Coprime 157 (36*(2*R+1)) ∧ 3750*(157+1)≤R ∧ R<157^6) ∧
  (∀ s : Fin 163, (12*(3*s.val^2+3*s.val+1)+163^3*(3*s.val+2))%163=0 →
    ∃ i : Fin ([16554913485012, 13141087985939]:List Nat).length, let R := ([16554913485012, 13141087985939]:List Nat).get i
      R%163=s.val ∧ (12*(3*R^2+3*R+1)+163^3*(3*R+2))%(163^6)=0 ∧ Nat.Coprime 163 (36*(2*R+1)) ∧ 3750*(163+1)≤R ∧ R<163^6) ∧
  (∀ s : Fin 169, (12*(3*s.val^2+3*s.val+1)+169^3*(3*s.val+2))%169=0 →
    ∃ i : Fin ([14928124476155, 10311467337631]:List Nat).length, let R := ([14928124476155, 10311467337631]:List Nat).get i
      R%169=s.val ∧ (12*(3*R^2+3*R+1)+169^3*(3*R+2))%(169^6)=0 ∧ Nat.Coprime 169 (36*(2*R+1)) ∧ 3750*(169+1)≤R ∧ R<169^6) ∧
  (∀ s : Fin 175, (12*(3*s.val^2+3*s.val+1)+175^3*(3*s.val+2))%175=0 →
    ∃ i : Fin ([]:List Nat).length, let R := ([]:List Nat).get i
      R%175=s.val ∧ (12*(3*R^2+3*R+1)+175^3*(3*R+2))%(175^6)=0 ∧ Nat.Coprime 175 (36*(2*R+1)) ∧ 3750*(175+1)≤R ∧ R<175^6) ∧
  (∀ s : Fin 181, (12*(3*s.val^2+3*s.val+1)+181^3*(3*s.val+2))%181=0 →
    ∃ i : Fin ([1803861873233, 1126289993211]:List Nat).length, let R := ([1803861873233, 1126289993211]:List Nat).get i
      R%181=s.val ∧ (12*(3*R^2+3*R+1)+181^3*(3*R+2))%(181^6)=0 ∧ Nat.Coprime 181 (36*(2*R+1)) ∧ 3750*(181+1)≤R ∧ R<181^6) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart6 :
    let P (r : Nat) := 3 * r^2 + 3*r + 1
    let Z (a r : Nat) := 12 * P r + a^3 * (3*r+2)
    let roots : Nat → List Nat := fun
      | 7 => [30990, 37609]
      | 13 => [2671206, 2557653]
      | 19 => [18051541, 9391317]
      | 25 => []
      | 31 => [363799857, 153908140]
      | 37 => [1238190943, 1541341778]
      | 43 => [5941437167, 4067381034]
      | 49 => [1822057623, 13172660373]
      | 55 => []
      | 61 => [19524779659, 36288940316]
      | 67 => [34552823339, 18214541195]
      | 73 => [100624726305, 63320653089]
      | 79 => [95983616096, 45817358537]
      | 85 => []
      | 91 => [127432898234, 108258111267, 222998889625, 203824102658]
      | 97 => [440242748900, 462143513716]
      | 103 => [1025453549836, 865129161940]
      | 109 => [443461461417, 1373396884074]
      | 115 => []
      | 121 => []
      | 127 => [2594040087760, 4049425189798]
      | 133 => [5023525617605, 428766393564, 32475148196, 972616777924]
      | 139 => [2868641070954, 1338679196254]
      | 145 => []
      | 151 => [4735876990215, 2178904482772]
      | 157 => [6738256900533, 9485820594378]
      | 163 => [16554913485012, 13141087985939]
      | 169 => [14928124476155, 10311467337631]
      | 175 => []
      | 181 => [1803861873233, 1126289993211]
      | _ => []
    let cert (a : Nat) : Prop :=
      ∀ s : Fin a, Z a s.val % a = 0 →
        ∃ i : Fin (roots a).length,
          let R := (roots a).get i
          R % a = s.val ∧ Z a R % (a^6) = 0 ∧ Nat.Coprime a (36*(2*R+1)) ∧
            3750*(a+1) ≤ R ∧ R < a^6
    letI  (a : Nat) : Decidable (cert a) := by unfold cert; infer_instance
    (∀ (a : Nat) (h1 : 7 ≤ a) (h2 : a < 187) (h3 : a % 6 = 1), cert a) ∧
    (∀ (a r j : Nat) (hP : P r = a^3*j) 
        (h2 : a^3 ∣ 4*j+r^3*(3*r^2+1)), a^3 ∣ 12*j+3*r+2) ∧
    (∀ (a r j : Nat) (hP : P r = a^3*j) (hd : a^3 ∣ 12*j+3*r+2), a^6 ∣ Z a r) ∧
    (∀ (a r j : Nat) (hpos : 7 ≤ a) (hP : j*a ≤ 56250000)
        (hr : r < 3750*(a+1)) (hd : a^3 ∣ 12*j+3*r+2), a < 187) := by
  classical
  let P (r : Nat) := 3 * r^2 + 3*r + 1
  let Z (a r : Nat) := 12 * P r + a^3 * (3*r+2)
  let roots : Nat → List Nat := fun
    | 7 => [30990, 37609]
    | 13 => [2671206, 2557653]
    | 19 => [18051541, 9391317]
    | 25 => []
    | 31 => [363799857, 153908140]
    | 37 => [1238190943, 1541341778]
    | 43 => [5941437167, 4067381034]
    | 49 => [1822057623, 13172660373]
    | 55 => []
    | 61 => [19524779659, 36288940316]
    | 67 => [34552823339, 18214541195]
    | 73 => [100624726305, 63320653089]
    | 79 => [95983616096, 45817358537]
    | 85 => []
    | 91 => [127432898234, 108258111267, 222998889625, 203824102658]
    | 97 => [440242748900, 462143513716]
    | 103 => [1025453549836, 865129161940]
    | 109 => [443461461417, 1373396884074]
    | 115 => []
    | 121 => []
    | 127 => [2594040087760, 4049425189798]
    | 133 => [5023525617605, 428766393564, 32475148196, 972616777924]
    | 139 => [2868641070954, 1338679196254]
    | 145 => []
    | 151 => [4735876990215, 2178904482772]
    | 157 => [6738256900533, 9485820594378]
    | 163 => [16554913485012, 13141087985939]
    | 169 => [14928124476155, 10311467337631]
    | 175 => []
    | 181 => [1803861873233, 1126289993211]
    | _ => []
  let cert (a : Nat) : Prop :=
    ∀ s : Fin a, Z a s.val % a = 0 →
      ∃ i : Fin (roots a).length,
        let R := (roots a).get i
        R % a = s.val ∧ Z a R % (a^6) = 0 ∧ Nat.Coprime a (36*(2*R+1)) ∧
          3750*(a+1) ≤ R ∧ R < a^6
  letI  (a : Nat) : Decidable (cert a) := by unfold cert; infer_instance
  obtain ⟨cl7,cl13,cl19,cl25,cl31,cl37,cl43,cl49,cl55,cl61,cl67,cl73,cl79,cl85,cl91⟩ := @arithLiteral0
  obtain ⟨cl97,cl103,cl109,cl115,cl121,cl127,cl133,cl139,cl145,cl151,cl157,cl163,cl169,cl175,cl181⟩ := @arithLiteral1
  have smallCert (a : Nat) (h1 : 7 ≤ a) (h2 : a < 187) (h3 : a % 6 = 1) : cert a := by
    have H : a = 7 ∨ a = 13 ∨ a = 19 ∨ a = 25 ∨ a = 31 ∨ a = 37 ∨ a = 43 ∨ a = 49 ∨ a = 55 ∨ a = 61 ∨ a = 67 ∨ a = 73 ∨ a = 79 ∨ a = 85 ∨ a = 91 ∨ a = 97 ∨ a = 103 ∨ a = 109 ∨ a = 115 ∨ a = 121 ∨ a = 127 ∨ a = 133 ∨ a = 139 ∨ a = 145 ∨ a = 151 ∨ a = 157 ∨ a = 163 ∨ a = 169 ∨ a = 175 ∨ a = 181 := by omega
    rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst a
    · exact cl7
    · exact cl13
    · exact cl19
    · exact cl25
    · exact cl31
    · exact cl37
    · exact cl43
    · exact cl49
    · exact cl55
    · exact cl61
    · exact cl67
    · exact cl73
    · exact cl79
    · exact cl85
    · exact cl91
    · exact cl97
    · exact cl103
    · exact cl109
    · exact cl115
    · exact cl121
    · exact cl127
    · exact cl133
    · exact cl139
    · exact cl145
    · exact cl151
    · exact cl157
    · exact cl163
    · exact cl169
    · exact cl175
    · exact cl181
  have digitsCondense (a r j : Nat) (hP : P r = a^3*j) 
      (h2 : a^3 ∣ 4*j+r^3*(3*r^2+1)) : a^3 ∣ 12*j+3*r+2 := by
    have hP' : (P r : ℤ) = (a:ℤ)^3*j := by exact_mod_cast hP
    obtain ⟨k,hk⟩ := h2
    have hk' : 4*(j:ℤ)+(r:ℤ)^3*(3*(r:ℤ)^2+1)=(a:ℤ)^3*k := by exact_mod_cast hk
    have hz : (a:ℤ)^3 ∣ 12*(j:ℤ)+3*r+2 := by
      refine ⟨3*(k:ℤ)-(3*(r:ℤ)^3-3*r^2+3*r-2)*j, ?_⟩
      simp only [P, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hP'
      linear_combination 3*hk' - (3*(r:ℤ)^3-3*r^2+3*r-2)*hP'
    exact_mod_cast hz
  have combined (a r j : Nat) (hP : P r = a^3*j) (hd : a^3 ∣ 12*j+3*r+2) :
      a^6 ∣ Z a r := by
    obtain ⟨u,hu⟩ := hd
    refine ⟨u, ?_⟩
    unfold Z
    rw [hP]
    calc
      _ = a^3 * (12*j+3*r+2) := by ring
      _ = a^6*u := by rw [hu]; ring
  have boundWeight (a r j : Nat) (hpos : 7 ≤ a) (hP : j*a ≤ 56250000)
      (hr : r < 3750*(a+1)) (hd : a^3 ∣ 12*j+3*r+2) : a < 187 := by
    by_contra! h
    have hj : j ≤ 301000 := by
      by_contra! h'
      have hh := Nat.mul_le_mul h' h
      omega
    have hl := Nat.le_of_dvd (by omega : 0 < 12*j+3*r+2) hd
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le h
    rw [hs] at hr hl
    ring_nf at hl hr
    omega
  exact ⟨@smallCert,@digitsCondense,@combined,@boundWeight⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart7 :
    let P (r : Nat) := 3 * r^2 + 3*r + 1
    let Z (a r : Nat) := 12 * P r + a^3 * (3*r+2)
    (∀ (a r : Nat) (ha : 7 ≤ a) (hm : a%6=1) (ha' : a < 187)
        (hr : r < 3750*(a+1)) (hZ : a^6 ∣ Z a r), False) ∧
    (∀ (a h j r : ℝ) (ha : 7 ≤ a) (hh : 3750 ≤ h) (hj : j*a ≤ 4*h^2)
        (hr : r ≤ h*(a+1)) (hdiv : a^3 ≤ 12*j+3*r+2), (a+1)/h < 13/250) ∧
    (∀ (h A q T : ℝ) (hh : 3750 ≤ h) (hA : 8 ≤ A)
        (hq : |q-1| ≤ 14/h) (hT : T = 1+q/(A*h)), |q/T-1| ≤ (57/4)/h) ∧
    (∀ (a u : ℤ) (h : ℝ) (ha : 7 ≤ a) (hh : 3750 ≤ h) (hm : a%6=1)
        (hs : ((a:ℝ)+1)/h < 13/250)
        (hv : |((6*u-4*(a+1) : ℤ):ℝ)| ≤ (57/2)*(((a:ℝ)+1)/h)+28/h+28/((a:ℝ)+1)^2), False) := by
  classical
  let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
  let P (r : Nat) := 3 * r^2 + 3*r + 1
  let Z (a r : Nat) := 12 * P r + a^3 * (3*r+2)
  let roots : Nat → List Nat := fun
    | 7 => [30990, 37609]
    | 13 => [2671206, 2557653]
    | 19 => [18051541, 9391317]
    | 25 => []
    | 31 => [363799857, 153908140]
    | 37 => [1238190943, 1541341778]
    | 43 => [5941437167, 4067381034]
    | 49 => [1822057623, 13172660373]
    | 55 => []
    | 61 => [19524779659, 36288940316]
    | 67 => [34552823339, 18214541195]
    | 73 => [100624726305, 63320653089]
    | 79 => [95983616096, 45817358537]
    | 85 => []
    | 91 => [127432898234, 108258111267, 222998889625, 203824102658]
    | 97 => [440242748900, 462143513716]
    | 103 => [1025453549836, 865129161940]
    | 109 => [443461461417, 1373396884074]
    | 115 => []
    | 121 => []
    | 127 => [2594040087760, 4049425189798]
    | 133 => [5023525617605, 428766393564, 32475148196, 972616777924]
    | 139 => [2868641070954, 1338679196254]
    | 145 => []
    | 151 => [4735876990215, 2178904482772]
    | 157 => [6738256900533, 9485820594378]
    | 163 => [16554913485012, 13141087985939]
    | 169 => [14928124476155, 10311467337631]
    | 175 => []
    | 181 => [1803861873233, 1126289993211]
    | _ => []
  obtain ⟨smallCert,digitsCondense,combined,boundWeight⟩ := @arithPart6
  have Pcong {a r s : Nat} (h : Nat.ModEq a r s) : Nat.ModEq a (P r) (P s) := by
    exact (((Nat.ModEq.refl 3).mul (h.pow 2)).add ((Nat.ModEq.refl 3).mul h)).add (Nat.ModEq.refl 1)
  have Zcong {a r s : Nat} (h : Nat.ModEq a r s) : Nat.ModEq a (Z a r) (Z a s) := by
    exact ((Nat.ModEq.refl 12).mul (Pcong h)).add ((Nat.ModEq.refl (a^3)).mul
      (((Nat.ModEq.refl 3).mul h).add (Nat.ModEq.refl 2)))
  have noRoot (a r : Nat) (ha : 7 ≤ a) (hm : a%6=1) (ha' : a < 187)
      (hr : r < 3750*(a+1)) (hZ : a^6 ∣ Z a r) : False := by
    have ha0 : 0 < a := by omega
    have hsmall : a ∣ a^6 := ⟨a^5, by ring⟩
    have h1 := Nat.mod_eq_zero_of_dvd (dvd_trans hsmall hZ)
    let s : Fin a := ⟨r%a,Nat.mod_lt _ ha0⟩
    have hs : Nat.ModEq a s.val r := Nat.mod_mod _ _
    have h2 : Z a s.val % a = 0 := Eq.trans (show Z a s.val % a = Z a r % a from Zcong hs) h1
    obtain ⟨i,hi⟩ := smallCert a ha ha' hm s h2
    let R := (roots a).get i
    change R%a=s.val ∧ Z a R % (a^6) = 0 ∧ Nat.Coprime a (36*(2*R+1)) ∧ 3750*(a+1) ≤ R ∧ R<a^6 at hi
    obtain ⟨hres,h0,hcop,hlo,hhi⟩ := hi
    have hRr : Nat.ModEq a r R := hres.symm
    have hA0 : Nat.ModEq a a 0 := by simp [Nat.ModEq]
    let Q := 36*(R+r+1)+3*a^3
    have hqmod : Nat.ModEq a Q (36*(2*R+1)) := by
      have H := ((Nat.ModEq.refl 36).mul (((Nat.ModEq.refl R).add hRr).add (Nat.ModEq.refl 1))).add
        ((Nat.ModEq.refl 3).mul (hA0.pow 3))
      simpa [Q,two_mul] using H
    have hqa : Nat.Coprime a Q := by
      change a.gcd Q = 1
      change a.gcd (36*(2*R+1)) = 1 at hcop
      rw [Nat.gcd_rec a Q, (hqmod : Q%a=(36*(2*R+1))%a), ← Nat.gcd_rec a (36*(2*R+1))]
      exact hcop
    have hqa' : Nat.Coprime (a^6) Q := hqa.pow_left 6
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show r ≤ R by omega)
    have heq : Z a R = Z a r+d*Q := by
      dsimp [Q]
      rw [hd]
      unfold Z P
      ring
    have hsub := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h0) hZ
    rw [heq,Nat.add_sub_cancel_left] at hsub
    have hdiv : a^6 ∣ d := by
      first | exact hqa'.dvd_of_dvd_mul_right hsub
            | exact hqa'.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using hsub)
    have H := Nat.le_of_dvd (by omega : 0<d) hdiv
    omega
  have slope (a h j r : ℝ) (ha : 7 ≤ a) (hh : 3750 ≤ h) (hj : j*a ≤ 4*h^2)
      (hr : r ≤ h*(a+1)) (hdiv : a^3 ≤ 12*j+3*r+2) :
      (a+1)/h < 13/250 := by
    have ha0 : 0 < a := by linarith
    have h0 : 0 < h := by linarith
    have h4 : a^4 ≤ 48*h^2 + 3*h*a*(a+1)+2*a := by
      have H := mul_le_mul_of_nonneg_right hdiv ha0.le
      have H2 := mul_le_mul_of_nonneg_right hr ha0.le
      nlinarith
    have hposprod : 0 ≤ h*a := by positivity
    have hqa : 3*h*a*(a+1)+2*a ≤ 4*h*a^2 := by
      have H := mul_nonneg (by linarith : 0 ≤ a-7) (mul_nonneg h0.le ha0.le)
      have H2 := mul_nonneg (by linarith : 0 ≤ 2*h-2) ha0.le
      nlinarith
    have h10 : a^2 < 10*h := by
      by_contra! hbad
      have H := mul_le_mul_of_nonneg_right hbad (sq_nonneg a)
      have H2 := mul_le_mul_of_nonneg_right hbad h0.le
      have hpos := sq_pos_of_pos h0
      nlinarith
    have hs : 600*a < 31*h := by
      by_contra! bad
      have H := mul_self_le_mul_self (by positivity : 0 ≤ 31*h) bad
      have H2 := mul_nonneg (by linarith : 0 ≤ h-3750) h0.le
      nlinarith
    apply (div_lt_iff₀ h0).mpr
    linarith
  have denom (h A q T : ℝ) (hh : 3750 ≤ h) (hA : 8 ≤ A)
      (hq : |q-1| ≤ 14/h) (hT : T = 1+q/(A*h)) :
      |q/T-1| ≤ (57/4)/h := by
    have h0 : 0 < h := by linarith
    have hA0 : 0 < A := by linarith
    have he : 14/h ≤ 1/100 := (div_le_iff₀ h0).mpr (by linarith)
    have hlo := (abs_le.mp (hq.trans he)).1
    have hhi := (abs_le.mp (hq.trans he)).2
    have hq0 : 0 ≤ q := by linarith
    have t1 : 1 ≤ T := by
      rw [hT]
      linarith [div_nonneg hq0 (mul_nonneg hA0.le h0.le)]
    have t0 : 0 < T := by linarith
    have heq : q/T-1 = (q-1)-q^2/(A*h*T) := by
      field_simp [t0.ne',hA0.ne',h0.ne']
      have hh' : T*(A*h) = A*h+q := by rw [hT]; field_simp
      linear_combination -q*hh'
    have hu : q^2/(A*h*T) ≤ (1/4)/h := by
      apply (div_le_iff₀ (by positivity : 0<A*h*T)).mpr
      have heq' : ((1/4:ℝ)/h)*(A*h*T) = A*T/4 := by field_simp
      rw [heq']
      have H := mul_self_le_mul_self hq0 (by linarith : q ≤ 101/100)
      have H2 := mul_le_mul_of_nonneg_left t1 hA0.le
      nlinarith
    rw [heq]
    calc
      _ ≤ |q-1| + |q^2/(A*h*T)| := abs_sub _ _
      _ ≤ 14/h+(1/4)/h := add_le_add hq (by simpa [abs_of_nonneg (by positivity : 0 ≤ q^2/(A*h*T))] using hu)
      _ = _ := by ring
  have close (a u : ℤ) (h : ℝ) (ha : 7 ≤ a) (hh : 3750 ≤ h) (hm : a%6=1)
      (hs : ((a:ℝ)+1)/h < 13/250)
      (hv : |((6*u-4*(a+1) : ℤ):ℝ)| ≤ (57/2)*(((a:ℝ)+1)/h)+28/h+28/((a:ℝ)+1)^2) : False := by
    have ha' : 7 ≤ (a:ℝ) := by exact_mod_cast ha
    have h0 : 0<h := by linarith
    have h1 : 28/h ≤ 28/3750 := (div_le_iff₀ h0).mpr (by linarith)
    have h2 : 28/((a:ℝ)+1)^2 ≤ 28/64 := by
      apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
      have H := mul_self_le_mul_self (by norm_num : (0:ℝ)≤8) (by linarith : 8 ≤ (a:ℝ)+1)
      nlinarith
    have hg : |((6*u-4*(a+1):ℤ):ℝ)| < 2 := by linarith
    have hv1 : (-2:ℝ)<((6*u-4*(a+1):ℤ):ℝ) := (abs_lt.mp hg).1
    have hv2 : ((6*u-4*(a+1):ℤ):ℝ)<(2:ℝ) := (abs_lt.mp hg).2
    have h3 : (-2:ℤ)<6*u-4*(a+1) := by exact_mod_cast hv1
    have h4 : 6*u-4*(a+1)<(2:ℤ) := by exact_mod_cast hv2
    omega
  exact ⟨@noRoot,@slope,@denom,@close⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart8 :
    let P (r : Nat) := 3 * r^2 + 3*r + 1
    (∀ (a r j : ℕ) (h : ℝ) (ha : 7 ≤ a) (H : (r:ℝ)+1=((a:ℝ)+1)*h)
        (J : P r = a^3*j), (j:ℝ)*a ≤ 4*h^2) ∧
    (∀ (m a r : ℕ) (ha : 2 ≤ a) (hr : 0 < r)
        (hh : ((r:ℝ)+1)/((a:ℝ)+1)<3750)
        (tie : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)), False) := by
  classical
  let P (r : Nat) := 3 * r^2 + 3*r + 1
  obtain ⟨firstDigit,secondDigit,expDominates,twoOddBound,stripOddPow,gpDigits,twoCubicDigits,allPrimeDigit⟩ := @arithPart0
  obtain ⟨large,small,oddCutoff⟩ := @arithPart2
  obtain ⟨smallCert,digitsCondense,combined,boundWeight⟩ := @arithPart6
  obtain ⟨noRoot,slope,denom,close⟩ := @arithPart7
  have quotientSize (a r j : ℕ) (h : ℝ) (ha : 7 ≤ a) (H : (r:ℝ)+1=((a:ℝ)+1)*h)
      (J : P r = a^3*j) : (j:ℝ)*a ≤ 4*h^2 := by
    have A : 7 ≤ (a:ℝ) := by exact_mod_cast ha
    have J' : 3*(r:ℝ)^2+3*r+1=(a:ℝ)^3*j := by exact_mod_cast J
    have A2 : 3*((a:ℝ)+1)^2 ≤ 4*(a:ℝ)^2 := by nlinarith only [mul_nonneg (show 0≤(a:ℝ)-7 by linarith) (show 0≤(a:ℝ)+1 by linarith)]
    have B : (j:ℝ)*(a:ℝ)^3 ≤ 3*((r:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg r (α:=ℝ)]
    rw [H] at B
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (by linarith : 0<(a:ℝ)))
    nlinarith only [B,mul_le_mul_of_nonneg_right A2 (sq_nonneg h)]
  have shortExcluded (a r j : ℕ) (h : ℝ) (ha : 7 ≤ a) (hm : a%6=1) (hh : h < 3750)
      (H : (r:ℝ)+1=((a:ℝ)+1)*h) (J : P r=a^3*j) (h2 : a^3 ∣ 4*j+r^3*(3*r^2+1)) : False := by
    have Q := quotientSize a r j h ha H J
    have A : 0 < (a:ℝ)+1 := by positivity
    have h0 : 0<h := by
      have HR : 0 < ((a:ℝ)+1)*h := H ▸ (by positivity)
      exact pos_of_mul_pos_right HR A.le
    have B : (j:ℝ)*a ≤ 56250000 := by nlinarith only [Q,mul_self_le_mul_self h0.le hh.le]
    have C : (r:ℝ)<3750*((a:ℝ)+1) := by nlinarith only [H,mul_lt_mul_of_pos_left hh A]
    have Bn : j*a ≤ 56250000 := by exact_mod_cast B
    have Cn : r < 3750*(a+1) := by exact_mod_cast C
    have dig := digitsCondense a r j J h2
    exact noRoot a r ha hm (boundWeight a r j ha Bn Cn dig) Cn (combined a r j J dig)
  have noSmallPositiveTie (m a r : ℕ) (ha : 2 ≤ a) (hr : 0 < r)
      (hh : ((r:ℝ)+1)/((a:ℝ)+1)<3750)
      (tie : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)) : False := by
    have H := gpDigits m 3 a r (by norm_num) (by omega) tie
    by_cases small : r=1
    · subst r
      have H1 := firstDigit 1 2 a 3 (by decide) (by decide) (by omega) H
      norm_num at H1
      have E := Nat.le_of_dvd (by decide : 0<7) H1
      have G := Nat.pow_le_pow_left ha 3
      omega
    · obtain ⟨j,J,D⟩ := twoCubicDigits r a (by omega) (by omega) H
      have div : a ∣ 3*r^2+3*r+1 := by rw [J];exact dvd_mul_of_dvd_left (dvd_pow_self a (by decide : 3 ≠ 0)) j
      have mod := allPrimeDigit a r div
      have H0 : 7 ≤ a := by omega
      let h := ((r:ℝ)+1)/((a:ℝ)+1)
      have N : (r:ℝ)+1=((a:ℝ)+1)*h := by dsimp [h];field_simp <;> ring
      exact shortExcluded a r j h H0 mod hh N J D
  exact ⟨@quotientSize,@noSmallPositiveTie⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart9 :
    (∀ (a u : ℤ) (h n T RN : ℝ) (ha : 7 ≤ a) (hm : a%6=1) (hh : 3750 ≤ h)
        (N : n=((a:ℝ)+1)*h) (hs : ((a:ℝ)+1)/h < 13/250)
        (denB : |n*(T-1)-1| ≤ 14/h)
        (numB : |n*(1-RN)-3*(1-(u:ℝ)/((a:ℝ)+1))| ≤ 14/n+14/((a:ℝ)+1)^3)
        (tie : RN*T=1), False) := by
  classical
  let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
  obtain ⟨noRoot,slope,denom,close⟩ := @arithPart7
  have ratioContradiction (a u : ℤ) (h n T RN : ℝ) (ha : 7 ≤ a) (hm : a%6=1) (hh : 3750 ≤ h)
      (N : n=((a:ℝ)+1)*h) (hs : ((a:ℝ)+1)/h < 13/250)
      (denB : |n*(T-1)-1| ≤ 14/h)
      (numB : |n*(1-RN)-3*(1-(u:ℝ)/((a:ℝ)+1))| ≤ 14/n+14/((a:ℝ)+1)^3)
      (tie : RN*T=1) : False := by
    let A : ℝ := (a:ℝ)+1
    let c : ℝ := 1-(u:ℝ)/A
    have AA : 8 ≤ A := by
      have H : 7 ≤ (a:ℝ) := by exact_mod_cast ha
      dsimp [A];linarith
    have A0 : 0 < A := by linarith
    have h0 : 0 < h := by linarith
    have n0 : 0 < n := by rw [N];change 0<A*h;positivity
    have T0 : T≠0 := by intro V;rw [V,mul_zero] at tie;norm_num at tie
    have rt : RN=1/T := (eq_div_iff T0).mpr tie
    let q := n*(T-1)
    have th : T=1+q/(A*h) := by change n=A*h at N;dsimp [q];rw [← N];field_simp <;> ring
    have db := denom h A q T hh AA denB th
    have denId : q/T=n*(1-RN) := by dsimp [q];rw [rt];field_simp <;> ring
    rw [denId] at db
    change |n*(1-RN)-3*c| ≤ 14/n+14/A^3 at numB
    have ab : |3*c-1| ≤ 14/n+14/A^3+(57/4)/h := by
      calc |3*c-1| = |-(n*(1-RN)-3*c)+(n*(1-RN)-1)| := by congr 1;ring
           _ ≤ |n*(1-RN)-3*c|+|n*(1-RN)-1| := by simpa only [abs_neg] using abs_add_le (-(n*(1-RN)-3*c)) (n*(1-RN)-1)
           _ ≤ _ := add_le_add numB db
    have vid : ((6*u-4*(a+1):ℤ):ℝ)= -(2*A)*(3*c-1) := by
      push_cast;dsimp [A,c];change _ = -(2*((a:ℝ)+1))*(3*(1-(u:ℝ)/((a:ℝ)+1))-1)
      have hZ : (a:ℝ)+1 ≠0 := A0.ne'
      field_simp <;> ring
    apply close a u h ha hh hm hs
    rw [vid,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤2*A)]
    have Hb := mul_le_mul_of_nonneg_left ab (by positivity : 0≤2*A)
    change _ ≤ (57/2)*(A/h)+28/h+28/A^2
    calc _ ≤ _ := Hb
         _ = _ := by change n=A*h at N;rw [N];field_simp <;> ring
  exact @ratioContradiction
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem packedNoCubic :
    let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
    let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
    let LowPair (p a m r:ℕ):Prop :=
      0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
       2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
       (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
       ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
    ∀ a m r : ℕ, LowPair 3 a m r → x m 3 a r ≠ x m 3 a (r+1) := by
  classical
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  let term (m a i : ℕ) : ℕ := (m.choose i * a^i)^3
  let num (m a r : ℕ) : ℕ := ∑ i ∈ range (r+1), term m a i
  let P (r : Nat) := 3 * r^2 + 3*r + 1
  obtain ⟨_,_,_,_,_,_,twoCubicDigits,allPrimeDigit⟩ := @arithPart0
  obtain ⟨_,digitsCondense,_,_⟩ := @arithPart6
  obtain ⟨_,slope,_,_⟩ := @arithPart7
  obtain ⟨quotientSize,noSmallPositiveTie⟩ := @arithPart8
  obtain ⟨_,actualTie,_⟩ := @numPart3
  have ratioContradiction := @arithPart9
  have trueDenError := @denPart8
  have windowNum := @numPart4
  change (∀ (r a : ℕ) (ha : 0 < a) (hr : 2 ≤ r)
      (H : denom r a 3 ≡ denom (r+1) a 3 [MOD a^(3*(r+1))]), ∃ j : ℕ, 3*r^2+3*r+1=a^3*j ∧ a^3 ∣ 4*j+r^3*(3*r^2+1)) at twoCubicDigits
  change (∀ (a r : ℕ) (ha : a ∣ 3*r^2+3*r+1), a%6=1) at allPrimeDigit
  change (∀ (a r j : Nat) (hP : P r = a^3*j) 
      (h2 : a^3 ∣ 4*j+r^3*(3*r^2+1)), a^3 ∣ 12*j+3*r+2) at digitsCondense
  change (∀ (a h j r : ℝ) (ha : 7 ≤ a) (hh : 3750 ≤ h) (hj : j*a ≤ 4*h^2)
      (hr : r ≤ h*(a+1)) (hdiv : a^3 ≤ 12*j+3*r+2), (a+1)/h < 13/250) at slope
  change (∀ (a r j : ℕ) (h : ℝ) (ha : 7 ≤ a) (H : (r:ℝ)+1=((a:ℝ)+1)*h)
      (J : P r = a^3*j), (j:ℝ)*a ≤ 4*h^2) at quotientSize
  change (∀ (m a r : ℕ) (ha : 2 ≤ a) (hr : 0 < r)
      (hh : ((r:ℝ)+1)/((a:ℝ)+1)<3750)
      (tie : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)), False) at noSmallPositiveTie
  change (∀ (m a r : ℕ) (ha : 0 < a)
      (H : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1)), ((num m a (r+1):ℝ)/(((a:ℝ)+1)^3*(num m a r:ℝ)))*
        ((((a:ℝ)+1)^3*(denom r a 3:ℝ))/(denom (r+1) a 3:ℝ))=1) at actualTie
  change (∀ (a u : ℤ) (h n T RN : ℝ) (ha : 7 ≤ a) (hm : a%6=1) (hh : 3750 ≤ h)
      (N : n=((a:ℝ)+1)*h) (hs : ((a:ℝ)+1)/h < 13/250)
      (denB : |n*(T-1)-1| ≤ 14/h)
      (numB : |n*(1-RN)-3*(1-(u:ℝ)/((a:ℝ)+1))| ≤ 14/n+14/((a:ℝ)+1)^3)
      (tie : RN*T=1), False) at ratioContradiction
  change (∀ (r a : ℕ) (ha : 7 ≤ a) (h : ℝ) (hh : 3750 ≤ h)
      (N : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h), let T := ((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ)
      |((r+1:ℕ):ℝ)*(T-1)-1| ≤ 14/h) at trueDenError
  change (∀ (m a r : ℕ) (ha : 7 ≤ a) (hm : 5 ≤ m) (hr : 9 ≤ r)
      (win : r ≤ middle a m)
      (tie : OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r=OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1))
      (T : ℝ) (hT : T=((a:ℝ)+1)^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ))
      (t1 : 1 ≤ T), let A : ℝ := (a:ℝ)+1
      let u : ℝ := (a:ℝ)*m-(2*a+1)*r
      let n : ℝ := (r:ℝ)+1
      let RN := (num m a (r+1):ℝ)/(A^3*(num m a r:ℝ))
      |n*(1-RN)-3*(1-u/A)| ≤ 14/n+7/A^3) at windowNum
  have finish (a m r : ℕ) (lp : LowPair 3 a m r) :
      OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) r ≠ OMA.S_arxiv_2604_14639.x m 3 (a:ℝ) (r+1) := by
    rintro tie
    obtain ⟨_,ha,_,hm,hr,ar,_,win,_,_,digits,_⟩ := lp
    let A : ℝ := (a:ℝ)+1
    let n : ℝ := (r:ℝ)+1
    let h := n/A
    let u : ℤ := (a:ℤ)*m-(2*a+1)*r
    let T := A^3*(denom r a 3:ℝ)/(denom (r+1) a 3:ℝ)
    let RN := (num m a (r+1):ℝ)/(A^3*(num m a r:ℝ))
    have A0 : 0<A := by dsimp [A];positivity
    have n0 : 0<n := by dsimp [n];positivity
    have N : n=A*h := by dsimp [h];field_simp
    by_cases sm : h<3750
    · exact noSmallPositiveTie m a r (by omega) hr sm tie
    push_neg at sm
    obtain ⟨j,J,D⟩ := twoCubicDigits r a (by omega) (by omega) digits
    have vd : a ∣ 3*r^2+3*r+1 := by rw [J];exact dvd_mul_of_dvd_left (dvd_pow_self a (by decide : 3 ≠ 0)) j
    have hm6 := allPrimeDigit a r vd
    have ha7 : 7≤a := by omega
    have AA : 8≤A := by
      have H : 7≤(a:ℝ) := by exact_mod_cast ha7
      dsimp [A];linarith
    have r9 : 9≤r := by
      have Z := mul_le_mul AA sm (by norm_num : (0:ℝ)≤3750) A0.le
      have RR : (9:ℝ)≤r := by dsimp [n] at N;linarith
      exact_mod_cast RR
    have jBound := quotientSize a r j h ha7 N J
    have zD : a^3 ∣ 12*j+3*r+2 := digitsCondense a r j J D
    have dBound : (a:ℝ)^3≤12*j+3*r+2 := by
      exact_mod_cast Nat.le_of_dvd (by omega : 0<12*j+3*r+2) zD
    have R : (r:ℝ) ≤ h*((a:ℝ)+1) := by dsimp [n,A] at N;linarith only [N]
    have sl := slope a h j r (by exact_mod_cast ha7) sm jBound R dBound
    have N' : ((r+1:ℕ):ℝ)=((a:ℝ)+1)*h := by simpa [n,A] using N
    have dE := trueDenError r a ha7 h sm N'
    change |((r+1:ℕ):ℝ)*(T-1)-1|≤14/h at dE
    have dQ : |n*(T-1)-1|≤14/h := by simpa only [Nat.cast_add,Nat.cast_one] using dE
    have e14 : 14/h ≤ 1 := (div_le_one (by linarith : 0<h)).mpr (by linarith)
    have t1 : 1≤T := by
      have lower := (abs_le.mp (dQ.trans e14)).1
      by_contra! less
      have neg := mul_neg_of_pos_of_neg n0 (sub_neg.mpr less)
      linarith
    have nE := windowNum m a r ha7 hm r9 win tie T rfl t1
    have ux : (u:ℝ)=(a:ℝ)*m-(2*a+1)*r := by dsimp [u];push_cast <;> rfl
    have nB : |n*(1-RN)-3*(1-(u:ℝ)/A)|≤14/n+14/A^3 := by
      rw [ux]
      apply nE.trans
      have X : 7/A^3 ≤ 14/A^3 := div_le_div_of_nonneg_right (by norm_num) (pow_pos A0 3).le
      change 14/n+7/A^3 ≤ 14/n+14/A^3
      linarith only [X]
    have eq : RN*T=1 := actualTie m a r (by omega) tie
    apply ratioContradiction (a:ℤ) u h n T RN (by exact_mod_cast ha7) (by exact_mod_cast hm6) sm
    · simpa only [Int.cast_natCast] using N
    · simpa only [Int.cast_natCast] using sl
    · exact dQ
    · simpa only [Int.cast_natCast] using nB
    · exact eq
  exact @finish
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart3 :
    let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
    let survivor (s r a p:ℕ):Prop:=s=3 ∧ r=1 ∧ a=2 ∧ (p=2 ∨ p=4)
    letI (s r a p:ℕ):Decidable (survivor s r a p):=by unfold survivor;infer_instance
    (∀ (q r s p:ℕ)(Q:q.Prime)(S:r<s)(D:s≤r+2)(B:3≤q)(Z:q∣s^p-r^p)(P:0<p), ¬q∣s ∧ ¬q∣r) ∧
    (∀ (r s a p:ℕ)(R:0<r)(S:r<s)(D:s≤r+2)(A:2≤a)(P:0<p)(U:s≤2*p)
       (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]), survivor s r a p) := by
  classical
  let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
  obtain ⟨firstDigit,secondDigit,expDominates,twoOddBound,stripOddPow,gpDigits,twoCubicDigits,allPrimeDigit⟩ := @arithPart0
  obtain ⟨large,small,oddCutoff⟩ := @arithPart2
  let block (b k p:ℕ):ℕ:=k^p*(1+(b*(2*k-1))^p)
  have twoChoose (k:ℕ):(2*k).choose 2=k*(2*k-1):=by
    rw [Nat.choose_two_right,show 2*k*(2*k-1)=k*(2*k-1)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
  have twoBlock (k b p:ℕ):(2*k)^p+(2*b)^p*((2*k).choose 2)^p=2^p*block b k p:=by
    rw [twoChoose];simp only [block,mul_pow];ring
  have blockBound (p b k:ℕ)(P:0<p)(U:b<p)(K:k≤p)(O:Odd k)(Z:2^p∣block b k p):p≤8:=by
    have C:Nat.Coprime (2^p) (k^p):=Nat.Coprime.pow _ _ (Nat.coprime_two_left.mpr O)
    have D:2^p∣1+(b*(2*k-1))^p:=C.dvd_of_dvd_mul_left Z
    have E:2^p≤1+b*(2*k-1):=Nat.le_of_dvd (by omega) (stripOddPow _ p P D)
    by_contra! h
    have J:=expDominates p h
    have V:=Nat.mul_le_mul (show b≤p by omega) (show 2*k-1≤2*p by omega)
    nlinarith only [J,E,V,P,h]
  have twoEvenBound (u b p:ℕ)(R:0<u)(P:0<p)(A:0<b)(F:2*b<2*(u+1))(B:2*(u+1)≤2*p)
     (H:denom (2*u) (2*b) p≡denom (2*(u+1)) (2*b) p [MOD (2*b)^(p*(2*u+1))]):p≤8:=by
    have M:=secondDigit (2*u) (2*(u+1)) (2*b) p (by omega) (by omega) (by omega) H
    have DD:(2^p)^2∣((2*b)^p)^2:=pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right 2 b) p) 2
    have Z:=M.of_dvd DD
    rw [twoBlock,twoBlock,pow_two] at Z
    have T:=Nat.ModEq.mul_left_cancel' (pow_ne_zero p (by decide : (2:ℕ)≠0)) Z
    have zero(k:ℕ)(D:2∣k):block b k p≡0 [MOD 2^p]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd D p) _)
    rcases Nat.even_or_odd u with ev|op
    · have V:=T.symm.trans (zero u ev.two_dvd)
      exact blockBound p b (u+1) P (by omega) (by omega) (by exact Nat.odd_iff.mpr (by have a:=Nat.even_iff.mp ev;omega)) (Nat.modEq_zero_iff_dvd.mp V)
    · have V:=T.trans (zero (u+1) (by have a:=Nat.odd_iff.mp op;omega))
      exact blockBound p b u P (by omega) (by omega) op (Nat.modEq_zero_iff_dvd.mp V)
  let survivor (s r a p:ℕ):Prop:=s=3 ∧ r=1 ∧ a=2 ∧ (p=2 ∨ p=4)
  letI (s r a p:ℕ):Decidable (survivor s r a p):=by unfold survivor;infer_instance
  let evenTest (s r a p:ℕ):Bool:=decide (1≤r → r<s → s≤r+2 → 2≤a → a<s → 2∣a → s≤2*p →
    denom r a p ≡denom s a p [MOD a^(p*(r+1))] → survivor s r a p)
  let evenAll :Bool:=(List.range 9).all fun p=>(List.range (2*p+1)).all fun s=>(List.range s).all fun r=>(List.range s).all fun a=>evenTest s r a p
  have finiteEven :evenAll=true:=by decide
  have evenSmall (s r a p:ℕ)(P:p≤8)(R:1≤r)(T:r<s)(S:s≤r+2)(A:2≤a)(U:a<s)(Z:2∣a)(B:s≤2*p)
     (H:denom r a p ≡denom s a p [MOD a^(p*(r+1))]):survivor s r a p:=by
    have K:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp finiteEven p (List.mem_range.mpr (by omega))) s (List.mem_range.mpr (by omega))) r (List.mem_range.mpr T)) a (List.mem_range.mpr U)
    exact of_decide_eq_true K R T S A U Z B H
  have coprimePair (q r s p:ℕ)(Q:q.Prime)(S:r<s)(D:s≤r+2)(B:3≤q)(Z:q∣s^p-r^p)(P:0<p):¬q∣s ∧ ¬q∣r:=by
    have E:r^p≡s^p [MOD q]:=(Nat.modEq_iff_dvd' (Nat.pow_le_pow_left S.le _)).mpr Z
    have I:q∣r^p ↔ q∣s^p:=by
      constructor
      · intro h;exact Nat.modEq_zero_iff_dvd.mp (E.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
      · intro h;exact Nat.modEq_zero_iff_dvd.mp (E.trans (Nat.modEq_zero_iff_dvd.mpr h))
    have N:¬(q∣s ∧ q∣r):=by intro ⟨a,b⟩;have U:=Nat.le_of_dvd (show 0<s-r by omega) (Nat.dvd_sub a b);omega
    exact ⟨fun h=>N ⟨h,Q.dvd_of_dvd_pow (I.mpr (dvd_trans h (dvd_pow_self s P.ne')))⟩,
      fun h=>N ⟨Q.dvd_of_dvd_pow (I.mp (dvd_trans h (dvd_pow_self r P.ne'))),h⟩⟩
  have gate (r s a p:ℕ)(R:0<r)(S:r<s)(D:s≤r+2)(A:2≤a)(P:0<p)(U:s≤2*p)
     (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]):survivor s r a p:=by
    have Z:=firstDigit r s a p R S.le (by omega) H
    have delta:0<s^p-r^p:=Nat.sub_pos_of_lt (Nat.pow_lt_pow_left S P.ne')
    have lo:0<r^p:=pow_pos R _
    have AS:a<s:=by
      by_contra! h
      have L:=Nat.pow_le_pow_left h p
      have V:=Nat.le_of_dvd delta Z
      omega
    by_cases E:2∣a
    · have Z2:2^p∣s^p-r^p:=(pow_dvd_pow_of_dvd E p).trans Z
      have V:r^p ≡ s^p [MOD 2]:=(Nat.modEq_iff_dvd' (Nat.pow_le_pow_left S.le _)).mpr ((dvd_pow_self 2 P.ne').trans Z2)
      have parity:r%2=s%2:=by
        have norm (u:ℕ):u^p%2=u%2:=by
          rw [Nat.pow_mod]
          rcases (show u%2=0 ∨ u%2=1 by omega) with z|z <;> rw [z] <;> simp [zero_pow,P.ne']
        change r^p%2=s^p%2 at V
        simpa only [norm] using V
      have SS:s=r+2:=by omega
      by_cases O:r%2=1
      · exact evenSmall s r a p (twoOddBound r s p R SS O P U Z2) R S D A AS E U H
      · let u:=r/2;let b:=a/2
        have r0:r=2*u:=by dsimp [u];omega
        have s0:s=2*(u+1):=by omega
        have a0:a=2*b:=by dsimp [b];omega
        have J:p≤8:=by rw [r0,s0,a0] at H;exact twoEvenBound u b p (by omega) P (by omega) (by omega) (by omega) H
        exact evenSmall s r a p J R S D A AS E U H
    · let q:=a.minFac
      have Q:q.Prime:=Nat.minFac_prime (by omega)
      have V:q∣a:=Nat.minFac_dvd _
      have B:3≤q:=by
        have M:=Q.two_le
        have ne:q≠2:=fun e=>E (e ▸ V)
        omega
      have DQ:q^p∣s^p-r^p:=(pow_dvd_pow_of_dvd V p).trans Z
      obtain ⟨a0,b0⟩:=coprimePair q r s p Q S D B ((dvd_pow_self q P.ne').trans DQ) P
      letI : Fact q.Prime:=⟨Q⟩
      exact False.elim ((not_lt_of_ge U) (oddCutoff q s r p B R S P a0 b0 DQ))
  exact ⟨@coprimePair,@gate⟩
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart4 :
    (∀ (q s p:ℕ)[Fact q.Prime](Q:3≤q)(S:1<s)(P:0<p)(EV:Even p)(QX:¬q∣s)(QY:¬q∣s-1)
       (Z:q^p∣s^p-(s-1)^p), p^2<s) := by
  classical
  let above (q x:ℕ):Prop:=4^q*x^(q*(q-1))<q^(x*(q-1))
  letI (q x:ℕ):Decidable (above q x):=by unfold above;infer_instance
  obtain ⟨size,growth,mono⟩ := @arithPart1
  obtain ⟨large,small,oddCutoff⟩ := @arithPart2
  obtain ⟨coprimePair,gate⟩ := @arithPart3
  let WeightedTarget : Prop :=
    ∀ l a m r s : ℕ, 0 < l → 2 ≤ a → 5 ≤ m →
      (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1)+1 →
      (a*m+a+2)/(2*a+1) ≤ s+1 → s ≤ (a*m+a+2)/(2*a+1)+1 → r < s →
      (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
        (∑ i ∈ range (s+1), (s.choose i*a^i)^l) [MOD a^(l*(r+1))] →
      x m l a r = x m l a s →
      ∃ t : ℕ, (a*m+a+2)/(2*a+1) ≤ t+1 ∧ t ≤ (a*m+a+2)/(2*a+1)+1 ∧ x m l a r < x m l a t
  let LowerPower : Prop :=
    ∀ l a m r s : ℕ, 0 < l → 2 ≤ a → 5 ≤ m →
      (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1)+1 →
      (a*m+a+2)/(2*a+1) ≤ s+1 → s ≤ (a*m+a+2)/(2*a+1)+1 → r < s → 2*l<s →
      (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
        (∑ i ∈ range (s+1), (s.choose i*a^i)^l) [MOD a^(l*(r+1))] →
      x m l a r = x m l a s →
      ∃ t : ℕ, (a*m+a+2)/(2*a+1) ≤ t+1 ∧ t ≤ (a*m+a+2)/(2*a+1)+1 ∧ x m l a r < x m l a t
  have remaining (low:LowerPower):WeightedTarget:=by
    intro p a m r s P A M r0 r1 s0 s1 rs H tie
    by_cases L:2*p<s
    · exact low p a m r s P A M r0 r1 s0 s1 rs L H tie
    let k:=(a*m+a+2)/(2*a+1)
    have K:2≤k:=by
      apply (Nat.le_div_iff_mul_le (by omega : 0<2*a+1)).mpr
      nlinarith only [Nat.mul_le_mul_left a M,A]
    change k≤r+1 at r0;change s≤k+1 at s1
    obtain ⟨S,R,AA,V⟩:=gate r s a p (by omega) rs (by omega) A P (by omega) H
    subst s;subst r;subst a
    change (2*m+2+2)/(2*2+1)≤1+1 at r0
    have MM:m=5:=by omega
    subst m
    rcases V with h|h <;> subst p <;> norm_num [OMA.S_arxiv_2604_14639.x, Finset.sum_range_succ, Nat.choose, Nat.choose_succ_succ] at tie
  have bernNat (x n:ℕ):x^(n+1)+(n+1)*x^n≤(x+1)^(n+1):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have H:=Nat.mul_le_mul_right (x+1) ih
      rw [pow_succ (x+1) (n+1),pow_succ x (n+1)]
      calc x^(n+1)*x+(n+1+1)*x^(n+1)≤(x^(n+1)+(n+1)*x^n)*(x+1):=by rw [pow_succ x n];nlinarith only [Nat.zero_le ((n+1)*x^n)]
           _≤(x+1)^(n+1)*(x+1):=H
  have doublePow (p:ℕ)(P:0<p):2*p^p≤(p+1)^p:=by
    have E:p-1+1=p:=by omega
    have H:=bernNat p (p-1)
    have PP:p*p^(p-1)=p^p:=by rw [mul_comm,←pow_succ,E]
    rw [E,PP] at H;omega
  have evenFactor (q x y p k:ℕ)[Fact q.Prime](Q:3≤q)(QY:¬q∣y)(T:y<x)(P:0<k)(E:p=k*2)
     (Z:q^p∣x^p-y^p):q^p<2*x^k:=by
    let a:=x^k;let b:=y^k
    have LT:b<a:=Nat.pow_lt_pow_left T P.ne'
    have F:x^p-y^p=(a+b)*(a-b):=by rw [E,pow_mul,pow_mul,Nat.pow_two_sub_pow_two]
    rw [F] at Z
    have PR:q.Prime:=Fact.out
    by_cases L:q∣a+b
    · have R:¬q∣a-b:=by
        intro h;have j:=Nat.dvd_sub L h;rw [show (a+b)-(a-b)=2*b by omega] at j
        rcases PR.dvd_mul.mp j with z|z
        · exact Nat.not_dvd_of_pos_of_lt (by decide) Q z
        · exact QY (PR.dvd_of_dvd_pow z)
      have C:(q^p).Coprime (a-b):=(PR.coprime_iff_not_dvd.mpr R).pow_left p
      have H:=Nat.le_of_dvd (show 0<a+b by omega) (C.dvd_of_dvd_mul_right Z)
      change q^p<2*a;omega
    · have C:(q^p).Coprime (a+b):=(PR.coprime_iff_not_dvd.mpr L).pow_left p
      have H:=Nat.le_of_dvd (show 0<a-b by omega) (C.dvd_of_dvd_mul_left Z)
      change q^p<2*a;omega
  have evenPrimeSmall (q x y p:ℕ)[Fact q.Prime](Q:3≤q)(QY:¬q∣y)(T:y<x)(P:0<p)(EV:Even p)(SX:x≤p^2)
     (Z:q^p∣x^p-y^p):q<p:=by
    obtain ⟨k,E⟩:=EV
    have H:=evenFactor q x y p k Q QY T (by omega) (by omega) Z
    have B:=Nat.pow_le_pow_left SX k
    rw [←pow_mul,show 2*k=p by omega] at B
    have M:=doublePow p P
    have qle:q≤p:=by by_contra! h;have K:=Nat.pow_le_pow_left h p;nlinarith only [K,M,H,B]
    have O:Odd q:=(show q.Prime from Fact.out).odd_of_ne_two (by omega)
    obtain ⟨t,W⟩:=O;omega
  let sqTest (q p x:ℕ):Bool:=decide (q<p → 1<x → 2∣p → ¬ q^p∣x^p-(x-1)^p)
  let sqQ (q:ℕ):Bool:=(List.range 15).all fun p=>(List.range (p^2+1)).all fun x=>sqTest q p x
  have sqSeeds :sqQ 3=true ∧ sqQ 5=true ∧ sqQ 7=true ∧ sqQ 11=true ∧ sqQ 13=true:=by decide
  have adjacentSquare (q s p:ℕ)[Fact q.Prime](Q:3≤q)(S:1<s)(P:0<p)(EV:Even p)(QX:¬q∣s)(QY:¬q∣s-1)
     (Z:q^p∣s^p-(s-1)^p):p^2<s:=by
    by_contra! h
    have PR:q.Prime:=Fact.out
    have T:=evenPrimeSmall q s (s-1) p Q QY (by omega) P EV h Z
    by_cases L:15≤p
    · have V:=large q p PR Q L T
      unfold above at V
      have O:=PR.odd_of_ne_two (show q≠2 by omega)
      have H:=size q s (s-1) p Q O (by omega) (by omega) P QX QY Z
      have H2:=Nat.pow_le_pow_left h (q*((q-1)/2))
      have Id:2*(q*((q-1)/2))=q*(q-1):=by
        calc 2*(q*((q-1)/2))=q*(((q-1)/2)*2):=by ring
             _=q*(q-1):=by congr 1;obtain ⟨v,V⟩:=O;omega
      rw [←pow_mul,Id] at H2
      have W:=Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤4) q) H2
      omega
    · have b:q≤13:=by omega
      have D:q=3∨q=5∨q=7∨q=11∨q=13:=by interval_cases q <;> first | decide | norm_num at PR
      obtain ⟨a,b,c,d,e⟩:=sqSeeds
      have K:sqQ q=true:=by
        rcases D with h|h|h|h|h
        · exact h.symm ▸ a
        · exact h.symm ▸ b
        · exact h.symm ▸ c
        · exact h.symm ▸ d
        · exact h.symm ▸ e
      have A:=List.all_eq_true.mp (List.all_eq_true.mp K p (List.mem_range.mpr (by omega))) s (List.mem_range.mpr (by omega))
      exact of_decide_eq_true A T S EV.two_dvd Z
  exact @adjacentSquare
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem arithPart5 :
    let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
    let WeightedTarget : Prop :=
      ∀ l a m r s : ℕ, 0 < l → 2 ≤ a → 5 ≤ m →
        (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1)+1 →
        (a*m+a+2)/(2*a+1) ≤ s+1 → s ≤ (a*m+a+2)/(2*a+1)+1 → r < s →
        (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
          (∑ i ∈ range (s+1), (s.choose i*a^i)^l) [MOD a^(l*(r+1))] →
        x m l a r = x m l a s →
        ∃ t : ℕ, (a*m+a+2)/(2*a+1) ≤ t+1 ∧ t ≤ (a*m+a+2)/(2*a+1)+1 ∧ x m l a r < x m l a t
    let middle (a m:ℕ):ℕ:=(a*m+a+2)/(2*a+1)
    let LowPair (p a m r:ℕ):Prop :=
      0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
       2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
       (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
       ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
    (∀ (unim:∀m p a:ℕ,0 < m→0<p→0<a→Unimodal (x m p a) m)
       (digits:∀m p a r:ℕ,0<p→0<a→x m p a r=x m p a (r+1)→denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))])
       (oddP:∀p a m r:ℕ,Odd p→3≤p→LowPair p a m r→x m p a r≠x m p a (r+1))
       (evenP:∀p a m r:ℕ,Even p→p^2<r+1→LowPair p a m r→x m p a r≠x m p a (r+1)), WeightedTarget) := by
  classical
  let denom (n a p:ℕ):ℕ:= ∑ j ∈ range (n+1),(n.choose j * a^j)^p
  let WeightedTarget : Prop :=
    ∀ l a m r s : ℕ, 0 < l → 2 ≤ a → 5 ≤ m →
      (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1)+1 →
      (a*m+a+2)/(2*a+1) ≤ s+1 → s ≤ (a*m+a+2)/(2*a+1)+1 → r < s →
      (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
        (∑ i ∈ range (s+1), (s.choose i*a^i)^l) [MOD a^(l*(r+1))] →
      x m l a r = x m l a s →
      ∃ t : ℕ, (a*m+a+2)/(2*a+1) ≤ t+1 ∧ t ≤ (a*m+a+2)/(2*a+1)+1 ∧ x m l a r < x m l a t
  obtain ⟨firstDigit,secondDigit,expDominates,twoOddBound,stripOddPow,gpDigits,twoCubicDigits,allPrimeDigit⟩ := @arithPart0
  obtain ⟨large,small,oddCutoff⟩ := @arithPart2
  obtain ⟨coprimePair,gate⟩ := @arithPart3
  have adjacentSquare := @arithPart4
  let middle (a m:ℕ):ℕ:=(a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  have reduceAdjacent (unim:∀m p a:ℕ,0 < m→0<p→0<a→Unimodal (x m p a) m)
     (digits:∀m p a r:ℕ,0<p→0<a→x m p a r=x m p a (r+1)→denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))])
     (oddP:∀p a m r:ℕ,Odd p→3≤p→LowPair p a m r→x m p a r≠x m p a (r+1))
     (evenP:∀p a m r:ℕ,Even p→p^2<r+1→LowPair p a m r→x m p a r≠x m p a (r+1)):
      WeightedTarget:=by
    intro p a m r s P A M r0 r1 s0 s1 rs _ tie
    let k:=middle a m
    change k≤r+1 at r0;change r≤k+1 at r1;change s≤k+1 at s1
    have K:2≤k:=by
      apply (Nat.le_div_iff_mul_le (by omega : 0<2*a+1)).mpr
      nlinarith only [Nat.mul_le_mul_left a M,A]
    have KM:k < m:=by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*a+1)).mpr
      nlinarith only [M,A,Nat.mul_le_mul_left a M]
    by_contra no
    have peak(t:ℕ)(L:k≤t+1)(U:t≤k+1):x m p a t≤x m p a r:=le_of_not_gt (fun z=>no ⟨t,L,U,z⟩)
    have link:x m p a r=x m p a (r+1):=by
      by_cases adj:s=r+1
      · simpa only [adj] using tie
      have far:s=r+2:=by omega
      obtain ⟨j,J,up,down⟩:=unim m p a (by omega) P (by omega)
      apply le_antisymm _ (peak _ (by omega) (by omega))
      by_cases b:r<j
      · exact up r b
      · rw [tie,far];exact down (r+1) (by omega) (by omega)
    have H:=digits m p a r P (by omega) link
    have Z:=firstDigit r (r+1) a p (by omega) (by omega) (by omega) H
    have evenZ:¬2∣(r+1)^p-r^p:=by
      have modp (v:ℕ):v^p%2=v%2:=by
        rw [Nat.pow_mod];rcases (show v%2=0 ∨ v%2=1 by omega) with f|f <;> rw [f] <;> simp [zero_pow,P.ne']
      intro d
      have EQ: r^p ≡ (r+1)^p [MOD 2]:=(Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r≤r+1) _)).mpr d
      change r^p%2=(r+1)^p%2 at EQ;rw [modp,modp] at EQ;omega
    have Ea:¬2∣a:=fun h=>evenZ (h.trans ((dvd_pow_self a P.ne').trans Z))
    have aOdd:Odd a:=Nat.odd_iff.mpr (by omega)
    have hi:a<r+1:=by
      by_contra! h
      have L:=Nat.pow_le_pow_left h p
      have V:=Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega : r<r+1) P.ne')) Z
      have J:0<r^p:=pow_pos (by omega) _
      omega
    let q:=a.minFac
    have Q:q.Prime:=Nat.minFac_prime (by omega)
    have QD:q∣a:=Nat.minFac_dvd _
    have B:3≤q:=by
      have U:=Q.two_le;have N:q≠2:=fun e=>Ea (e ▸ QD);omega
    letI : Fact q.Prime:=⟨Q⟩
    have DQ:q^p∣(r+1)^p-r^p:=(pow_dvd_pow_of_dvd QD p).trans Z
    obtain ⟨X,Y⟩:=coprimePair q r (r+1) p Q (by omega) (by omega) B ((dvd_pow_self q P.ne').trans DQ) P
    have cutoff:=oddCutoff q (r+1) r p B (by omega) (by omega) P X Y DQ
    have low:LowPair p a m r:=⟨P,by omega,aOdd,M,by omega,by omega,r0,by omega,cutoff,Z,H,peak⟩
    rcases Nat.even_or_odd p with ev|op
    · have sh:=adjacentSquare q (r+1) p B (by omega) P ev X (by simpa using Y) (by simpa using DQ)
      exact evenP p a m r ev sh low link
    · have np:p≠1:=by intro e;rw [e,pow_one,pow_one,pow_one] at Z;simp at Z;omega
      exact oddP p a m r op (by have u:=Nat.odd_iff.mp op;omega) low link
  exact @reduceAdjacent
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem part7 :
    let term (m l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
      ((m.choose i : ℝ) * a ^ i) ^ l
    let numerator (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
      ∑ i ∈ Finset.range (r + 1), term m l a i
    let denominator (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
      numerator r l a r
    let ratio (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
      numerator m l a r / denominator l a r
    let UnimodalThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
      ∃ j : ℕ, j ≤ m ∧
        (∀ r : ℕ, r < j → f r ≤ f (r + 1)) ∧
        (∀ r : ℕ, j ≤ r → r < m → f (r + 1) ≤ f r)
    let ConjectureA : Prop :=
      ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
        UnimodalThrough (ratio m l a) m
    (ConjectureA) := by
  classical
  let raw (n:ℕ) (a:ℝ) (i:ℕ):ℝ:=(n.choose i:ℝ)*a^i
  let total (n:ℕ) (a p:ℝ):ℝ:=∑i∈range (n+1),(raw n a i)^p
  have raw_nonneg (n i:ℕ) (a:ℝ) (A:0≤a):0≤raw n a i:=by unfold raw;positivity
  have total_pos (n:ℕ) (a p:ℝ) (A:0≤a):0<total n a p:=by
    have E: (raw n a 0)^p≤total n a p:=Finset.single_le_sum
      (f:=fun i=>(raw n a i)^p) (fun i _=>Real.rpow_nonneg (raw_nonneg n i a A) p) (by simp : 0 ∈ range (n+1))
    have Z:raw n a 0=1:= by simp [raw]
    rw [Z,Real.one_rpow] at E
    exact zero_lt_one.trans_le E
  have raw_down (n i:ℕ) (a:ℝ) (N:0<n) (I:i≤n) :
      ((n:ℝ)-i)*raw n a i=n*raw (n-1) a i:=by
    have Q:=congrArg (fun z:ℕ=>(z:ℝ)) (Nat.choose_mul_succ_eq (n-1) i)
    rw [show n-1+1=n by omega] at Q
    push_cast [Nat.cast_sub I] at Q
    dsimp [raw]
    linear_combination -(a^i)*Q
  have raw_up (n i:ℕ) (a:ℝ) (N:0<n) :
      ((i:ℝ)+1)*raw n a (i+1)=n*a*raw (n-1) a i:=by
    have Q:=congrArg (fun z:ℕ=>(z:ℝ)) (Nat.add_one_mul_choose_eq (n-1) i)
    rw [show n-1+1=n by omega] at Q
    push_cast at Q
    dsimp [raw]
    rw [pow_succ]
    linear_combination -(a^i*a)*Q
  have raw_pascal (n i:ℕ) (a:ℝ) :
      raw (n+1) a (i+1)=raw n a (i+1)+a*raw n a i:=by
    simp only [raw,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring
  let prefSum (m i:ℕ) (a p:ℝ):ℝ:=∑j∈range (i+1),(raw m a j)^p
  have adjacent (m i:ℕ) (a:ℝ) :
      ((i:ℝ)+1)*raw m a (i+1)=(a*((m-i:ℕ):ℝ))*raw m a i:=by
    have B:=congrArg (fun z:ℕ=>(z:ℝ)) (Nat.choose_succ_right_eq m i)
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at B
    dsimp [raw];rw [pow_succ]
    linear_combination (a^i*a)*B
  have raw_prefix_bound (m i j:ℕ) (a:ℝ) (A:0≤a) (ji:j ≤ i) :
      a*((m-(i+1):ℕ):ℝ)/((i:ℝ)+1)*raw m a j≤raw m a (j+1):=by
    have z:0<(i:ℝ)+1:=by positivity
    have z2:(j:ℝ)+1≤(i:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ ji
    have b:((m-(i+1):ℕ):ℝ)≤((m-j:ℕ):ℝ):=by exact_mod_cast (show m-(i+1) ≤ m-j by omega)
    rw [div_mul_eq_mul_div,div_le_iff₀ z]
    calc _≤(a*((m-j:ℕ):ℝ))*raw m a j:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b A) (raw_nonneg m j a A)
      _=((j:ℝ)+1)*raw m a (j+1):=(adjacent m j a).symm
      _≤_:=by simpa only [mul_comm] using mul_le_mul_of_nonneg_right z2 (raw_nonneg m (j+1) a A)
  have prefix_push (m i:ℕ) (a p:ℝ) (A:0≤a) (P:0<p):
      (a*((m-(i+1):ℕ):ℝ)/((i:ℝ)+1))^p*prefSum m i a p<prefSum m (i+1) a p:=by
    let c:=a*((m-(i+1):ℕ):ℝ)/((i:ℝ)+1)
    have c0:0≤c:=by dsimp [c];positivity
    have K(j:ℕ)(hj:j∈range (i+1)):c^p*(raw m a j)^p≤(raw m a (j+1))^p:=by
      rw [←Real.mul_rpow c0 (raw_nonneg m j a A)]
      exact Real.rpow_le_rpow (mul_nonneg c0 (raw_nonneg m j a A))
        (raw_prefix_bound m i j a A (by have:=Finset.mem_range.mp hj;omega)) P.le
    have S:=Finset.sum_le_sum (s:=range (i+1)) K
    rw [←Finset.mul_sum] at S
    have z:raw m a 0=1:=by simp [raw]
    change c^p*(∑j∈range (i+1),(raw m a j)^p)<∑j∈range (i+1+1),(raw m a j)^p
    have End:=Finset.sum_range_succ' (fun j=>(raw m a j)^p) (i+1)
    rw [End,z,Real.one_rpow]
    linarith
  have pref_pos (m i:ℕ) (a p:ℝ) (A:0≤a):0<prefSum m i a p:=by
    have E:(raw m a 0)^p≤prefSum m i a p:=Finset.single_le_sum (f:=fun j=>(raw m a j)^p)
      (fun j _=>Real.rpow_nonneg (raw_nonneg m j a A) p) (by simp : 0 ∈ range (i+1))
    have Z:raw m a 0=1:=by simp [raw]
    rw [Z,Real.one_rpow] at E
    exact zero_lt_one.trans_le E
  let numerStep (m i:ℕ) (a p:ℝ):ℝ:=(((i+1:ℕ):ℝ)*(raw m a (i+1)))^p/prefSum m i a p
  have numerStep_strict (m i:ℕ) (a p:ℝ) (A:0<a) (P:0<p) (I:i+1 < m):
      numerStep m (i+1) a p<numerStep m i a p := by
    let c:=a*((m-(i+1):ℕ):ℝ)/((i:ℝ)+1)
    have c0:0≤c:=by dsimp [c];positivity
    have T: (((i+1+1:ℕ):ℝ))*raw m a (i+1+1)=c*(((i+1:ℕ):ℝ)*raw m a (i+1)):=by
      rw [Nat.cast_add_one (i+1),adjacent m (i+1) a]
      dsimp [c];push_cast;field_simp
    have U:0<raw m a (i+1):=by
      dsimp [raw];exact mul_pos (by exact_mod_cast Nat.choose_pos I.le) (pow_pos A _)
    have F:=prefix_push m i a p A.le P
    change c^p*prefSum m i a p<prefSum m (i+1) a p at F
    have z:0<(((i+1:ℕ):ℝ))*raw m a (i+1):=mul_pos (by positivity) U
    dsimp only [numerStep];rw [T,Real.mul_rpow c0 z.le]
    apply (div_lt_div_iff₀ (pref_pos m (i+1) a p A.le) (pref_pos m i a p A.le)).mpr
    calc _=((((i+1:ℕ):ℝ))*raw m a (i+1))^p*(c^p*prefSum m i a p):=by ring
      _< _:=mul_lt_mul_of_pos_left F (Real.rpow_pos_of_pos z p)
  have tiltCov (s:Finset ℕ) (w t g:ℕ→ℝ) (W:∀i∈s,0≤w i)
      (H:∀i∈s,∀j∈s,(t i-t j)*(g i-g j)≤0) :
      (∑i∈s,w i*t i*g i)*(∑i∈s,w i)≤(∑i∈s,w i*t i)*(∑i∈s,w i*g i) := by
    have bound : ∑i∈s,∑j∈s,w i*w j*((t i-t j)*(g i-g j)) ≤ 0 := by
      apply sum_nonpos;intro i hi
      apply sum_nonpos;intro j hj
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (W _ hi) (W _ hj)) (H _ hi _ hj)
    have terms (i j:ℕ) : w i*w j*((t i-t j)*(g i-g j))=
          (w i*t i*g i)*w j-(w i*t i)*(w j*g j)-(w i*g i)*(w j*t j)+w i*(w j*t j*g j) := by ring
    simp_rw [terms,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at bound
    linarith
  have tiltMonotone (s:Finset ℕ) (w t g:ℕ→ℝ) (W:∀i∈s,0≤w i)
      (T:Monotone t) (G:Antitone g) :
      (∑i∈s,w i*t i*g i)*(∑i∈s,w i)≤(∑i∈s,w i*t i)*(∑i∈s,w i*g i) := by
    apply tiltCov s w t g W
    intro i _ j _
    rcases le_total i j with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (T h)) (sub_nonneg.mpr (G h))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (T h)) (sub_nonpos.mpr (G h))
  have varianceLink (I:Finset ℕ) (w u v F:ℕ→ℝ) (s:ℝ)
    (W:∀i∈I,0≤w i) (U:∀i∈I,u i=w i*(1-F i))
    (L:∀i∈I,s*(u i-v i)≤u i*F i):
      s*((∑i∈I,u i)-(∑i∈I,v i))*(∑i∈I,w i)≤(∑i∈I,u i)*((∑i∈I,w i)-(∑i∈I,u i)):=by
    have E:=tiltCov I w (fun i=>1-F i) F W
      (by intro i _ j _;nlinarith only [sq_nonneg (F i-F j)])
    have T: (∑i∈I,w i*(1-F i))=(∑i∈I,u i):=sum_congr rfl (fun i hi=>(U i hi).symm)
    have V: (∑i∈I,w i*(1-F i)*F i)=(∑i∈I,u i*F i):=sum_congr rfl (fun i hi=>by rw [U i hi])
    have Z: (∑i∈I,w i*F i)=(∑i∈I,w i)-(∑i∈I,u i):=by
      rw [←sum_sub_distrib];apply sum_congr rfl;intro i hi;rw [U i hi];ring
    change (∑i∈I,w i*(1-F i)*F i)*(∑i∈I,w i)≤(∑i∈I,w i*(1-F i))*(∑i∈I,w i*F i) at E
    rw [V,T,Z] at E
    have B:=sum_le_sum (s:=I) L
    rw [←mul_sum,sum_sub_distrib] at B
    exact (mul_le_mul_of_nonneg_right B (sum_nonneg W)).trans E
  have chord (p s x:ℝ) (P:1≤p) (S:0 ≤ s) (S1:s≤1) (X:x≤1):
      s*(1-(1-x)^p)≤1-(1-s*x)^p := by
    have H:=(convexOn_rpow P).2 (sub_nonneg.mpr X) (show (0:ℝ)≤1 by norm_num) S
      (sub_nonneg.mpr S1) (by ring : s+(1-s)=1)
    change (s*(1-x)+(1-s)*1)^p ≤ s*(1-x)^p+(1-s)*1^p at H
    rw [show s*(1-x)+(1-s)*1=1-s*x by ring,Real.one_rpow] at H
    linarith
  let mass (n:ℕ) (a p:ℝ) (i:ℕ):ℝ:=(raw n a i)^p
  let fracLoss (n i:ℕ) (p:ℝ):ℝ:=1-(1-(i:ℝ)/n)^p
  have padded (r t:ℕ) (a p:ℝ) (H:r≤t) (P:0<p):
      (∑i∈range (t+1),mass r a p i)=total r a p:=by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ H))
    intro i _ hi
    have B:r < i :=by simpa using hi
    simp [mass,raw,Nat.choose_eq_zero_of_lt B,Real.zero_rpow P.ne']
  have thin (r i:ℕ) (a p:ℝ) (A:0≤a) (I:i≤r+1):
      mass r a p i=mass (r+1) a p i*(1-fracLoss (r+1) i p) :=by
    have nz:0<((r+1:ℕ):ℝ):=by positivity
    have K:=raw_down (r+1) i a (by omega) I
    rw [Nat.add_sub_cancel] at K
    have L:raw r a i=raw (r+1) a i*(1-(i:ℝ)/((r+1:ℕ):ℝ)):=by
      field_simp [nz.ne'];nlinarith only [K]
    have ix:(i:ℝ)≤((r+1:ℕ):ℝ):=by exact_mod_cast I
    have W:0≤1-(i:ℝ)/((r+1:ℕ):ℝ):=sub_nonneg.mpr ((div_le_one nz).mpr ix)
    dsimp only [mass,fracLoss];rw [L,Real.mul_rpow (raw_nonneg (r+1) i a A) W];ring
  have thinTuran (r:ℕ) (a p:ℝ) (A:0≤a) (P:1≤p):
      let s:=((r+1:ℕ):ℝ)/((r+2:ℕ):ℝ)
      s*(total (r+1) a p-total r a p)*total (r+2) a p≤total (r+1) a p*(total (r+2) a p-total (r+1) a p):=by
    let s:=((r+1:ℕ):ℝ)/((r+2:ℕ):ℝ)
    let F:=fun i=>fracLoss (r+2) i p
    have p0:0<p:=by linarith
    have z1:0<((r+1:ℕ):ℝ):=by positivity
    have z2:0<((r+2:ℕ):ℝ):=by positivity
    have s0:0 ≤ s:=by dsimp [s];positivity
    have s1:s≤1:=by dsimp [s];apply (div_le_one z2).mpr;exact_mod_cast (show r+1≤r+2 by omega)
    have L (i:ℕ) (hi:i ∈ range (r+2+1)) :
        s*(mass (r+1) a p i-mass r a p i) ≤ mass (r+1) a p i*F i:=by
      by_cases h : i≤r+1
      · have hthin:=thin r i a p A h
        have X: (i:ℝ)/((r+1:ℕ):ℝ)≤1:=(div_le_one z1).mpr (by exact_mod_cast h)
        have C:=chord p s ((i:ℝ)/((r+1:ℕ):ℝ)) P s0 s1 X
        have E:s*((i:ℝ)/((r+1:ℕ):ℝ))=(i:ℝ)/((r+2:ℕ):ℝ):=by dsimp only [s];field_simp [z1.ne',z2.ne']
        rw [E] at C
        change s*fracLoss (r+1) i p≤F i at C
        have W:=mul_le_mul_of_nonneg_left C (Real.rpow_nonneg (raw_nonneg (r+1) i a A) p)
        change mass (r+1) a p i*(s*fracLoss (r+1) i p) ≤ mass (r+1) a p i*F i at W
        rw [hthin];nlinarith only [W]
      · have hi1:r+1 < i :=by omega
        have hi0:r < i :=by omega
        simp [mass,raw,Nat.choose_eq_zero_of_lt hi1,Nat.choose_eq_zero_of_lt hi0,Real.zero_rpow p0.ne']
    have T:=varianceLink (range (r+2+1)) (mass (r+2) a p) (mass (r+1) a p) (mass r a p) F s
      (fun i _=>Real.rpow_nonneg (raw_nonneg (r+2) i a A) p)
      (fun i hi=>thin (r+1) i a p A (by have :=Finset.mem_range.mp hi;omega)) L
    rw [padded (r+1) (r+2) a p (by omega) p0,padded r (r+2) a p (by omega) p0,
      padded (r+2) (r+2) a p le_rfl p0] at T
    exact T
  have convexPair (x y w p:ℝ) (X:0≤x) (Y:0≤y) (W:0≤w) (P:1≤p) :
      (1+w)*(x+w*y)^p≤(1+w)^p*(x^p+w*y^p):=by
    have pos:0<1+w:=by linarith
    have L:(1/(1+w))*x+(w/(1+w))*y=(x+w*y)/(1+w):=by ring
    have Q:=(convexOn_rpow P).2 X Y (show 0≤1/(1+w) by positivity) (div_nonneg W pos.le)
      (show 1/(1+w)+w/(1+w)=1 by rw [←add_div,div_self pos.ne'])
    change ((1/(1+w))*x+(w/(1+w))*y)^p≤(1/(1+w))*x^p+(w/(1+w))*y^p at Q
    rw [L,Real.div_rpow (by positivity) pos.le] at Q
    have d:0<(1+w)^p:=Real.rpow_pos_of_pos pos p
    apply (le_div_iff₀' pos).mp
    calc (x+w*y)^p ≤ (1/(1+w)*x^p+w/(1+w)*y^p)*(1+w)^p := (div_le_iff₀ d).1 Q
      _ = _ := by ring
  have upper (r:ℕ) (a p:ℝ) (A:0≤a) (P:1≤p) :
      total (r+1) a p≤(1+a)^p*total r a p := by
    let v:=raw r a
    let u:=raw (r+1) a
    have E (i:ℕ) : (1+a)*u (i+1)^p≤(1+a)^p*(v (i+1)^p+a*v i^p) :=by
      dsimp only [v,u];rw [raw_pascal];apply convexPair _ _ _ _ (raw_nonneg r (i+1) a A) (raw_nonneg r i a A) A P
    have Z: 1+a≤(1+a)^p := by
      calc 1+a=(1+a)^(1:ℝ):=(Real.rpow_one _).symm
        _≤_:=Real.rpow_le_rpow_of_exponent_le (by linarith) P
    have v0:v 0=1:=by simp [v,raw]
    have u0:u 0=1:=by simp [u,raw]
    have ve:v (r+1)=0:=by simp [v,raw,Nat.choose_eq_zero_of_lt (by omega : r<r+1)]
    have he:∑i∈range (r+1),v (i+1)^p=total r a p-1 :=by
      have H:=Finset.sum_range_succ' (fun i=>v i^p) (r+1)
      rw [Finset.sum_range_succ,ve,Real.zero_rpow (by linarith : p≠0),v0,Real.one_rpow] at H
      change _= (∑i∈range (r+1),v i^p)-1;linarith
    have h:=Finset.sum_le_sum (s:=range (r+1)) (fun i _=>E i)
    rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,he] at h
    have h0:total (r+1) a p=(∑i∈range (r+1),u (i+1)^p)+1:=by
      change (∑i∈range (r+1+1),u i^p)=_;rw [Finset.sum_range_succ',u0,Real.one_rpow]
    change _≤(1+a)^p*((total r a p-1)+a*total r a p) at h
    rw [h0]
    have pos:0<1+a:=by linarith
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [h,Z]
  have deletion (n:ℕ) (w p:ℝ) (N:0<n) (W:0≤w) (P:1≤p) :
      let g:ℝ:=(1+w)*n/(n+1)
      g^p*((n:ℝ)+1)*total (n-1) w p ≤ n*total n w p := by
    let g:ℝ:=(1+w)*n/(n+1)
    let a (i:ℕ):ℝ:=n-(i:ℝ)
    let b (i:ℕ):ℝ:=(i:ℝ)+1
    let u:=raw (n-1) w
    let v:=raw n w
    have P0:0<(n:ℝ)+1:=by positivity
    have G0:0≤g:=by dsimp [g];positivity
    have K (i:ℕ) (I:i∈range n):
        g^p*((n:ℝ)+1)*u i^p ≤ a i*v i^p+b i*v (i+1)^p := by
      have H:i<n:=Finset.mem_range.mp I
      have ab:a i+b i=(n:ℝ)+1:=by dsimp [a,b];ring
      have A:0≤a i:=sub_nonneg.mpr (by exact_mod_cast H.le)
      have B:0≤b i:=by dsimp [b];positivity
      have E1:a i*v i=n*u i:=raw_down n i w N H.le
      have E2:b i*v (i+1)=n*w*u i:=raw_up n i w N
      have L: (a i/((n:ℝ)+1))*v i+(b i/((n:ℝ)+1))*v (i+1)=g*u i:=by
        dsimp [g];field_simp;nlinarith only [E1,E2]
      have Kt:=(convexOn_rpow P).2 (raw_nonneg n i w W) (raw_nonneg n (i+1) w W)
        (div_nonneg A P0.le) (div_nonneg B P0.le) (by rw [←add_div,ab,div_self P0.ne'])
      change ((a i/((n:ℝ)+1))*v i+(b i/((n:ℝ)+1))*v (i+1))^p≤
        (a i/((n:ℝ)+1))*(v i)^p+(b i/((n:ℝ)+1))*(v (i+1))^p at Kt
      rw [L,Real.mul_rpow G0 (raw_nonneg (n-1) i w W)] at Kt
      field_simp at Kt;linarith
    have J:(∑i∈range n,a i*v i^p)+(∑i∈range n,b i*v (i+1)^p)=(n:ℝ)*∑i∈range (n+1),v i^p := by
      have L:=Finset.sum_range_succ' (fun i:ℕ=>(i:ℝ)*v i^p) n
      have R:=Finset.sum_range_succ (fun i:ℕ=>(i:ℝ)*v i^p) n
      rw [L] at R;simp [b] at R
      dsimp [a,b];simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
      rw [Finset.sum_range_succ];nlinarith only [R]
    have F:=Finset.sum_le_sum (s:=range n) K
    rw [←Finset.mul_sum,Finset.sum_add_distrib,J] at F
    simpa only [total,Nat.sub_add_cancel N] using F
  have splitPower (x p:ℝ) (X:0<x): x^(p-1)*x=x^p:=by
    calc _=x^(p-1)*x^(1:ℝ):=by rw [Real.rpow_one]
      _=x^(p-1+1):=(Real.rpow_add X _ _).symm
      _=x^p:=by rw [sub_add_cancel]
  have lower (n:ℕ) (a p:ℝ) (N:0<n) (A:0≤a) (P:1≤p):
      (1+a)^p*((n:ℝ)/(n+1))^(p-1)*total (n-1) a p≤total n a p:=by
    let t:ℝ:=(n:ℝ)/(n+1)
    have nz:0<(n:ℝ):=by exact_mod_cast N
    have t0:0<t:=by dsimp [t];positivity
    have T:t*((n:ℝ)+1)=n:=by dsimp [t];field_simp
    have K:=deletion n a p N A P
    change (((1+a)*(n:ℝ)/(n+1))^p)*((n:ℝ)+1)*total (n-1) a p≤n*total n a p at K
    rw [show (1+a)*(n:ℝ)/(n+1)=(1+a)*t by dsimp [t];ring,
        Real.mul_rpow (by linarith : 0≤1+a) t0.le,←splitPower t p t0] at K
    apply (mul_le_mul_iff_right₀ nz).mp
    change (n:ℝ)*((1+a)^p*t^(p-1)*total (n-1) a p)≤_
    calc _=(1+a)^p*(t^(p-1)*t)*((n:ℝ)+1)*total (n-1) a p:=by linear_combination -((1+a)^p*t^(p-1)*total (n-1) a p)*T
      _≤_:=K
  have total_step (r:ℕ) (a p:ℝ) (A:0≤a) (P:1≤p):total r a p≤total (r+1) a p:=by
    rw [←padded r (r+1) a p (by omega) (by linarith)]
    apply Finset.sum_le_sum;intro i hi
    have I:i≤r+1:=by have:=Finset.mem_range.mp hi;omega
    have rz:0<((r+1:ℕ):ℝ):=by positivity
    have X:0≤(i:ℝ)/((r+1:ℕ):ℝ):=by positivity
    have X1:(i:ℝ)/((r+1:ℕ):ℝ)≤1:=(div_le_one rz).mpr (by exact_mod_cast I)
    have F:(1-(i:ℝ)/((r+1:ℕ):ℝ))^p≤1:=Real.rpow_le_one (by linarith) (by linarith) (by linarith)
    change mass r a p i ≤ mass (r+1) a p i
    rw [thin r i a p A I]
    apply mul_le_of_le_one_right (Real.rpow_nonneg (raw_nonneg (r+1) i a A) p)
    dsimp [fracLoss];linarith
  have realStrong (r:ℕ) (a p:ℝ) (A:0≤a) (P:1≤p):
      let s:=((r+1:ℕ):ℝ)/((r+2:ℕ):ℝ)
      s^p*(total (r+1) a p/total r a p-1)≤total (r+2) a p/total (r+1) a p-1:=by
    let V:=total r a p;let X:=total (r+1) a p;let Y:=total (r+2) a p
    let s:=((r+1:ℕ):ℝ)/((r+2:ℕ):ℝ);let t:=((r+2:ℕ):ℝ)/(((r+2:ℕ):ℝ)+1)
    have v0:0<V:=total_pos _ _ _ A
    have x0:0<X:=total_pos _ _ _ A
    have y0:0<Y:=total_pos _ _ _ A
    have s0:0<s:=by dsimp [s];positivity
    have t0:0<t:=by dsimp [t];positivity
    have st:s≤t:=by dsimp [s,t];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr;push_cast;ring_nf;norm_num
    have ST:s^(p-1)≤t^(p-1):=Real.rpow_le_rpow s0.le st (by linarith)
    have hi:X/V≤(1+a)^p:=(div_le_iff₀ v0).mpr (upper r a p A P)
    have lo: (1+a)^p*t^(p-1)≤Y/X:=by
      apply (le_div_iff₀ x0).mpr
      have K:=lower (r+2) a p (by omega) A P
      rw [show r+2-1=r+1 by omega] at K
      exact K
    have R:s^(p-1)*(X/V)≤Y/X:=
      (mul_le_mul ST hi (div_nonneg x0.le v0.le) (Real.rpow_nonneg t0.le _)).trans ((mul_comm _ _).le.trans lo)
    have L:=thinTuran r a p A P
    change s*(X-V)*Y≤X*(Y-X) at L
    have Q:s*((X-V)/X)≤(Y-X)/Y:=by
      rw [←mul_div_assoc];apply (div_le_div_iff₀ x0 y0).mpr;simpa only [mul_comm X (Y-X)] using L
    have orig:V≤X:=total_step r a p A P
    have M:=mul_le_mul R Q (mul_nonneg s0.le (div_nonneg (sub_nonneg.mpr orig) x0.le)) (div_nonneg y0.le x0.le)
    change s^p*(X/V-1)≤Y/X-1
    calc _=(s^(p-1)*(X/V))*(s*((X-V)/X)):=by rw [←splitPower s p s0];field_simp [x0.ne',v0.ne'] <;> ring
      _≤(Y/X)*((Y-X)/Y):=M
      _=Y/X-1:=by field_simp [x0.ne',y0.ne'] <;> ring
  let denStep (i:ℕ) (a p:ℝ):ℝ:=((i+1:ℕ):ℝ)^p*(total (i+1) a p/total i a p-1)
  let score (m i:ℕ) (a p:ℝ):ℝ:=prefSum m i a p/total i a p
  have denStep_mono (i:ℕ) (a p:ℝ) (A:0≤a) (P:1≤p):denStep i a p≤denStep (i+1) a p:=by
    let k:ℝ:=((i+1:ℕ):ℝ);let l:ℝ:=((i+2:ℕ):ℝ)
    have k0:0<k:=by dsimp [k];positivity
    have l0:0<l:=by dsimp [l];positivity
    have g:=realStrong i a p A P
    change (k/l)^p*(total (i+1) a p/total i a p-1)≤total (i+2) a p/total (i+1) a p-1 at g
    rw [Real.div_rpow k0.le l0.le,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos l0 p)] at g
    exact g.trans_eq (mul_comm _ _)
  have jump (m i:ℕ) (a p:ℝ) (A:0≤a) :
      (score m (i+1) a p-score m i a p)*(total (i+1) a p*((i+1:ℕ):ℝ)^p)=
        prefSum m i a p*(numerStep m i a p-denStep i a p):=by
    have K:0<((i+1:ℕ):ℝ):=by positivity
    have N0:=pref_pos m i a p A
    have D:=total_pos i a p A
    have E:=total_pos (i+1) a p A
    have step:prefSum m (i+1) a p=prefSum m i a p+(raw m a (i+1))^p:=Finset.sum_range_succ _ _
    dsimp only [score,numerStep,denStep]
    rw [step,Real.mul_rpow K.le (raw_nonneg m (i+1) a A)]
    field_simp [N0.ne',D.ne',E.ne'];ring
  have jump_nonneg (m i:ℕ) (a p:ℝ) (A:0≤a) :
      score m i a p ≤ score m (i+1) a p ↔ denStep i a p≤numerStep m i a p:=by
    have J:=jump m i a p A
    have l:0<total (i+1) a p*((i+1:ℕ):ℝ)^p:=mul_pos (total_pos _ _ _ A) (Real.rpow_pos_of_pos (by positivity) p)
    have r:=pref_pos m i a p A
    constructor
    · intro h
      have B:=mul_nonneg (sub_nonneg.mpr h) l.le
      rw [J] at B
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left r).mp B)
    · intro h
      have B:=mul_nonneg r.le (sub_nonneg.mpr h)
      rw [←J] at B
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right l).mp B)
  have jump_pos (m i:ℕ) (a p:ℝ) (A:0≤a) :
      score m i a p<score m (i+1) a p ↔ denStep i a p<numerStep m i a p:=by
    have J:=jump m i a p A
    have l:0<total (i+1) a p*((i+1:ℕ):ℝ)^p:=mul_pos (total_pos _ _ _ A) (Real.rpow_pos_of_pos (by positivity) p)
    have r:=pref_pos m i a p A
    constructor
    · intro h
      have B:=mul_pos (sub_pos.mpr h) l
      rw [J] at B
      exact sub_pos.mp ((mul_pos_iff_of_pos_left r).mp B)
    · intro h
      have B:=mul_pos r (sub_pos.mpr h)
      rw [←J] at B
      exact sub_pos.mp ((mul_pos_iff_of_pos_right l).mp B)
  let margin (m i : ℕ) (a p : ℝ) : ℝ := numerStep m i a p - denStep i a p
  have margin_drop (m i j : ℕ) (a p : ℝ) (A : 0 < a) (P : 1 ≤ p)
      (I : i < j) (J : j < m) : margin m j a p < margin m i a p := by
    have one (k : ℕ) (h : k+1 < m) : margin m (k+1) a p < margin m k a p :=
      by
        have N := numerStep_strict m k a p A (by linarith) h
        have D := denStep_mono k a p A.le P
        dsimp only [margin]; linarith
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases E : i = k
      · subst k; exact one i J
      · have h : i < k := by omega
        exact (one k J).trans (ih h (by omega))

  have real_peak (m : ℕ) (a p : ℝ) (A : 0 < a) (P : 1 ≤ p) :
      ∃ k ≤ m, (∀ i < k, score m i a p < score m (i+1) a p) ∧
        (k < m → score m (k+1) a p ≤ score m k a p) ∧
        ∀ i, k < i → i < m → score m (i+1) a p < score m i a p := by
    classical
    let B (i : ℕ) := i = m ∨ margin m i a p ≤ 0
    have F : ∃ i, B i := ⟨m, Or.inl rfl⟩
    let k := Nat.find F
    have K : B k := Nat.find_spec F
    have M : k ≤ m := Nat.find_min' F (Or.inl rfl : B m)
    refine ⟨k,M,?_,?_,?_⟩
    · intro i hi
      have N : ¬B i := Nat.find_min F hi
      have D : 0 < margin m i a p := lt_of_not_ge (fun h => N (Or.inr h))
      exact (jump_pos m i a p A.le).mpr (sub_pos.mp D)
    · intro h
      have D : margin m k a p ≤ 0 := K.resolve_left (by omega)
      exact le_of_not_gt (fun z => (not_lt_of_ge D) (sub_pos.mpr ((jump_pos m k a p A.le).mp z)))
    · intro i L R
      have D : margin m k a p ≤ 0 := K.resolve_left (by omega)
      have N := (margin_drop m k i a p A P L R).trans_le D
      apply lt_of_not_ge
      intro h
      exact (not_le_of_gt N) (sub_nonneg.mpr ((jump_nonneg m i a p A.le).mp h))
  have shape_nat :
      let term (m l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
        ((m.choose i : ℝ) * a ^ i) ^ l
      let numerator (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
        ∑ i ∈ Finset.range (r + 1), term m l a i
      let denominator (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
        numerator r l a r
      let ratio (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
        numerator m l a r / denominator l a r
      let UnimodalThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
        ∃ j : ℕ, j ≤ m ∧
          (∀ r : ℕ, r < j → f r ≤ f (r + 1)) ∧
          (∀ r : ℕ, j ≤ r → r < m → f (r + 1) ≤ f r)
      let ConjectureA : Prop :=
        ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
          UnimodalThrough (ratio m l a) m
      (ConjectureA) := by
    dsimp only
    intro m l _ hl a ha
    have E := real_peak m a (l:ℝ) ha (by exact_mod_cast hl)
    obtain ⟨k,M,R,B,F⟩ := E
    refine ⟨k,M,?_,?_⟩
    · intro j J
      simpa only [score,prefSum,total,raw,Real.rpow_natCast] using (R j J).le
    · intro j J Y
      rcases J.eq_or_lt with E|N
      · subst j
        simpa only [score,prefSum,total,raw,Real.rpow_natCast] using B Y
      · simpa only [score,prefSum,total,raw,Real.rpow_natCast] using (F j N Y).le
  exact shape_nat
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem packedWindow :
    let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
    let FixedWindow (p : ℕ) : Prop :=
      ∀ a m r s : ℕ, 2 ≤ a → 5 ≤ m → middle a m ≤ r+1 → r ≤ middle a m+1 →
        middle a m ≤ s+1 → s ≤ middle a m+1 → r < s → x m p a r = x m p a s →
        ∃ t : ℕ, middle a m ≤ t+1 ∧ t ≤ middle a m+1 ∧ x m p a r < x m p a t
    FixedWindow 3 := by
  classical
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  let FixedWindow (p : ℕ) : Prop :=
    ∀ a m r s : ℕ, 2 ≤ a → 5 ≤ m → middle a m ≤ r+1 → r ≤ middle a m+1 →
      middle a m ≤ s+1 → s ≤ middle a m+1 → r < s → x m p a r = x m p a s →
      ∃ t : ℕ, middle a m ≤ t+1 ∧ t ≤ middle a m+1 ∧ x m p a r < x m p a t
  have unim (m p a : ℕ) (hm : 0 < m) (hp : 0<p) (ha : 0<a) : Unimodal (x m p a) m := by
    obtain ⟨k,K,U,D⟩ := part7 m p hm hp (a:ℝ) (by exact_mod_cast ha)
    exact ⟨k,K,U,D⟩
  obtain ⟨firstDigit,_,_,_,_,gpDigits,_,_⟩ := @arithPart0
  obtain ⟨_,_,oddCutoff⟩ := @arithPart2
  obtain ⟨coprimePair,_⟩ := @arithPart3
  change (∀ (r s a p:ℕ)(R:1≤r)(T:r ≤ s)(A:0<a)
      (H:denom r a p≡denom s a p [MOD a^(p*(r+1))]), a^p∣s^p-r^p) at firstDigit
  change (∀ (m l a r:ℕ)(hl:0<l)(ha:0<a)(hx:OMA.S_arxiv_2604_14639.x m l a r=OMA.S_arxiv_2604_14639.x m l a (r+1)), denom r a l ≡ denom (r+1) a l [MOD a^(l*(r+1))]) at gpDigits
  change (∀ (q x y p:ℕ)[Fact q.Prime](Q:3≤q)(Y:0<y)(T:y<x)(P:0<p)
      (qx:¬q∣x)(qy:¬q∣y)(Z:q^p∣x^p-y^p), 2*p<x) at oddCutoff
  change (∀ (q r s p:ℕ)(Q:q.Prime)(S:r<s)(D:s≤r+2)(B:3≤q)(Z:q∣s^p-r^p)(P:0<p), ¬q∣s ∧ ¬q∣r) at coprimePair
  have fixwindow (p : ℕ) (P : 0 < p)
      (exclude : ∀ a m r : ℕ, LowPair p a m r → x m p a r ≠ x m p a (r+1)) :
      FixedWindow p := by
    intro a m r s A M r0 r1 s0 s1 rs tie
    let k:=middle a m
    change k≤r+1 at r0;change r≤k+1 at r1;change s≤k+1 at s1
    have K:2≤k:=by
      apply (Nat.le_div_iff_mul_le (by omega : 0<2*a+1)).mpr
      nlinarith only [Nat.mul_le_mul_left a M,A]
    have KM:k < m:=by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*a+1)).mpr
      nlinarith only [M,A,Nat.mul_le_mul_left a M]
    by_contra no
    have peak(t:ℕ)(L:k≤t+1)(U:t≤k+1):x m p a t≤x m p a r:=le_of_not_gt (fun z=>no ⟨t,L,U,z⟩)
    have link:x m p a r=x m p a (r+1):=by
      by_cases adj:s=r+1
      · simpa only [adj] using tie
      have far:s=r+2:=by omega
      obtain ⟨j,J,up,down⟩:=unim m p a (by omega) P (by omega)
      apply le_antisymm _ (peak _ (by omega) (by omega))
      by_cases b:r<j
      · exact up r b
      · rw [tie,far];exact down (r+1) (by omega) (by omega)
    have H:=gpDigits m p a r P (by omega) link
    have Z:=firstDigit r (r+1) a p (by omega) (by omega) (by omega) H
    have evenZ:¬2∣(r+1)^p-r^p:=by
      have modp (v:ℕ):v^p%2=v%2:=by
        rw [Nat.pow_mod];rcases (show v%2=0 ∨ v%2=1 by omega) with f|f <;> rw [f] <;> simp [zero_pow,P.ne']
      intro d
      have EQ: r^p ≡ (r+1)^p [MOD 2]:=(Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r≤r+1) _)).mpr d
      change r^p%2=(r+1)^p%2 at EQ;rw [modp,modp] at EQ;omega
    have Ea:¬2∣a:=fun h=>evenZ (h.trans ((dvd_pow_self a P.ne').trans Z))
    have aOdd:Odd a:=Nat.odd_iff.mpr (by omega)
    have hi:a<r+1:=by
      by_contra! h
      have L:=Nat.pow_le_pow_left h p
      have V:=Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega : r<r+1) P.ne')) Z
      have J:0<r^p:=pow_pos (by omega) _
      omega
    let q:=a.minFac
    have Q:q.Prime:=Nat.minFac_prime (by omega)
    have QD:q∣a:=Nat.minFac_dvd _
    have B:3≤q:=by
      have U:=Q.two_le;have N:q≠2:=fun e=>Ea (e ▸ QD);omega
    letI : Fact q.Prime:=⟨Q⟩
    have DQ:q^p∣(r+1)^p-r^p:=(pow_dvd_pow_of_dvd QD p).trans Z
    obtain ⟨X,Y⟩:=coprimePair q r (r+1) p Q (by omega) (by omega) B ((dvd_pow_self q P.ne').trans DQ) P
    have cutoff:=oddCutoff q (r+1) r p B (by omega) (by omega) P X Y DQ
    have low:LowPair p a m r:=⟨P,by omega,aOdd,M,by omega,by omega,r0,by omega,cutoff,Z,H,peak⟩
    exact exclude a m r low link
  exact fixwindow 3 (by decide) packedNoCubic
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

section
open Finset OMA.S_arxiv_2604_14639
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem packedWeighted :
    let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
    let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
    let LowPair (p a m r:ℕ):Prop :=
      0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
       2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
       (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
       ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
    let WeightedTarget : Prop :=
      ∀ l a m r s : ℕ, 0 < l → 2 ≤ a → 5 ≤ m →
        (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1)+1 →
        (a*m+a+2)/(2*a+1) ≤ s+1 → s ≤ (a*m+a+2)/(2*a+1)+1 → r < s →
        (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
          (∑ i ∈ range (s+1), (s.choose i*a^i)^l) [MOD a^(l*(r+1))] →
        x m l a r = x m l a s →
        ∃ t : ℕ, (a*m+a+2)/(2*a+1) ≤ t+1 ∧ t ≤ (a*m+a+2)/(2*a+1)+1 ∧ x m l a r < x m l a t
    (∀p a m r:ℕ, Odd p → 5≤p → LowPair p a m r → x m p a r≠x m p a (r+1)) → (∀p a m r:ℕ, Even p → p^2<r+1 → LowPair p a m r → x m p a r≠x m p a (r+1)) → WeightedTarget := by
  classical
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  let WeightedTarget : Prop :=
    ∀ l a m r s : ℕ, 0 < l → 2 ≤ a → 5 ≤ m →
      (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1)+1 →
      (a*m+a+2)/(2*a+1) ≤ s+1 → s ≤ (a*m+a+2)/(2*a+1)+1 → r < s →
      (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
        (∑ i ∈ range (s+1), (s.choose i*a^i)^l) [MOD a^(l*(r+1))] →
      x m l a r = x m l a s →
      ∃ t : ℕ, (a*m+a+2)/(2*a+1) ≤ t+1 ∧ t ≤ (a*m+a+2)/(2*a+1)+1 ∧ x m l a r < x m l a t
  have unim (m p a : ℕ) (hm : 0 < m) (hp : 0<p) (ha : 0<a) : Unimodal (x m p a) m := by
    obtain ⟨k,K,U,D⟩ := part7 m p hm hp (a:ℝ) (by exact_mod_cast ha)
    exact ⟨k,K,U,D⟩
  obtain ⟨_,_,_,_,_,gpDigits,_,_⟩ := @arithPart0
  change (∀ (m l a r:ℕ)(hl:0<l)(ha:0<a)(hx:OMA.S_arxiv_2604_14639.x m l a r=OMA.S_arxiv_2604_14639.x m l a (r+1)), denom r a l ≡ denom (r+1) a l [MOD a^(l*(r+1))]) at gpDigits
  change (∀p a m r:ℕ, Odd p → 5≤p → LowPair p a m r → x m p a r≠x m p a (r+1)) →
    (∀p a m r:ℕ, Even p → p^2<r+1 → LowPair p a m r → x m p a r≠x m p a (r+1)) → WeightedTarget
  intro oddP evenP
  apply arithPart5 unim gpDigits _ evenP
  intro p a m r op pl lowPair
  by_cases C : p=3
  · subst p; exact packedNoCubic a m r lowPair
  · exact oddP p a m r op (by have H := Nat.odd_iff.mp op;omega) lowPair
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1.CubicPack
end

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1
open Finset OMA.S_arxiv_2604_14639
def H1 : Prop :=
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  ∀p a m r:ℕ, 7 ≤ p → (Odd p ∨ p^2 < r+1) → LowPair p a m r → x m p a r≠x m p a (r+1)

def H2 : Prop :=
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  ∀a m r:ℕ, 16 < r+1 → LowPair 4 a m r → x m 4 a r≠x m 4 a (r+1)

def H3 : Prop :=
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  ∀a m r:ℕ, LowPair 5 a m r → x m 5 a r≠x m 5 a (r+1)

def H4 : Prop :=
  let denom (n a p : ℕ) : ℕ := ∑ j ∈ range (n+1), (n.choose j*a^j)^p
  let middle (a m : ℕ) := (a*m+a+2)/(2*a+1)
  let LowPair (p a m r:ℕ):Prop :=
    0<p ∧ 3≤a ∧ Odd a ∧ 5 ≤ m ∧ 0<r ∧ a≤r ∧ middle a m≤r+1 ∧ r ≤ middle a m ∧
     2*p<r+1 ∧ a^p∣(r+1)^p-r^p ∧
     (denom r a p ≡ denom (r+1) a p [MOD a^(p*(r+1))]) ∧
     ∀ t:ℕ,middle a m≤t+1 → t ≤ middle a m+1 → x m p a t≤x m p a r
  ∀p a m r:ℕ, (p=2 ∨ p=6) → p^2 < r+1 → LowPair p a m r → x m p a r≠x m p a (r+1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro higher quartic quintic squareSix
  apply CubicPack.packedWeighted
  · intro p a m r op bound low
    by_cases q : p=5
    · subst p
      exact quintic a m r low
    · exact higher p a m r (by obtain ⟨j,hj⟩:=op; omega) (Or.inl op) low
  · intro p a m r ep window low
    by_cases q : p=4
    · subst p
      exact quartic a m r (by simpa using window) low
    by_cases s : p=2 ∨ p=6
    · exact squareSix p a m r s window low
    · have hp : 0 < p := low.1
      exact higher p a m r (by obtain ⟨j,hj⟩:=ep; omega) (Or.inr window) low
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R1

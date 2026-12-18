import OMAReductions.R_mo_379560_R1

/-!
# A robust six-contact tetrahedral cage for arbitrary triaxial axis ratios

For arbitrary positive semiaxes, put a disphenoid on alternating corners
of their rectangular box. Its six edge midpoints are the axial tips.
A body may be asymmetric, extend far outside the nominal ellipsoid, and
even omit a sufficiently thin inner shell of that ellipsoid. It suffices
that its interior contain the certified smaller open ellipsoid and stay
inside the open box. The size of the permitted inner shell depends on
the semiaxes; no bound on their aspect ratio is needed. The affine
isometry in the statement allows arbitrary initial position and orientation.

Write b_i for reciprocal semiaxes, T for the sum of b_i squared, and q
for the diagonal quadratic form. In the inverse coordinates of a rigid
placement let w be the center displacement and D_i its rotated basis.
Both signs at point i give bounds on the cross terms of q(w,D_i).
After weighting by b_i squared and summing, their quadratic terms cancel
by orthonormal trace invariance. Cauchy--Schwarz and the lower bound on
q(w) exclude the entire translation sphere of radius r. Continuity then
keeps the original tetrahedron center inside every unpenetrated image
of the body. This proves the registered motion conclusion rather than
assuming a tetrahedral embedding or a motion-space barrier.

The earlier public project note on mo-379560.R1.H2
(https://wiki.lefttosolve.com/api/failures?target=mo-379560.R1.H2)
used six midpoints for nearly spheroidal bodies and reported an
algebraic pilot. We make no priority claim for the contact idea. Here
the trace argument treats three independent axes, certifies a positive
tolerance for every triple, permits the full outer box, and proves the
tetrahedron and continuous rigid-motion steps. Source question:
https://mathoverflow.net/questions/379560 . The remaining centrally
symmetric and non-centrally-symmetric narrow bodies are not settled.
-/

namespace OMA.R_mo_379560_R1_H2_R1
open OMA.S_mo_379560 Set Metric
open scoped BigOperators InnerProductSpace
/-- The outstanding centrally symmetric narrow bodies with no certified
triaxial ellipsoid/box placement. -/
def H1 : Prop :=
  ∀ K:Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
  (∃ u : Space, ‖u‖=1 ∧ sSup ((fun p:Space => inner ℝ u p) '' K) -
      sInf ((fun p:Space => inner ℝ u p) '' K) < (199 / 200) * diam K) → (∃ o:Space, ∀ x:Space, x∈K ↔ 2 • o-x∈K) → ¬ (∃ (b:Fin 3→ℝ) (m r c:ℝ) (h:Space ≃ᵃⁱ[ℝ] Space),
    (∀ i, 0 < b i) ∧ 0 < m ∧ (∀i, m ≤ b i) ∧ 0 < r ∧ c < 1 ∧
    r*(∑ i,b i^2) ≤ m ∧ 1-m^2*r^2 < c ∧ (∑ i,b i^2)*r^2 < c ∧
    (∀ x:Space, (∑ j,(b j*x j)^2) < c → h x∈interior K) ∧
    (∀ x∈interior K, ∀ i:Fin 3, |(h.symm x) i| < (b i)⁻¹)) →
  ∃ v : Fin 4 → Space, AffineIndependent ℝ v ∧ Disjoint (bars v) (interior K) ∧
      ∀ F : C(Time × Space,Space), IsRigidMotion F →
       (∀ t:Time, (((fun x:Space => F (t,x)) '' K) ∩ convexHull ℝ (range v)).Nonempty) ∨
       (∃ t:Time, (bars v ∩ interior ((fun x:Space => F (t,x)) '' K)).Nonempty)

/-- The outstanding non-centrally-symmetric narrow bodies with no certified
triaxial ellipsoid/box placement. -/
def H2 : Prop :=
  ∀ K:Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
  (∃ u : Space, ‖u‖=1 ∧ sSup ((fun p:Space => inner ℝ u p) '' K) -
      sInf ((fun p:Space => inner ℝ u p) '' K) < (199 / 200) * diam K) → ¬ (∃ o:Space, ∀ x:Space, x∈K ↔ 2 • o-x∈K) → ¬ (∃ (b:Fin 3→ℝ) (m r c:ℝ) (h:Space ≃ᵃⁱ[ℝ] Space),
    (∀ i, 0 < b i) ∧ 0 < m ∧ (∀i, m ≤ b i) ∧ 0 < r ∧ c < 1 ∧
    r*(∑ i,b i^2) ≤ m ∧ 1-m^2*r^2 < c ∧ (∑ i,b i^2)*r^2 < c ∧
    (∀ x:Space, (∑ j,(b j*x j)^2) < c → h x∈interior K) ∧
    (∀ x∈interior K, ∀ i:Fin 3, |(h.symm x) i| < (b i)⁻¹)) →
  ∃ v : Fin 4 → Space, AffineIndependent ℝ v ∧ Disjoint (bars v) (interior K) ∧
      ∀ F : C(Time × Space,Space), IsRigidMotion F →
       (∀ t:Time, (((fun x:Space => F (t,x)) '' K) ∩ convexHull ℝ (range v)).Nonempty) ∨
       (∃ t:Time, (bars v ∩ interior ((fun x:Space => F (t,x)) '' K)).Nonempty)

/-- Each positive semiaxis triple admits a strict (not just exact-contact) tolerance. -/
theorem shell_parameters (b:Fin 3→ℝ) (hb:∀i, 0 < b i) :
    ∃ m r c:ℝ, 0 < m ∧ (∀i, m ≤ b i) ∧ 0 < r ∧ c < 1 ∧
      r*(∑ i,b i^2) ≤ m ∧ 1-m^2*r^2 < c ∧ (∑ i,b i^2)*r^2 < c := by
  let m := min (b 0) (min (b 1) (b 2))
  have hm : 0 < m := lt_min (hb _) (lt_min (hb _) (hb _))
  have hmb (i:Fin 3) : m ≤ b i := by fin_cases i <;> simp [m]
  let a := min m 1
  have ha : 0 < a := lt_min hm zero_lt_one
  have ham : a ≤ m := min_le_left _ _
  have hao : a ≤ 1 := min_le_right _ _
  let r := a/(1+(∑ i,b i^2))
  have ht : 0 < (∑ i,b i^2) := Finset.sum_pos (fun i _ => sq_pos_of_pos (hb i)) Finset.univ_nonempty
  have denom : 0 < 1+(∑ i,b i^2) := by linarith
  have rpos : 0 < r := div_pos ha denom
  have eq : r*(1+(∑ i,b i^2))=a := div_mul_cancel₀ _ denom.ne'
  have r1 : r < 1 := by nlinarith [mul_pos rpos ht]
  have rt : r*(∑ i,b i^2) < a := by linarith
  have low : r*(∑ i,b i^2) ≤ m := (rt.trans_le ham).le
  have tr : (∑ i,b i^2)*r^2 < 1 := by
    have H := mul_lt_mul_of_pos_right (rt.trans_le hao) rpos
    nlinarith only [H,r1]
  have t2 : 1-m^2*r^2 < 1 := by nlinarith [mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos rpos)]
  let d := max (1-m^2*r^2) ((∑ i,b i^2)*r^2)
  have d1 : d < 1 := max_lt t2 tr
  have dl : 1-m^2*r^2 ≤ d := le_max_left _ _
  have dr : (∑ i,b i^2)*r^2 ≤ d := le_max_right _ _
  exact ⟨m,r,(d+1)/2,hm,hmb,rpos,by linarith,low,by linarith,by linarith⟩

/- All bodies satisfying the six-site shell certificate are trapped,
with no width or central-symmetry assumption. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem triaxial_shell (K:Set Space) (data:(∃ (b:Fin 3→ℝ) (m r c:ℝ) (h:Space ≃ᵃⁱ[ℝ] Space),
    (∀ i, 0 < b i) ∧ 0 < m ∧ (∀i, m ≤ b i) ∧ 0 < r ∧ c < 1 ∧
    r*(∑ i,b i^2) ≤ m ∧ 1-m^2*r^2 < c ∧ (∑ i,b i^2)*r^2 < c ∧
    (∀ x:Space, (∑ j,(b j*x j)^2) < c → h x∈interior K) ∧
    (∀ x∈interior K, ∀ i:Fin 3, |(h.symm x) i| < (b i)⁻¹))) :
    ∃ v : Fin 4 → Space, AffineIndependent ℝ v ∧ Disjoint (bars v) (interior K) ∧
      ∀ F : C(Time × Space,Space), IsRigidMotion F →
       (∀ t:Time, (((fun x:Space => F (t,x)) '' K) ∩ convexHull ℝ (range v)).Nonempty) ∨
       (∃ t:Time, (bars v ∩ interior ((fun x:Space => F (t,x)) '' K)).Nonempty) := by
  classical

  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let q (b : Fin 3 → ℝ) (x : Space) := ∑ j, (b j * x j)^2
  let cross (b : Fin 3 → ℝ) (w d : Space) := ∑ j, b j^2 * w j * d j
  let T (b : Fin 3 → ℝ) := ∑ i, b i^2
  have trace (b : Fin 3 → ℝ) (D : OrthonormalBasis (Fin 3) ℝ Space) :
      ∑ i, q b (D i) = T b := by
    classical
    unfold q T
    simp_rw [mul_pow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    have H := D.sum_sq_norm_inner_right (B j)
    have he (i:Fin 3) : inner ℝ (D i) (B j) = D i j := EuclideanSpace.inner_basisFun_real _ _ _
    have hn : ‖B j‖ = 1 := B.norm_eq_one j
    simp only [he, Real.norm_eq_abs, sq_abs, hn, one_pow] at H
    rw [H,mul_one]
  have expansion (b:Fin 3 → ℝ) (w d:Space) (a:ℝ) :
      q b (w+a•d) = q b w + a^2*q b d + 2*a*cross b w d := by
    unfold q cross
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  have energy (b:Fin 3 → ℝ) (w:Space) (D:OrthonormalBasis (Fin 3) ℝ Space) :
      q b w = ∑ i, inner ℝ (D i) w * cross b w (D i) := by
    classical
    let v : Space := WithLp.toLp 2 (fun j => b j^2 * w j)
    have hx (y:Space) : inner ℝ v y = cross b w y := by
      simp [PiLp.inner_apply, RCLike.inner_apply,v,cross,mul_comm,mul_left_comm,mul_assoc]
    have hy : inner ℝ v w = q b w := by
      rw [hx];unfold cross q;apply Finset.sum_congr rfl;intro j _;ring
    rw [← hy,← D.sum_inner_mul_inner v w]
    apply Finset.sum_congr rfl;intro i _
    rw [hx,mul_comm]
  have strict_pos (b:Fin 3 → ℝ) (hb:∀i,0 < b i) (w:Space) (nz:w≠0) : 0 < q b w := by
    have ex : ∃ i, w i≠0 := by
      by_contra! h;apply nz;ext i;exact h i
    obtain ⟨i,hi⟩:=ex
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (mul_ne_zero (hb i).ne' hi)⟩
  have coordnorm (w:Space) (i:Fin 3) : |w i|  ≤  ‖w‖ := by
    have H := abs_real_inner_le_norm (B i) w
    have e : inner ℝ (B i) w = w i := EuclideanSpace.basisFun_inner _ _ _ _
    rw [e,B.norm_eq_one,one_mul] at H;exact H
  have qbounds (b:Fin 3→ℝ) (m:ℝ) (hm:0  <  m) (small:∀i,m  ≤  b i) (w:Space) :
      m^2*‖w‖^2  ≤  q b w ∧ q b w  ≤  T b*‖w‖^2 := by
    have N := B.sum_sq_inner_right w
    have e (i:Fin 3) : inner ℝ (B i) w = w i := EuclideanSpace.basisFun_inner _ _ _ _
    simp only [e] at N
    constructor
    · rw[←N,Finset.mul_sum];unfold q
      apply Finset.sum_le_sum;intro i _
      rw [mul_pow];gcongr;exact small i
    · unfold T q;rw[Finset.sum_mul];apply Finset.sum_le_sum;intro i _
      rw[mul_pow,←sq_abs (w i)];gcongr;exact coordnorm w i
  have trace_shell (b:Fin 3 → ℝ) (hb:∀i,0 < b i) (m r c:ℝ) (hm:0  <  m)
      (hmb:∀i,m  ≤  b i) (hr:0 < r) (hc:c < 1) (low:r*T b ≤ m) (slot:1-m^2*r^2 < c)
      (w:Space) (D:OrthonormalBasis (Fin 3) ℝ Space)
      (ha:∀ i, c  ≤  q b (w+(b i)⁻¹•D i) ∧ c  ≤  q b (w+(-(b i)⁻¹)•D i)) :
      ‖w‖ ≠ r := by
    classical
    intro eq
    have localBound (i:Fin 3) : 2*m*|cross b w (D i)|  ≤ 
          b i^2*q b w + q b (D i) - c*b i^2 := by
      obtain ⟨hp,hn⟩ := ha i
      rw [expansion] at hp hn
      have bi := hb i
      have hp' : c*b i^2  ≤  b i^2*q b w + q b (D i) + 2*b i*cross b w (D i) := by
        calc
         c*b i^2 = b i^2*c := by ring
         _  ≤  _ := mul_le_mul_of_nonneg_left hp (sq_nonneg (b i))
         _ = _ := by field_simp [bi.ne']  <;> ring
      have hn' : c*b i^2  ≤  b i^2*q b w + q b (D i) - 2*b i*cross b w (D i) := by
        calc
         c*b i^2 = b i^2*c := by ring
         _  ≤  _ := mul_le_mul_of_nonneg_left hn (sq_nonneg (b i))
         _ = _ := by field_simp [bi.ne']  <;> ring
      calc 2*m*|cross b w (D i)|  ≤  2*b i*|cross b w (D i)| := by gcongr; exact hmb i
           _  ≤  _ := by cases le_total 0 (cross b w (D i)) with
                       | inl h => rw[abs_of_nonneg h];linarith
                       | inr h => rw[abs_of_nonpos h];linarith
    have tot := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localBound i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,trace,←Finset.mul_sum] at tot
    change 2*m*(∑ i, |cross b w (D i)|)  ≤  T b * q b w + T b - c*T b at tot
    have bound : q b w  ≤  ‖w‖*(∑ i, |cross b w (D i)|) := by
      rw [energy b w D,Finset.mul_sum]
      apply Finset.sum_le_sum;intro i _
      calc _  ≤  |inner ℝ (D i) w * cross b w (D i)| := le_abs_self _
           _  ≤  ‖w‖*|cross b w (D i)| := by
              rw[abs_mul];gcongr
              simpa using abs_real_inner_le_norm (D i) w
    have qnon : 0  ≤  q b w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ps := (qbounds b m hm hmb w).1
    rw [eq] at ps bound
    have Bpos : 0  <  T b := Finset.sum_pos (fun i _ => sq_pos_of_pos (hb i)) Finset.univ_nonempty
    have hh:=mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*m by positivity)
    have hj:=mul_le_mul_of_nonneg_left tot hr.le
    have cs : 0  <  q b w + 1-c := by linarith
    have hh2 := mul_le_mul_of_nonneg_right low cs.le
    have eq2 : m*(q b w+c-1)  ≤  0 := by nlinarith only [show 2*m*q b w  ≤  (r*T b)*(q b w+1-c) by nlinarith only [hh,hj],hh2]
    exact (not_lt_of_ge eq2) (mul_pos hm (by linarith))

  let S (i:Fin 4) (j:Fin 3) : ℝ := if i.val=0 ∨ i.val=j.val+1 then 1 else -1
  let V (b:Fin 3→ℝ) (i:Fin 4) : Space := WithLp.toLp 2 (fun j => (b j)⁻¹*S i j)
  have ind (b:Fin 3→ℝ) (hb:∀i,0<b i) : AffineIndependent ℝ (V b) := by
    rw [affineIndependent_iff_of_fintype]
    intro w h₁ h₂ i
    rw [←Finset.sum_smul_vsub_const_eq_weightedVSub _ _ _ (0:Space) h₁] at h₂
    simp only [vsub_eq_sub,sub_zero] at h₂
    have coord (j:Fin 3) : (∑ i, w i * S i j)=0 := by
      have H:=congrArg (fun x:Space => x j) h₂
      simp [V,Fin.sum_univ_four,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at H ⊢
      calc _ = b j*(w 0*((b j)⁻¹*S 0 j)+w 1*((b j)⁻¹*S 1 j)+w 2*((b j)⁻¹*S 2 j)+w 3*((b j)⁻¹*S 3 j)) := by field_simp [(hb j).ne']
           _ = 0 := by rw[H,mul_zero]
    have h0:=coord 0;have h1:=coord 1;have h2:=coord 2
    simp [S,Fin.sum_univ_four] at h0 h1 h2 h₁
    fin_cases i
    · change w 0=0;linarith
    · change w 1=0;linarith
    · change w 2=0;linarith
    · change w 3=0;linarith
  have wall (b:Fin 3→ℝ) (hb:∀i,0<b i) (i k:Fin 4) (ne:i≠k) (z:Space)
      (hz:z∈segment ℝ (V b i) (V b k)) : ∃ j, (b j)⁻¹ ≤ |z j| := by
    have share : ∀ i k:Fin 4, i≠k → ∃ j:Fin 3, S i j = S k j ∧ (S i j=1 ∨ S i j= -1) := by
      intro i k ne
      fin_cases i <;> fin_cases k
      · exact (ne rfl).elim
      · exact ⟨0,by norm_num [S]⟩
      · exact ⟨1,by norm_num [S]⟩
      · exact ⟨2,by norm_num [S]⟩
      · exact ⟨0,by norm_num [S]⟩
      · exact (ne rfl).elim
      · exact ⟨2,by norm_num [S]⟩
      · exact ⟨1,by norm_num [S]⟩
      · exact ⟨1,by norm_num [S]⟩
      · exact ⟨2,by norm_num [S]⟩
      · exact (ne rfl).elim
      · exact ⟨0,by norm_num [S]⟩
      · exact ⟨2,by norm_num [S]⟩
      · exact ⟨1,by norm_num [S]⟩
      · exact ⟨0,by norm_num [S]⟩
      · exact (ne rfl).elim
    obtain ⟨j,hjk,hs⟩:=share i k ne
    obtain ⟨α,β,ha,hb',hsum,rfl⟩:=hz
    refine ⟨j,?_⟩
    have eq : (α • V b i+β • V b k) j = (b j)⁻¹*S i j := by
      simp [V,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,←hjk]
      linear_combination ((b j)⁻¹ * S i j)*hsum
    rw[eq];rcases hs with h|h <;> simp [h,abs_of_pos (hb j),abs_inv]
  have pin (b:Fin 3→ℝ) (j:Fin 3) (σ:ℝ) (hs:σ=1 ∨ σ= -1) :
      ∃ i k:Fin 4, i≠k ∧ (σ*(b j)⁻¹) • (EuclideanSpace.basisFun (Fin 3) ℝ j) ∈ segment ℝ (V b i) (V b k) := by
    have chip : ∀ j:Fin 3, ∀ sg:Bool, ∃ i k:Fin 4, i≠k ∧ ∀ l:Fin 3,
      S i l + S k l = (if l=j then (if sg then 2 else -2) else 0) := by
      intro j sg
      fin_cases j <;> cases sg
      · exact ⟨2,3,by decide,fun l => by fin_cases l <;> norm_num [S] <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩
      · exact ⟨0,1,by decide,fun l => by fin_cases l <;> norm_num [S] <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩
      · exact ⟨1,3,by decide,fun l => by fin_cases l <;> norm_num [S] <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩
      · exact ⟨0,2,by decide,fun l => by fin_cases l <;> norm_num [S] <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩
      · exact ⟨1,2,by decide,fun l => by fin_cases l <;> norm_num [S] <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩
      · exact ⟨0,3,by decide,fun l => by fin_cases l <;> norm_num [S] <;> split_ifs <;> first | (exfalso; omega) | norm_num⟩
    let sg := decide (σ=1)
    have ys : (if sg then (2:ℝ) else -2) = 2*σ := by rcases hs with h|h <;> norm_num [sg,h]
    obtain ⟨i,k,ne,c⟩:=chip j sg
    refine ⟨i,k,ne,1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext l
    have g:=c l
    rw[ys] at g
    simp only [V,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,EuclideanSpace.basisFun_apply,PiLp.single_apply,WithLp.ofLp_toLp]
    by_cases e:j=l
    · subst l;simp at g ⊢;linear_combination ((b j)⁻¹/2)*g
    · simp [e,Ne.symm e] at g ⊢;linear_combination ((b l)⁻¹/2)*g
  have origin (b:Fin 3→ℝ) : (0:Space)∈convexHull ℝ (range (V b)) := by
    have h (i:Fin 4) : V b i∈convexHull ℝ (range (V b)) := subset_convexHull ℝ _ ⟨_,rfl⟩
    let x := (1/2:ℝ)•V b 0+(1/2:ℝ)•V b 1
    let y := (1/2:ℝ)•V b 2+(1/2:ℝ)•V b 3
    have hx : x∈convexHull ℝ (range (V b)) := convex_convexHull ℝ _ (h 0) (h 1) (by norm_num) (by norm_num) (by norm_num)
    have hy : y∈convexHull ℝ (range (V b)) := convex_convexHull ℝ _ (h 2) (h 3) (by norm_num) (by norm_num) (by norm_num)
    have eq : (1 / 2 : ℝ) • x + (1/2:ℝ) • y = 0 := by ext j;fin_cases j <;> simp [x,y,V,S,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
    rw[←eq];exact convex_convexHull ℝ _ hx hy (by norm_num) (by norm_num) (by norm_num)

  have posed_shell (b:Fin 3→ℝ) (hb:∀i,0 < b i) (m r c:ℝ) (hm:0  <  m)
      (hmb:∀i,m  ≤  b i) (hr:0 < r) (hc:c < 1) (low:r*T b ≤ m) (slot:1-m^2*r^2 < c)
      (f:Space ≃ᵢ Space)
      (ha:∀ j:Fin 3, ∀ σ:ℝ, (σ=1 ∨ σ= -1) →
          c ≤ q b (f.symm ((σ*(b j)⁻¹)•B j))) : dist (f 0) 0 ≠ r := by
    let g:=f.symm
    let w:=g 0
    let L:=g.toRealLinearIsometryEquiv
    let D:=B.map L
    have act (a:ℝ) (j:Fin 3) : g (a•B j) = w + a•D j := by
      have hh := IsometryEquiv.toRealLinearIsometryEquiv_apply g (a•B j)
      change L (a•B j) = _ at hh
      rw [map_smul] at hh
      change _ = g 0 + a • L (B j)
      rw [hh];abel
    have hp (i:Fin 3) := ha i 1 (Or.inl rfl)
    have hn (i:Fin 3) := ha i (-1) (Or.inr rfl)
    have good (i:Fin 3) : c ≤ q b (w+(b i)⁻¹•D i) ∧ c ≤ q b (w+(-(b i)⁻¹)•D i) := by
      rw [←act,←act];exact ⟨by simpa [g] using hp i,by simpa [g] using hn i⟩
    have dn : dist (f 0) 0 = ‖w‖ := by
      change dist (f 0) 0 = ‖f.symm 0‖
      rw [←f.symm.dist_eq (f 0) 0];simp
    rw[dn];exact trace_shell b hb m r c hm hmb hr hc low slot w D good
  have sandwich_shell (K:Set Space) (b:Fin 3→ℝ) (hb:∀i,0 < b i) (m r c:ℝ) (hm:0  <  m)
      (hmb:∀i,m  ≤  b i) (hr:0 < r) (hc:c < 1) (low:r*T b ≤ m)
      (slot:1-m^2*r^2 < c) (overlap:T b*r^2 < c)
      (h:Space ≃ᵃⁱ[ℝ] Space)
      (hin:∀ x:Space, q b x < c → h x∈interior K)
      (hout:∀ x∈interior K, ∀ i:Fin 3, |(h.symm x) i|  <  (b i)⁻¹) :
      ∃ v : Fin 4 → Space, AffineIndependent ℝ v ∧ Disjoint (bars v) (interior K) ∧
        ∀ F : C(Time × Space,Space), IsRigidMotion F →
         (∀ t:Time, (((fun x:Space=>F (t,x)) '' K) ∩ convexHull ℝ (range v)).Nonempty) ∨
         (∃ t:Time, (bars v ∩ interior ((fun x:Space=>F (t,x)) '' K)).Nonempty) := by
    classical
    let A:=h.toAffineEquiv.toAffineMap
    let v:=fun i => h (V b i)
    have bar_eq (x:Space) : h x∈bars v ↔ x∈bars (V b) := by
      constructor
      · rintro ⟨i,k,ne,z⟩
        change h x ∈ segment ℝ (A (V b i)) (A (V b k)) at z
        rw [← image_segment] at z
        obtain ⟨y,hy,eq⟩:=z
        exact ⟨i,k,ne,h.injective eq ▸ hy⟩
      · rintro ⟨i,k,ne,z⟩
        refine ⟨i,k,ne,?_⟩
        change A x∈segment ℝ (A (V b i)) (A (V b k))
        rw [← image_segment];exact ⟨x,z,rfl⟩
    have cT : h 0∈convexHull ℝ (range v) := by
      have hh : A '' convexHull ℝ (range (V b)) = convexHull ℝ (range v) := by
        rw [AffineMap.image_convexHull,←range_comp];rfl
      rw[←hh];exact ⟨0,origin b,rfl⟩
    refine ⟨v,(ind b hb).map' A h.injective,disjoint_left.mpr ?_,?_⟩
    · intro y hY hk
      have hx : h (h.symm y)∈bars v := by simpa using hY
      obtain ⟨i,k,ne,hz⟩:=(bar_eq (h.symm y)).1 hx
      obtain ⟨j,hj⟩:=wall b hb i k ne _ hz
      exact not_lt_of_ge hj (hout y hk j)
    · intro F hF
      by_cases hits:∃ t:Time, (bars v ∩ interior ((fun x:Space=>F (t,x)) '' K)).Nonempty
      · exact Or.inr hits
      left
      let distAt (t:Time) := dist (F (t,h 0)) (h 0)
      have dcont : Continuous distAt := (F.continuous.comp (continuous_id.prodMk continuous_const)).dist continuous_const
      let G (t:Time) : Space ≃ᵢ Space := { (Equiv.ofBijective (fun x:Space=>F (t,x)) ⟨(hF.2 t).1.injective,(hF.2 t).2⟩) with isometry_toFun := (hF.2 t).1 }
      let std (t:Time) := (h.toIsometryEquiv.trans (G t)).trans h.toIsometryEquiv.symm
      have deq (t:Time) : dist (std t 0) 0 = distAt t := by
        change dist (h.symm (G t (h 0))) 0 = dist (G t (h 0)) (h 0)
        rw[←h.dist_map (h.symm (G t (h 0))) 0,h.apply_symm_apply]
      have dg (t:Time) : distAt t ≠ r := by
        let g:=G t
        let f: Space ≃ᵢ Space := (h.toIsometryEquiv.trans g).trans h.toIsometryEquiv.symm
        have hh (j:Fin 3) (σ:ℝ) (hs:σ=1 ∨ σ= -1) : c ≤ q b (f.symm ((σ*(b j)⁻¹)•B j)) := by
          by_contra! no
          let p: Space:=(σ*(b j)⁻¹)•B j
          have hpin : h p∈bars v := (bar_eq p).2 (pin b j σ hs)
          have hk := hin (f.symm p) no
          have e : g (h (f.symm p)) = h p := by
            have e' := f.apply_symm_apply p
            apply h.symm.injective
            rw [h.symm_apply_apply];exact e'
          have hh' : h p ∈ interior ((fun x:Space=>F (t,x)) '' K) := by
            change h p∈interior (g.toHomeomorph '' K)
            rw [←g.toHomeomorph.image_interior]
            exact ⟨_,hk,e⟩
          exact hits ⟨t,h p,hpin,hh'⟩
        rw[←deq t]
        exact posed_shell b hb m r c hm hmb hr hc low slot f hh
      have d0 : distAt (0:Time)=0 := by change dist (F (0,h 0)) (h 0)=0;rw[hF.1 0 rfl,dist_self]
      intro t
      have near : distAt t  <  r := by
        by_contra! hle
        obtain ⟨s,hs⟩ := intermediate_value_univ (0:Time) t dcont (show r∈Icc (distAt 0) (distAt t) by rw[d0]; exact ⟨hr.le,hle⟩)
        exact dg s hs
      let x := (std t).symm 0
      have dn : ‖x‖ = distAt t := by
        rw [←deq t,←(std t).symm.dist_eq (std t 0) 0];simp[x]
      have hx : q b x  <  c := by
        have hh := (qbounds b m hm hmb x).2
        have hn : ‖x‖ < r := dn.trans_lt near
        have A : 0 ≤ T b := Finset.sum_nonneg fun _ _=>sq_nonneg _
        exact hh.trans_lt ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn.le 2) A).trans_lt overlap)
      have xK := interior_subset (hin x hx)
      have z : G t (h x) = h 0 := by
        apply h.symm.injective;rw[h.symm_apply_apply]
        exact (std t).apply_symm_apply 0
      exact ⟨h 0,⟨h x,xK,z⟩,cT⟩

  obtain ⟨b,m,r,c,h,hb,hm,hmb,hr,hc,small,slot,overlap,hin,hout⟩:=data
  exact sandwich_shell K b hb m r c hm hmb hr hc small slot overlap h hin hout

theorem main : H1 → H2 → OMA.R_mo_379560_R1.H2 := by
  intro sy asy K comp conv full narrow
  by_cases hs : (∃ (b:Fin 3→ℝ) (m r c:ℝ) (h:Space ≃ᵃⁱ[ℝ] Space),
    (∀ i, 0 < b i) ∧ 0 < m ∧ (∀i, m ≤ b i) ∧ 0 < r ∧ c < 1 ∧
    r*(∑ i,b i^2) ≤ m ∧ 1-m^2*r^2 < c ∧ (∑ i,b i^2)*r^2 < c ∧
    (∀ x:Space, (∑ j,(b j*x j)^2) < c → h x∈interior K) ∧
    (∀ x∈interior K, ∀ i:Fin 3, |(h.symm x) i| < (b i)⁻¹))
  · exact triaxial_shell K hs
  by_cases cent : (∃ o:Space, ∀ x:Space, x∈K ↔ 2 • o-x∈K)
  · exact sy K comp conv full narrow cent hs
  · exact asy K comp conv full narrow cent hs

end OMA.R_mo_379560_R1_H2_R1

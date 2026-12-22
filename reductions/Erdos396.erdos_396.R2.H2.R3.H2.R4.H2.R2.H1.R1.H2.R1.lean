import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H1.R1.H2.R1 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H1.R1.H2
-- Credit: @dotneet

/-! The large-prime obstruction is studied separately at one shift and through
the joint lower correlation of the resulting events. We remove all primes
whose complementary factor has logarithm at most 1/s of the size logarithm:
dyadic cofactor counting costs O((k+1) M T/s) on the progression. Thus both
open density questions test only an interior range. The dyadic Chebyshev
estimate follows @cbastean's merged proof in Erdos396 R2.H2.R1.H2.R2.H3.R2.
The cofactor count and correlation reduction are independent of primality of M. -/
-- uses note #422858
namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1_H2_R1

open Finset Filter
open scoped Classical

private theorem dyadic_chebyshev :
    ∃ H : ℕ, ∀ b ≥ H, (b+1)*(2^(b+1)).primeCounting ≤ 8*2^b := by
  have cheb : ∀ᶠ L : ℕ in atTop,
      (L.primeCounting:ℝ) ≤ (Real.log 4+1)*L/Real.log L := by
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)))] with L h
    simpa using h
  obtain ⟨H,hH⟩ := eventually_atTop.mp cheb
  refine ⟨H,?_⟩
  intro b hb
  have hbig : H ≤ 2^(b+1) := by have := Nat.lt_two_pow_self (n:=b+1); omega
  have hbpos : (0:ℝ) < Real.log ((2:ℝ)^(b+1)) := Real.log_pos (one_lt_pow₀ (by norm_num) (by omega))
  have h := hH (2^(b+1)) hbig
  push_cast at h
  have bound := (le_div_iff₀ hbpos).mp h
  rw [Real.log_pow] at bound
  have hlog : Real.log 4 + 1 ≤ 4*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  have hlast := mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ 2^(b+1) by positivity)
  push_cast at bound
  rw [show (2:ℝ)^(b+1)=2^b*2 by ring] at hlast bound
  exact_mod_cast (show ((b:ℝ)+1)*(Nat.primeCounting (2^(b+1)):ℝ) ≤ 8*(2:ℝ)^b from
    le_of_mul_le_mul_right (a:=Real.log 2) (by linarith only [bound, hlast]) (Real.log_pos (by norm_num : (1:ℝ) < 2)))

private theorem cofactor_shells {k M T s H : ℕ}
    (hM : k+1 < M) (hs : 2 ≤ s)
    (large : 2*H+s ≤ Nat.log 2 (M*T))
    (cheb : ∀ b ≥ H, (b+1)*(2^(b+1)).primeCounting ≤ 8*2^b)
    (E : Finset ℕ) (sub : E ⊆ range T)
    (witness : ∀t ∈ E, ∃ i ≤ k, ∃p:ℕ, p.Prime ∧ (M*(t+1)-1)%p=i ∧ 
      Nat.log 2 ((M*(t+1)-1)/p) ≤ Nat.log 2 (M*T)/s) :
    s*E.card ≤ 64*(k+1)*(M*T) := by
  let X:=M*T
  let L:=Nat.log 2 X
  let R:=L/s+1
  have hLs : s ≤ L := by change 2*H+s ≤ L at large; omega
  have hL : 0 < L := by omega
  have hX : 0 < X := by
    by_contra! h
    have hx : X=0 := by omega
    simp [L,hx] at hL
  let dec := fun (q : (ℕ×ℕ)×ℕ) => (q.2*q.1.2+q.1.1+1)/M-1
  let box := fun b => (((range (k+1) ×ˢ range (2^(b+1))) ×ˢ
    Nat.primesLE (2^(L-b+1))).image dec)
  have cover : E ⊆ (range R).biUnion box := by
    intro t ht
    obtain ⟨i,hi,p,pr,rem,cut⟩ := witness t ht
    let n:=M*(t+1)-1
    let h:=n/p
    let b:=Nat.log 2 h
    have divmod : p*h+i = n := by simpa [h,rem, n, Nat.add_comm] using (Nat.mod_add_div n p)
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hpos : 0 < h := by
      by_contra! bad
      have he : h=0 := Nat.eq_zero_of_le_zero bad
      rw [he,mul_zero,zero_add] at divmod
      dsimp [n] at divmod
      omega
    have lo : 2^b ≤ h := Nat.pow_log_le_self 2 hpos.ne'
    have hiH : h < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) h
    have bnd : b ≤ L/s := cut
    have ble : b ≤ L := bnd.trans (Nat.div_le_self _ _)
    have plim : p ≤ 2^(L-b+1) := by
      have small : n ≤ X := by
        have ex := Nat.mul_le_mul_left M (mem_range.mp (sub ht))
        change M*(t+1) ≤ X at ex
        dsimp [n]; omega
      have pp : p*2^b < 2^(L-b+1)*2^b := by
        rw [←pow_add,show L-b+1+b=L+1 by omega]
        exact (Nat.mul_le_mul_left p lo).trans_lt
          ((show p*h ≤ n by omega).trans_lt (small.trans_lt (Nat.lt_pow_succ_log_self (by decide) X)))
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right pp)
    have decode : dec ((i,h),p)=t := by
      change (p*h+i+1)/M-1=t
      rw [divmod,show n+1=M*(t+1) by dsimp [n];omega,Nat.mul_div_cancel_left _ (by omega)]
      omega
    apply mem_biUnion.mpr
    refine ⟨b,mem_range.mpr (by change b < L/s+1;omega),?_⟩
    apply mem_image.mpr
    refine ⟨((i,h),p),mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show i<k+1 by omega),mem_range.mpr hiH⟩,
      Nat.mem_primesLE.mpr ⟨plim,pr⟩⟩,decode⟩
  have shell (b : ℕ) (hb : b ∈ range R) : L*(box b).card ≤ 32*(k+1)*X := by
    have bnd : b ≤ L/s := by have := mem_range.mp hb; change b < L/s+1 at this;omega
    have bhalf : 2*b ≤ L := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mp bnd
      nlinarith only [this, Nat.mul_le_mul_left b hs]
    have bb : H ≤ L-b := by change 2*H+s ≤ L at large; omega
    have hc := cheb (L-b) bb
    have lcomp : L ≤ 2*(L-b+1) := by omega
    have c : (box b).card ≤ (k+1)*2^(b+1)*(2^(L-b+1)).primeCounting := by
      apply card_image_le.trans
      simp only [card_product,card_range,Nat.primesLE_card_eq_primeCounting]
      rfl
    have powers : (2:ℕ)^(b+1)*2^(L-b)=2*2^L := by
      rw [←pow_add,show b+1+(L-b)=L+1 by omega,pow_succ,Nat.mul_comm]
    have tmp := Nat.mul_le_mul_left (2*(k+1)*2^(b+1)) hc
    calc
      L*(box b).card ≤ (2*(L-b+1))*((k+1)*2^(b+1)*(2^(L-b+1)).primeCounting) :=
        Nat.mul_le_mul lcomp c
      _ ≤ 2*(k+1)*2^(b+1)*(8*2^(L-b)) := by convert tmp using 1 <;> ring
      _ = 32*(k+1)*2^L := by nlinarith only [congrArg (fun u:ℕ => 16*(k+1)*u) powers]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hX.ne')
  have total : L*E.card ≤ R*(32*(k+1)*X) := by
    calc
      L*E.card ≤ L*(∑b ∈ range R,(box b).card) :=
        Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑b ∈ range R,L*(box b).card := Finset.mul_sum _ _ _
      _ ≤ ∑_b ∈ range R,32*(k+1)*X := sum_le_sum shell
      _ = _ := by simp
  have sR : s*R ≤ 2*L := by
    dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; have := Nat.mul_div_le L s; omega
  apply Nat.le_of_mul_le_mul_left (c:=L) _ hL
  calc
    L*(s*E.card) = s*(L*E.card) := by ring
    _ ≤ s*(R*(32*(k+1)*X)) := Nat.mul_le_mul_left _ total
    _ = (s*R)*(32*(k+1)*X) := by ring
    _ ≤ (2*L)*(32*(k+1)*X) := Nat.mul_le_mul_right _ sR
    _ = L*(64*(k+1)*(M*T)) := by change _=L*(64*(k+1)*X); ring
/-- A single shifted progression has uniformly positive density of points
free of the interior obstruction. Uniformity is needed over the modulus and cutoff. -/
def H1 : Prop := ∀ k : ℕ, ∃ J : ℕ, 0 < J ∧ ∀ B M s : ℕ, 2*k+2 ≤ B → k+1 < M →
    (∀p : ℕ,p.Prime → p ∣ M → p ≤ B) → 2 ≤ s →
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      let test := fun (i t : ℕ) => ∀ p : ℕ, p.Prime → B < p →
        (M*(t+1)-1)%p=i →
        Nat.log 2 (M*T)/s < Nat.log 2 ((M*(t+1)-1)/p) →
        p^2 ≤ 2*(M*(t+1)-1)
      ∀ i ≤ k, T ≤ J*((range T).filter (test i)).card

/-- The lower joint correlation in the same window, normalized by the
product of its one-shift marginals. This question allows arbitrary single-shift densities. -/
def H2 : Prop := ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ B M s : ℕ, 2*k+2 ≤ B → k+1 < M →
    (∀p : ℕ,p.Prime → p ∣ M → p ≤ B) → 2 ≤ s →
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      let test := fun (i t : ℕ) => ∀ p : ℕ, p.Prime → B < p →
        (M*(t+1)-1)%p=i →
        Nat.log 2 (M*T)/s < Nat.log 2 ((M*(t+1)-1)/p) →
        p^2 ≤ 2*(M*(t+1)-1)
      (∏i ∈ range (k+1),((range T).filter (test i)).card) ≤ 
        C*T^k*((range T).filter (fun t => ∀i ≤ k,test i t)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1.H2 := by
  intro marginal correlation k c hc
  obtain ⟨J,hJ,hmarg⟩ := marginal k
  obtain ⟨C,hC,hcorr⟩ := correlation k
  obtain ⟨H,hcheb⟩ := dyadic_chebyshev
  let D:=J^(k+1)*C
  let r:=k+1
  let B₁:=8*D*c*r + 2*k+2
  have dpos : 0 < D := Nat.mul_pos (pow_pos hJ _) hC
  have rpos : 0 < r := by dsimp [r];omega
  refine ⟨B₁,by dsimp [B₁];omega,?_⟩
  intro B hB M hM smooth
  have bpos : 0 < B := by dsimp [B₁] at hB;omega
  have mpos : 0 < M := by omega
  have bk : 2*k+2 ≤ B := by dsimp [B₁] at hB;omega
  let s:=64*r*M*B+2
  have hs : 2 ≤ s := by dsimp [s];omega
  obtain ⟨T₁,h₁⟩ := hmarg B M s bk hM smooth hs
  obtain ⟨T₂,h₂⟩ := hcorr B M s bk hM smooth hs
  refine ⟨max (max T₁ T₂) (max (2^(2*H+s)) (max (B^2*M) (B+1))),?_⟩
  intro T hT
  have lo₁ : T₁≤T := (le_max_left ..).trans ((le_max_left ..).trans hT)
  have lo₂ : T₂≤T := (le_max_right ..).trans ((le_max_left ..).trans hT)
  have other := (le_max_right ..).trans hT
  have tpow := (le_max_left ..).trans other
  have last := (le_max_right ..).trans other
  have hBT := (le_max_left ..).trans last
  have hBT' := (le_max_right ..).trans last
  have tpos : 0 < T := by omega
  let X:=M*T
  let test := fun (i t : ℕ) => ∀ p : ℕ, p.Prime → B < p →
    (M*(t+1)-1)%p=i → Nat.log 2 X/s < Nat.log 2 ((M*(t+1)-1)/p) → p^2 ≤ 2*(M*(t+1)-1)
  let A := fun i => (range T).filter (test i)
  let W := (range T).filter (fun t => ∀i ≤ k,test i t)
  let G := (range T).filter (fun t => ∀p:ℕ, p.Prime → B < p → ∀i ≤ k,
    (M*(t+1)-1)%p=i → p^2 ≤ 2*(M*(t+1)-1))
  have marg : ∀i ≤ k,T ≤ J*(A i).card := h₁ T lo₁
  have corr : (∏i ∈ range (k+1),(A i).card) ≤ C*T^k*W.card := h₂ T lo₂
  have joint : T ≤ D*W.card := by
    have product : T^(k+1) ≤ J^(k+1)*∏i ∈ range (k+1),(A i).card := by
      have h := Finset.prod_le_prod (s:=range (k+1)) (f:=fun _ => T)
        (g:=fun i => J*(A i).card) (fun _ _ => Nat.zero_le _) (fun i hi => marg i (by simpa using hi))
      simpa only [Finset.prod_const,Finset.prod_mul_distrib,Finset.card_range] using h
    apply Nat.le_of_mul_le_mul_left (c:=T^k) _ (pow_pos tpos _)
    calc
      T^k*T = T^(k+1) := (pow_succ _ _).symm
      _ ≤ _ := product
      _ ≤ J^(k+1)*(C*T^k*W.card) := Nat.mul_le_mul_left _ corr
      _ = _ := by dsimp [D];ring
  let E := W \ G
  have remaining : W.card ≤ G.card+E.card := by
    have := card_le_card (show W ⊆ G∪E by
      intro t ht; by_cases h : t ∈ G
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,h⟩))
    exact this.trans (card_union_le _ _)
  have hMT : T ≤ X := Nat.le_mul_of_pos_left T mpos
  have large : 2*H+s ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (show 2^(2*H+s) ≤ X by omega)
  have tail : s*E.card ≤ 64*r*X := by
    apply cofactor_shells hM hs large hcheb
    · intro t ht
      exact (mem_filter.mp (mem_sdiff.mp ht).1).1
    · intro t ht
      obtain ⟨hw,ng⟩ := mem_sdiff.mp ht
      obtain ⟨htT,ok⟩ := mem_filter.mp hw
      have bad : ¬ (∀p:ℕ,p.Prime → B < p → ∀i ≤ k,
          (M*(t+1)-1)%p=i → p^2 ≤ 2*(M*(t+1)-1)) :=
        fun h => ng (mem_filter.mpr ⟨htT,h⟩)
      push Not at bad
      obtain ⟨p,pr,pB,i,hi,rem,hit⟩ := bad
      refine ⟨i,hi,p,pr,rem,?_⟩
      by_contra! greater
      exact (Nat.not_le_of_gt hit) (ok i hi p pr pB rem greater)
  have tail' : B*E.card ≤ T := by
    have coeff : 0 < 64*r*M := by positivity
    apply Nat.le_of_mul_le_mul_left (c:=64*r*M) _ coeff
    calc
      (64*r*M)*(B*E.card) = (64*r*M*B)*E.card := by ring
      _ ≤ s*E.card := Nat.mul_le_mul_right _ (by dsimp [s];omega)
      _ ≤ 64*r*X := tail
      _ = (64*r*M)*T := by dsimp [X];ring
  have sqBound : B*Nat.sqrt (M*T) ≤ T := by
    have lhs := Nat.sqrt_le (M*T)
    have hh : (B*Nat.sqrt (M*T))^2 ≤ T^2 := by
      calc
        (B*Nat.sqrt (M*T))^2 ≤ B^2*(M*T) := by
          rw [mul_pow];apply Nat.mul_le_mul_left; simpa only [pow_two] using lhs
        _ = (B^2*M)*T := by ring
        _ ≤ _ := by rw [pow_two T];exact Nat.mul_le_mul_right _ hBT
    nlinarith
  have losses : B*(T/B+Nat.sqrt (M*T)+1) ≤ 3*T := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]
    have := Nat.mul_div_le T B
    omega
  rw [←Nat.mul_assoc]
  change c*r*(T/B+Nat.sqrt (M*T)+1) < G.card
  by_contra! small
  have chain : B*T ≤ D*(3*c*r+1)*T := by
    calc
      B*T ≤ B*(D*W.card) := Nat.mul_le_mul_left _ joint
      _ ≤ B*(D*(G.card+E.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ remaining)
      _ = D*(B*G.card+B*E.card) := by ring
      _ ≤ D*(B*(c*r*(T/B+Nat.sqrt (M*T)+1))+T) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ small) tail')
      _ = D*(c*r*(B*(T/B+Nat.sqrt (M*T)+1))+T) := by ring
      _ ≤ D*(c*r*(3*T)+T) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ losses) _)
      _ = _ := by ring
  have bad := Nat.le_of_mul_le_mul_right chain tpos
  have one : 1 ≤ c*r := Nat.mul_pos hc rpos
  have force : D*(3*c*r+1) < 8*D*c*r+2*k+2 := by
    nlinarith only [Nat.mul_le_mul_left D one,dpos]
  dsimp [B₁] at hB
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1_H2_R1

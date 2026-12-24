import OMAStatements.S_mo_350793
import Mathlib
namespace MO350793
open Complex (I exp norm_real norm_exp_ofReal_mul_I normSq_eq_norm_sq normSq_apply normSq_mul normSq_div normSq_ofNat ofReal_re ofReal_im mul_re mul_im add_re add_im sub_re sub_im conj_re conj_im abs_re_le_norm re_ofReal_mul ofReal_sub ofReal_neg ofReal_one ofReal_ne_zero ofReal_eq_zero norm_conj real_smul norm_ofNat exp_ofReal_mul_I_re exp_ofReal_mul_I_im exp_ne_zero exp_add exp_sub I_re I_im I_ne_zero one_re one_im div_ofNat_re div_ofNat_im conj_ofNat mul_conj ofReal_mul ofReal_add ofReal_zero ofReal_div)
open Real (sin cos norm_eq_abs dist_eq pi_pos pi_ne_zero pi_gt_three pi_lt_four sin_neg cos_neg sin_sq_add_cos_sq cos_add_cos cos_two_mul cos_abs strictAntiOn_cos)
section
open Set Metric Filter Topology
open scoped Classical
lemma L7 {z : ℂ} (h : ‖z - 1‖ < 1) :
  z∈Complex.slitPlane:=by
 rw [Complex.mem_slitPlane_iff]
 left
 have hre : |(z - 1).re| ≤ ‖z - 1‖:=abs_re_le_norm (z - 1)
 have h1 : (z - 1).re=z.re - 1:=by simp
 rw [h1] at hre
 have h2 : -(z.re - 1) ≤ |z.re - 1|:=neg_le_abs _
 linarith
lemma L6 {z : ℂ} (hz : z∈Complex.slitPlane) :
  ContinuousAt Complex.log z :=
 (Complex.hasDerivAt_log hz).continuousAt
lemma L68 {a b : ℝ} (hab : a ≤ b) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) :
  ∃ L : ℝ→ℂ,ContinuousOn L (Icc a b)∧∀ t∈Icc a b,exp (L t)=γ t:=by
 by_cases heq : a=b
 ·
  rw [heq] at hab hγ hne ⊢
  refine ⟨fun _ => Complex.log (γ b),continuousOn_const,?_⟩
  intro t ht
  have htb : t=b:=le_antisymm ht.2 ht.1
  rw [htb]
  exact Complex.exp_log (hne b ⟨le_rfl,le_rfl⟩)
 have hlt : a < b:=lt_of_le_of_ne hab heq
 have hj : IsCompact (Icc a b):=isCompact_Icc
 have hb : (Icc a b).Nonempty:=⟨a,left_mem_Icc.mpr hab⟩
 obtain ⟨t₀,ht₀,hmin⟩:=hj.exists_isMinOn hb hγ.norm
 set m : ℝ:=‖γ t₀‖
 have hm : 0 < m:=norm_pos_iff.mpr (hne t₀ ht₀)
 have huc : UniformContinuousOn γ (Icc a b):=hj.uniformContinuousOn_of_continuous hγ
 rw [Metric.uniformContinuousOn_iff] at huc
 obtain ⟨δ,hδ,hδ_spec⟩:=huc m hm
 obtain ⟨N,hN⟩:=exists_nat_gt ((b - a) / δ)
 have hi : 0 < N:=by
  by_contra h0
  have hN0 : N=0:=Nat.eq_zero_of_not_pos h0
  rw [hN0,Nat.cast_zero] at hN
  have : 0 < (b - a) / δ:=div_pos (sub_pos.mpr hlt) hδ
  linarith
 set step : ℝ:=(b - a) / (N : ℝ)
 have h5 : 0 < step:=div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hi)
 have h7 : step < δ:=by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hi)]
  have h1 : (b - a) / δ*δ < (N : ℝ)*δ:=mul_lt_mul_of_pos_right hN hδ
  rw [div_mul_cancel₀ _ hδ.ne'] at h1
  linarith
 let pt : ℕ→ℝ:=fun k => a+(k : ℝ)*step
 have h8 : ∀ k,pt k ≤ pt (k+1):=by
  intro k
  dsimp [pt]
  push_cast
  linarith
 have ha : ∀ k ≤ N,pt k ≤ b:=by
  intro k hk
  dsimp [pt]
  have h1 : (k : ℝ)*step ≤ (N : ℝ)*step :=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) h5.le
  have h2 : (N : ℝ)*step=b - a:=mul_div_cancel₀ _ (Nat.cast_pos.mpr hi).ne'
  linarith
 have hg : pt N=b:=by
  dsimp [pt]
  have h2 : (N : ℝ)*step=b - a:=mul_div_cancel₀ _ (Nat.cast_pos.mpr hi).ne'
  linarith
 have hd : ∀ k ≤ N,pt k∈Icc a b:=by
  intro k hk
  refine ⟨?_,ha k hk⟩
  dsimp [pt]
  have : 0 ≤ (k : ℝ)*step:=mul_nonneg (Nat.cast_nonneg k) h5.le
  linarith
 have h4 : ∀ k < N,∀ t∈Icc (pt k) (pt (k+1)),
   γ t / γ (pt k)∈Complex.slitPlane:=by
  intro k hk t ht
  have htm : t∈Icc a b:=⟨le_trans (hd k hk.le).1 ht.1,le_trans ht.2 (ha (k+1) hk)⟩
  have hn : dist t (pt k) < δ:=by
   rw [dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
   have : pt (k+1) - pt k=step:=by dsimp [pt];push_cast;ring
   linarith [ht.2]
  have hf : ‖γ t - γ (pt k)‖ < m:=by
   simpa [dist_eq_norm] using hδ_spec t htm (pt k) (hd k hk.le) hn
  have hge : m ≤ ‖γ (pt k)‖:=hmin (hd k hk.le)
  apply L7
  have hh : γ (pt k)≠0:=hne (pt k) (hd k hk.le)
  have ho : γ t / γ (pt k) - 1=(γ t - γ (pt k)) / γ (pt k):=by
   field_simp [hh]
  rw [ho,norm_div,div_lt_one (norm_pos_iff.mpr hh)]
  exact lt_of_lt_of_le hf hge
 have hp : ∀ k ≤ N,∃ L : ℝ→ℂ,ContinuousOn L (Icc a (pt k)) ∧
   ∀ t∈Icc a (pt k),exp (L t)=γ t:=by
  intro k
  induction k with
  | zero =>
   intro _
   have hr : pt 0=a:=by simp [pt]
   rw [hr]
   refine ⟨fun _ => Complex.log (γ a),continuousOn_const,?_⟩
   intro t ht
   have hta : t=a:=le_antisymm ht.2 ht.1
   rw [hta]
   exact Complex.exp_log (hne a ⟨le_rfl,hab⟩)
  | succ k ih =>
   intro hk
   obtain ⟨L₀,hL₀_cont,hL₀_exp⟩:=ih (Nat.le_of_succ_le hk)
   let L : ℝ→ℂ:=fun t =>
    if t ≤ pt k then L₀ t else L₀ (pt k)+Complex.log (γ t / γ (pt k))
   have h9 : L₀ (pt k)+Complex.log (γ (pt k) / γ (pt k))=L₀ (pt k):=by
    rw [div_self (hne (pt k) (hd k (Nat.le_of_succ_le hk))),Complex.log_one,add_zero]
   have h3 : ContinuousOn (fun t => L₀ (pt k)+Complex.log (γ t / γ (pt k)))
     (Icc (pt k) (pt (k+1))):=by
    refine continuousOn_const.add ?_
    intro t ht
    have htm : t∈Icc a b :=
     ⟨le_trans (hd k (Nat.le_of_succ_le hk)).1 ht.1,le_trans ht.2 (ha (k+1) hk)⟩
    have hq : ContinuousWithinAt (fun s => γ s / γ (pt k)) (Icc (pt k) (pt (k+1))) t :=
     (hγ.mono (fun s hs => ⟨le_trans (hd k (Nat.le_of_succ_le hk)).1 hs.1,
      le_trans hs.2 (ha (k+1) hk)⟩) t ht).div_const _
    exact (L6 (h4 k hk t ht)).comp_continuousWithinAt
     (f:=fun s => γ s / γ (pt k)) hq
   have hc : Set.EqOn L L₀ (Icc a (pt k)):=by
    intro t ht;simp [L,ht.2]
   have h6 : Set.EqOn L (fun t => L₀ (pt k)+Complex.log (γ t / γ (pt k)))
     (Icc (pt k) (pt (k+1))):=by
    intro t ht
    dsimp [L]
    split_ifs with hle
    ·
     have hu : t=pt k:=le_antisymm hle ht.1
     subst hu
     exact h9.symm
    · rfl
   have he : Icc a (pt (k+1))=Icc a (pt k)∪Icc (pt k) (pt (k+1)):=by
    ext t
    simp only [mem_Icc,mem_union]
    constructor
    ·
     intro ⟨h1,h2⟩
     by_cases hle : t ≤ pt k
     · exact Or.inl ⟨h1,hle⟩
     · exact Or.inr ⟨le_of_not_ge hle,h2⟩
    ·
     rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
     · exact ⟨h1,le_trans h2 (h8 k)⟩
     · exact ⟨le_trans (hd k (Nat.le_of_succ_le hk)).1 h1,h2⟩
   refine ⟨L,?_,?_⟩
   ·
    rw [he]
    have hw : ContinuousOn L (Icc a (pt k)):=hL₀_cont.congr hc
    have hv : ContinuousOn L (Icc (pt k) (pt (k+1))):=h3.congr h6
    exact ContinuousOn.union_of_isClosed hw hv isClosed_Icc isClosed_Icc
   ·
    intro t ht
    rw [he] at ht
    rcases ht with ht1 | ht2
    ·
     rw [hc ht1]
     exact hL₀_exp t ht1
    ·
     rw [h6 ht2,exp_add,hL₀_exp (pt k) ⟨(hd k (Nat.le_of_succ_le hk)).1,le_rfl⟩]
     have hl : γ t / γ (pt k)≠0 :=
      div_ne_zero (hne t ⟨le_trans (hd k (Nat.le_of_succ_le hk)).1 ht2.1,
       le_trans ht2.2 (ha (k+1) hk)⟩)
       (hne (pt k) (hd k (Nat.le_of_succ_le hk)))
     rw [Complex.exp_log hl,mul_div_cancel₀ _ (hne (pt k) (hd k (Nat.le_of_succ_le hk)))]
 simpa [hg] using hp N le_rfl
lemma L50 {a b : ℝ} (hab : a ≤ b) {L₁ L₂ : ℝ→ℂ}
  (h1 : ContinuousOn L₁ (Icc a b)) (h2 : ContinuousOn L₂ (Icc a b))
  (heq : ∀ t∈Icc a b,exp (L₁ t)=exp (L₂ t)) :
  ∃ k : ℤ,∀ t∈Icc a b,L₁ t - L₂ t=(k : ℂ)*(2*Real.pi*I):=by
 have h7 : (2*Real.pi*I : ℂ)≠0:=by
  simp [pi_ne_zero,I_ne_zero]
 let g : ℝ→ℂ:=fun t => (L₁ t - L₂ t) / (2*Real.pi*I)
 have h3 : ContinuousOn g (Icc a b):=(h1.sub h2).div_const _
 have h6 : ∀ t∈Icc a b,∃ k : ℤ,g t=(k : ℂ):=by
  intro t ht
  obtain ⟨k,hk⟩:=(Complex.exp_eq_exp_iff_exists_int).mp (heq t ht)
  refine ⟨k,?_⟩
  dsimp [g]
  rw [show L₁ t - L₂ t=(k : ℂ)*(2*Real.pi*I) by linear_combination hk]
  exact mul_div_cancel_right₀ _ h7
 obtain ⟨k₀,hk₀⟩:=h6 a (left_mem_Icc.mpr hab)
 refine ⟨k₀,?_⟩
 have hc : IsPreconnected (Icc a b):=isPreconnected_Icc
 have hb : IsOpen {z : ℂ | z∈ball (k₀ : ℂ) (1 / 2)}:=isOpen_ball
 have h4 : IsOpen {z : ℂ | ∃ k : ℤ,k≠k₀∧z∈ball (k : ℂ) (1 / 2)}:=by
  have : {z : ℂ | ∃ k : ℤ,k≠k₀∧z∈ball (k : ℂ) (1 / 2)} =
    ⋃ (k : ℤ) (_ : k≠k₀),ball (k : ℂ) (1 / 2):=by
   ext z;simp
  rw [this]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
 have he : g '' Icc a b⊆ball (k₀ : ℂ) (1 / 2):=by
  have h9 : IsPreconnected (g '' Icc a b):=hc.image g h3
  have hf : g '' Icc a b⊆ball (k₀ : ℂ) (1 / 2) ∪
    {z : ℂ | ∃ k : ℤ,k≠k₀∧z∈ball (k : ℂ) (1 / 2)}:=by
   rintro _ ⟨t,ht,rfl⟩
   obtain ⟨k,hk⟩:=h6 t ht
   rw [hk]
   by_cases hkk : k=k₀
   · subst hkk;left;exact mem_ball_self (by norm_num)
   · right;exact ⟨k,hkk,mem_ball_self (by norm_num)⟩
  have h8 : Disjoint (ball (k₀ : ℂ) (1 / 2))
    {z : ℂ | ∃ k : ℤ,k≠k₀∧z∈ball (k : ℂ) (1 / 2)}:=by
   rw [Set.disjoint_left]
   rintro z hz1 ⟨k,hkk,hz2⟩
   have hd : dist (k₀ : ℂ) (k : ℂ) < 1:=by
    calc
      dist (k₀ : ℂ) (k : ℂ) ≤ dist (k₀ : ℂ) z+dist z (k : ℂ):=dist_triangle _ _ _
     _=dist z (k₀ : ℂ)+dist z (k : ℂ):=by rw [dist_comm]
     _ < 1 / 2+1 / 2:=add_lt_add hz1 hz2
     _=1:=by norm_num
   have hd' : (1 : ℝ) ≤ dist (k₀ : ℂ) (k : ℂ):=by
    rw [Complex.dist_eq,show (k₀ : ℂ) - (k : ℂ)=((k₀ - k : ℤ) : ℂ) by push_cast;ring,
     Complex.norm_intCast]
    have hne : k₀ - k≠0:=sub_ne_zero.mpr (Ne.symm hkk)
    have h1 : (1 : ℤ) ≤ |k₀ - k|:=Int.one_le_abs hne
    exact_mod_cast h1
   linarith
  have h0 : (g '' Icc a b∩ball (k₀ : ℂ) (1 / 2)).Nonempty :=
   ⟨(k₀ : ℂ),⟨a,left_mem_Icc.mpr hab,hk₀⟩,mem_ball_self (by norm_num)⟩
  have h5:=h9.subset_left_of_subset_union hb h4 h8 hf h0
  exact h5
 intro t ht
 obtain ⟨k,hk⟩:=h6 t ht
 have hh : (k : ℂ)∈ball (k₀ : ℂ) (1 / 2):=by
  rw [← hk];exact he ⟨t,ht,rfl⟩
 have hg : k=k₀:=by
  by_contra hkk
  have hd : dist (k : ℂ) (k₀ : ℂ) < 1 / 2:=hh
  have hd' : (1 : ℝ) ≤ dist (k : ℂ) (k₀ : ℂ):=by
   rw [Complex.dist_eq,show (k : ℂ) - (k₀ : ℂ)=((k - k₀ : ℤ) : ℂ) by push_cast;ring,
    Complex.norm_intCast]
   have h1 : (1 : ℤ) ≤ |k - k₀|:=Int.one_le_abs (sub_ne_zero.mpr hkk)
   exact_mod_cast h1
  linarith
 subst hg
 have ha : (L₁ t - L₂ t) / (2*Real.pi*I)=(k : ℂ):=hk
 exact (div_eq_iff h7).mp ha
noncomputable def L92 (γ : ℝ→ℂ) (a b : ℝ) : ℂ :=
 if h : a ≤ b∧ContinuousOn γ (Icc a b)∧∀ t∈Icc a b,γ t≠0 then
  let L:=(L68 h.1 h.2.1 h.2.2).choose
  L b - L a
 else 0
lemma L42 {a b : ℝ} (hab : a ≤ b) {γ L : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0)
  (hL : ContinuousOn L (Icc a b)) (hexp : ∀ t∈Icc a b,exp (L t)=γ t) :
  L92 γ a b=L b - L a:=by
 have h1 : a ≤ b∧ContinuousOn γ (Icc a b)∧∀ t∈Icc a b,γ t≠0:=⟨hab,hγ,hne⟩
 rw [L92,dif_pos h1]
 set L₀:=(L68 hab hγ hne).choose
 have h0:=(L68 hab hγ hne).choose_spec
 obtain ⟨k,hk⟩:=L50 hab h0.1 hL (fun t ht => by rw [h0.2 t ht,hexp t ht])
 have ha:=hk a (left_mem_Icc.mpr hab)
 have hb:=hk b (right_mem_Icc.mpr hab)
 linear_combination hb - ha
lemma L84 {a b : ℝ} (hab : a ≤ b) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) :
  exp (L92 γ a b)=γ b / γ a:=by
 obtain ⟨L,hL,hexp⟩:=L68 hab hγ hne
 rw [L42 hab hγ hne hL hexp,exp_sub,
  hexp b (right_mem_Icc.mpr hab),hexp a (left_mem_Icc.mpr hab)]
lemma L63 {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) :
  L92 γ a b=L92 γ a c+L92 γ c b:=by
 have hab : a ≤ b:=le_trans hac hcb
 obtain ⟨L,hL,hexp⟩:=L68 hab hγ hne
 have h1 : Icc a c⊆Icc a b:=Icc_subset_Icc_right hcb
 have h0 : Icc c b⊆Icc a b:=Icc_subset_Icc_left hac
 rw [L42 hab hγ hne hL hexp,
  L42 hac (hγ.mono h1) (fun t ht => hne t (h1 ht)) (hL.mono h1)
   (fun t ht => hexp t (h1 ht)),
  L42 hcb (hγ.mono h0) (fun t ht => hne t (h0 ht)) (hL.mono h0)
   (fun t ht => hexp t (h0 ht))]
 ring
lemma L86 {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ→ℂ}
  (h1 : ContinuousOn γ₁ (Icc a b)) (hn1 : ∀ t∈Icc a b,γ₁ t≠0)
  (h2 : ContinuousOn γ₂ (Icc a b)) (hn2 : ∀ t∈Icc a b,γ₂ t≠0) :
  L92 (fun t => γ₁ t*γ₂ t) a b=L92 γ₁ a b+L92 γ₂ a b:=by
 obtain ⟨L₁,hL1,he1⟩:=L68 hab h1 hn1
 obtain ⟨L₂,hL2,he2⟩:=L68 hab h2 hn2
 have h12 : ContinuousOn (fun t => γ₁ t*γ₂ t) (Icc a b):=h1.mul h2
 have h0 : ContinuousOn (fun t => L₁ t+L₂ t) (Icc a b):=hL1.add hL2
 rw [L42 hab h1 hn1 hL1 he1,
  L42 hab h2 hn2 hL2 he2,
  L42 hab h12 (fun t ht => mul_ne_zero (hn1 t ht) (hn2 t ht))
   h0 (fun t ht => by rw [exp_add,he1 t ht,he2 t ht])]
 ring
lemma L83 {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ→ℂ}
  (h1 : ContinuousOn γ₁ (Icc a b)) (hn1 : ∀ t∈Icc a b,γ₁ t≠0)
  (h2 : ContinuousOn γ₂ (Icc a b)) (hn2 : ∀ t∈Icc a b,γ₂ t≠0) :
  L92 (fun t => γ₁ t / γ₂ t) a b=L92 γ₁ a b - L92 γ₂ a b:=by
 obtain ⟨L₁,hL1,he1⟩:=L68 hab h1 hn1
 obtain ⟨L₂,hL2,he2⟩:=L68 hab h2 hn2
 have h12 : ContinuousOn (fun t => γ₁ t / γ₂ t) (Icc a b):=h1.div h2 hn2
 have h0 : ContinuousOn (fun t => L₁ t - L₂ t) (Icc a b):=hL1.sub hL2
 rw [L42 hab h1 hn1 hL1 he1,
  L42 hab h2 hn2 hL2 he2,
  L42 hab h12 (fun t ht => div_ne_zero (hn1 t ht) (hn2 t ht))
   h0 (fun t ht => by rw [exp_sub,he1 t ht,he2 t ht])]
 ring
lemma L77 {a b : ℝ} (hab : a ≤ b) {c : ℂ} (hc : c≠0) :
  L92 (fun _ => c) a b=0:=by
 rw [L42 hab continuousOn_const (fun _ _ => hc) continuousOn_const
  (fun _ _ => Complex.exp_log hc)]
 ring
lemma L60 {a b : ℝ} (hab : a ≤ b) {c : ℂ} (hc : c≠0) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) :
  L92 (fun t => c*γ t) a b=L92 γ a b:=by
 rw [L86 hab continuousOn_const (fun _ _ => hc) hγ hne,L77 hab hc,zero_add]
lemma L71 {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b')
  {γ : ℝ→ℂ} {φ : ℝ→ℝ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0)
  (hφ : ContinuousOn φ (Icc a' b')) (hmaps : MapsTo φ (Icc a' b') (Icc a b))
  (ha : φ a'=a) (hb : φ b'=b) :
  L92 (γ ∘ φ) a' b'=L92 γ a b:=by
 obtain ⟨L,hL,hexp⟩:=L68 hab hγ hne
 rw [L42 hab hγ hne hL hexp,
  L42 hab' (hγ.comp hφ hmaps) (fun t ht => hne _ (hmaps ht))
   (hL.comp hφ hmaps) (fun t ht => hexp _ (hmaps ht))]
 simp [ha,hb]
lemma L69 {a b : ℝ} (hab : a ≤ b) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) :
  L92 (fun t => γ (a+b - t)) a b=-L92 γ a b:=by
 obtain ⟨L,hL,hexp⟩:=L68 hab hγ hne
 have h4 : MapsTo (fun t => a+b - t) (Icc a b) (Icc a b):=by
  intro t ⟨h1,h2⟩;exact ⟨by linarith,by linarith⟩
 have hφ : ContinuousOn (fun t => a+b - t) (Icc a b) :=
  (continuous_const.sub continuous_id).continuousOn
 have h0 : ContinuousOn (fun t => γ (a+b - t)) (Icc a b):=hγ.comp hφ h4
 have h3 : ContinuousOn (fun t => L (a+b - t)) (Icc a b):=hL.comp hφ h4
 rw [L42 hab hγ hne hL hexp,
  L42 hab h0 (fun t ht => hne _ (h4 ht))
   h3 (fun t ht => hexp _ (h4 ht))]
 simp only [add_sub_cancel_left,add_sub_cancel_right]
 ring
lemma L25 {S : Type*} [TopologicalSpace S] {a b : ℝ} (hab : a ≤ b)
  {H : S × ℝ→ℂ} {s₀ : S}
  (hH : ∀ t∈Icc a b,ContinuousAt H (s₀,t))
  (hne : ∀ t∈Icc a b,H (s₀,t)≠0)
  (hcont_near : ∀ᶠ s in 𝓝 s₀,ContinuousOn (fun t => H (s,t)) (Icc a b)) :
  ContinuousAt (fun s => L92 (fun t => H (s,t)) a b) s₀:=by
 by_cases heq : a=b
 ·
  subst heq
  have hf : (fun s => L92 (fun t => H (s,t)) a a) =ᶠ[𝓝 s₀] fun _ => 0:=by
   filter_upwards [hcont_near] with s hs
   by_cases hs0 : H (s,a)=0
   ·
    rw [L92,dif_neg]
    intro h;exact h.2.2 a ⟨le_rfl,le_rfl⟩ hs0
   ·
    rw [L42 le_rfl hs (fun t ht => by
       have : t=a:=le_antisymm ht.2 ht.1;subst this;exact hs0)
     continuousOn_const (fun t ht => by
       have : t=a:=le_antisymm ht.2 ht.1;subst this;exact Complex.exp_log hs0)]
    ring
  exact continuousAt_const.congr hf.symm
 have hlt : a < b:=lt_of_le_of_ne hab heq
 have hc : ∀ t∈Icc a b,∃ U∈𝓝 s₀,∃ r > 0,
   ∀ s∈U,∀ t₁∈ball t r,∀ t₂∈ball t r,
    H (s,t₁)≠0∧H (s,t₁) / H (s,t₂)∈Complex.slitPlane:=by
  intro t ht
  have hne_t : H (s₀,t)≠0:=hne t ht
  set r₀:=‖H (s₀,t)‖ / 3
  have hp : 0 < r₀:=div_pos (norm_pos_iff.mpr hne_t) (by norm_num)
  have hv : {p : S × ℝ | ‖H p - H (s₀,t)‖ < r₀}∈𝓝 (s₀,t):=by
   have hm : IsOpen (ball (H (s₀,t)) r₀):=isOpen_ball
   have hA : H (s₀,t)∈ball (H (s₀,t)) r₀:=mem_ball_self hp
   simpa [Set.preimage,Metric.mem_ball,dist_eq_norm] using
    (hH t ht).preimage_mem_nhds (hm.mem_nhds hA)
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hv
  obtain ⟨U,hU,V,hV,hUV⟩:=hv
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hV
  refine ⟨U,hU,r,hr,?_⟩
  intro s hs t₁ ht₁ t₂ ht₂
  have h1 : ‖H (s,t₁) - H (s₀,t)‖ < r₀:=hUV ⟨hs,hball ht₁⟩
  have h2 : ‖H (s,t₂) - H (s₀,t)‖ < r₀:=hUV ⟨hs,hball ht₂⟩
  have ha : 2*r₀ < ‖H (s,t₁)‖:=by
   have : ‖H (s₀,t)‖ - ‖H (s,t₁)‖ ≤ ‖H (s₀,t) - H (s,t₁)‖:=norm_sub_norm_le _ _
   rw [norm_sub_rev] at this
   dsimp [r₀] at *;linarith
  have hg : 2*r₀ < ‖H (s,t₂)‖:=by
   have : ‖H (s₀,t)‖ - ‖H (s,t₂)‖ ≤ ‖H (s₀,t) - H (s,t₂)‖:=norm_sub_norm_le _ _
   rw [norm_sub_rev] at this
   dsimp [r₀] at *;linarith
  have hz : H (s,t₁)≠0:=norm_pos_iff.mp (by linarith)
  have hB : H (s,t₂)≠0:=norm_pos_iff.mp (by linarith)
  refine ⟨hz,L7 ?_⟩
  have hy : H (s,t₁) / H (s,t₂) - 1=(H (s,t₁) - H (s,t₂)) / H (s,t₂):=by
   field_simp [hB]
  rw [hy,norm_div,div_lt_one (norm_pos_iff.mpr hB)]
  have hh : ‖H (s,t₁) - H (s,t₂)‖ < 2*r₀:=by
   calc
      ‖H (s,t₁) - H (s,t₂)‖
    =‖(H (s,t₁) - H (s₀,t)) - (H (s,t₂) - H (s₀,t))‖:=by ring_nf
    _ ≤ ‖H (s,t₁) - H (s₀,t)‖+‖H (s,t₂) - H (s₀,t)‖:=norm_sub_le _ _
    _ < r₀+r₀:=add_lt_add h1 h2
    _=2*r₀:=by ring
  exact lt_trans hh hg
 choose U hU r hr hspec using hc
 have hD : Icc a b⊆⋃ t : Icc a b,ball t.1 (r t.1 t.2):=fun t ht =>
  mem_iUnion.mpr ⟨⟨t,ht⟩,mem_ball_self (hr t ht)⟩
 obtain ⟨F,hF⟩:=isCompact_Icc.elim_finite_subcover
  (fun t : Icc a b => ball t.1 (r t.1 t.2)) (fun _ => isOpen_ball) hD
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric isCompact_Icc
  (ι:=F) (c:=fun t => ball t.1.1 (r t.1.1 t.1.2))
  (fun _ => isOpen_ball) (by
   intro x hx
   obtain ⟨t,htF,hxt⟩:=mem_iUnion₂.mp (hF hx)
   exact mem_iUnion.mpr ⟨⟨t,htF⟩,hxt⟩)
 obtain ⟨N,hN⟩:=exists_nat_gt ((b - a) / δ)
 have ho : 0 < N:=by
  by_contra h0
  have hN0 : N=0:=Nat.eq_zero_of_not_pos h0
  rw [hN0,Nat.cast_zero] at hN
  linarith [div_pos (sub_pos.mpr hlt) hδ]
 set step : ℝ:=(b - a) / (N : ℝ)
 have h3 : 0 < step:=div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr ho)
 have h5 : step < δ:=by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr ho)]
  have h1 : (b - a) / δ*δ < (N : ℝ)*δ:=mul_lt_mul_of_pos_right hN hδ
  rw [div_mul_cancel₀ _ hδ.ne'] at h1
  linarith
 let pt : ℕ→ℝ:=fun k => a+(k : ℝ)*step
 have h6 : ∀ k,pt k ≤ pt (k+1):=by intro k;dsimp [pt];push_cast;linarith
 have hi : pt N=b:=by
  dsimp [pt];rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr ho).ne'];ring
 have h9 : ∀ k ≤ N,pt k∈Icc a b:=by
  intro k hk
  refine ⟨by dsimp [pt];linarith [mul_nonneg (Nat.cast_nonneg k) h3.le],?_⟩
  dsimp [pt]
  have h1 : (k : ℝ)*step ≤ (N : ℝ)*step :=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) h3.le
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr ho).ne'] at h1
  linarith
 set W : Set S:=⋂ t∈F,U t.1 t.2
 have hW : W∈𝓝 s₀:=(Filter.biInter_finset_mem F).mpr fun t _ => hU t.1 t.2
 have hC : ∀ k < N,∃ t₀ : F,Icc (pt k) (pt (k+1))⊆ball t₀.1.1 (r t₀.1.1 t₀.1.2):=by
  intro k hk
  obtain ⟨t₀,ht₀⟩:=hleb (pt k) (h9 k hk.le)
  refine ⟨t₀,fun t ht => ht₀ ?_⟩
  rw [Metric.mem_ball,dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have : pt (k+1) - pt k=step:=by dsimp [pt];push_cast;ring
  linarith [ht.2]
 have h7 : ∀ᶠ s in 𝓝 s₀,L92 (fun t => H (s,t)) a b =
   ∑ k∈Finset.range N,Complex.log (H (s,pt (k+1)) / H (s,pt k)):=by
  filter_upwards [hW,hcont_near] with s hsW hscont
  have hu : ∀ t∈Icc a b,H (s,t)≠0:=by
   intro t ht
   obtain ⟨t₀,ht₀F,hxt₀⟩:=mem_iUnion₂.mp (hF ht)
   exact (hspec t₀.1 t₀.2 s (mem_iInter₂.mp hsW t₀ ht₀F) t hxt₀ t hxt₀).1
  have hd : ∀ k < N,L92 (fun t => H (s,t)) (pt k) (pt (k+1)) =
    Complex.log (H (s,pt (k+1)) / H (s,pt k)):=by
   intro k hk
   obtain ⟨t₀,ht₀⟩:=hC k hk
   have hsU : s∈U t₀.1.1 t₀.1.2:=mem_iInter₂.mp hsW t₀.1 t₀.2
   have hsub : Icc (pt k) (pt (k+1))⊆Icc a b :=
    fun t ht => ⟨le_trans (h9 k hk.le).1 ht.1,le_trans ht.2 (h9 (k+1) hk).2⟩
   let L : ℝ→ℂ:=fun t => Complex.log (H (s,pt k))+Complex.log (H (s,t) / H (s,pt k))
   have h8 : ContinuousOn L (Icc (pt k) (pt (k+1))):=by
    refine continuousOn_const.add ?_
    intro t ht
    have hq : ContinuousWithinAt (fun u => H (s,u) / H (s,pt k))
       (Icc (pt k) (pt (k+1))) t :=
     ((hscont.mono hsub) t ht).div_const _
    have hslit:=(hspec t₀.1.1 t₀.1.2 s hsU t (ht₀ ht) (pt k)
     (ht₀ (left_mem_Icc.mpr (h6 k)))).2
    exact (L6 hslit).comp_continuousWithinAt
     (f:=fun u => H (s,u) / H (s,pt k)) hq
   have he : ∀ t∈Icc (pt k) (pt (k+1)),exp (L t)=H (s,t):=by
    intro t ht
    dsimp [L]
    have hl:=hu (pt k) (h9 k hk.le)
    have hne_t:=hu t (hsub ht)
    rw [exp_add,Complex.exp_log hl,Complex.exp_log (div_ne_zero hne_t hl),
     mul_div_cancel₀ _ hl]
   rw [L42 (h6 k) (hscont.mono hsub) (fun t ht => hu t (hsub ht))
    h8 he]
   dsimp [L]
   rw [div_self (hu (pt k) (h9 k hk.le)),Complex.log_one]
   ring
  have hE : ∀ n ≤ N,L92 (fun t => H (s,t)) a (pt n) =
    ∑ k∈Finset.range n,Complex.log (H (s,pt (k+1)) / H (s,pt k)):=by
   intro n
   induction n with
   | zero =>
    intro _
    have h0 : pt 0=a:=by simp [pt]
    rw [h0,Finset.sum_range_zero]
    rw [L42 le_rfl (hscont.mono (by simp [hab]))
     (fun t ht => hu t ⟨ht.1,le_trans ht.2 hab⟩) continuousOn_const
     (fun t ht => by
       have hta : t=a:=le_antisymm ht.2 ht.1;rw [hta]
       exact Complex.exp_log (hu a (left_mem_Icc.mpr hab)))]
    ring
   | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ,← ih (Nat.le_of_succ_le hn),← hd n hn]
    have hsub : Icc a (pt (n+1))⊆Icc a b:=Icc_subset_Icc_right (h9 (n+1) hn).2
    exact L63 (h9 n (Nat.le_of_succ_le hn)).1 (h6 n)
     (hscont.mono hsub) (fun t ht => hu t (hsub ht))
  simpa [hi] using hE N le_rfl
 refine ContinuousAt.congr ?_ (h7.mono fun _ h => h.symm)
 have h4 : ∀ (F' : Finset ℕ),(∀ k∈F',k < N) →
   ContinuousAt (fun s => ∑ k∈F',Complex.log (H (s,pt (k+1)) / H (s,pt k))) s₀:=by
  intro F'
  refine Finset.induction_on F' (fun _ => by simpa using continuousAt_const) ?_
  intro k F' hkF ih hltF
  simp only [Finset.sum_insert hkF]
  have hkN : k < N:=hltF k (Finset.mem_insert_self k F')
  obtain ⟨t₀,ht₀⟩:=hC k hkN
  have hb : s₀∈U t₀.1.1 t₀.1.2:=mem_of_mem_nhds (hU t₀.1.1 t₀.1.2)
  have hslit:=(hspec t₀.1.1 t₀.1.2 s₀ hb (pt (k+1)) (ht₀ (right_mem_Icc.mpr (h6 k)))
   (pt k) (ht₀ (left_mem_Icc.mpr (h6 k)))).2
  have h1 : ContinuousAt (fun s => H (s,pt (k+1))) s₀ :=
   ContinuousAt.comp (g:=H) (f:=fun s => (s,pt (k+1)))
    (hH (pt (k+1)) (h9 (k+1) hkN)) (continuousAt_id.prodMk continuousAt_const)
  have h2 : ContinuousAt (fun s => H (s,pt k)) s₀ :=
   ContinuousAt.comp (g:=H) (f:=fun s => (s,pt k))
    (hH (pt k) (h9 k hkN.le)) (continuousAt_id.prodMk continuousAt_const)
  have hw : ContinuousAt (fun s => Complex.log (H (s,pt (k+1)) / H (s,pt k))) s₀ :=
   ContinuousAt.comp (g:=Complex.log) (f:=fun s => H (s,pt (k+1)) / H (s,pt k))
    (L6 hslit)
    (h1.div h2 (hne (pt k) (h9 k hkN.le)))
  exact hw.add (ih fun j hj => hltF j (Finset.mem_insert_of_mem hj))
 exact h4 (Finset.range N) (fun _ hk => Finset.mem_range.mp hk)
lemma L30 {a b : ℝ} (hab : a ≤ b) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) (hloop : γ a=γ b) :
  ∃ n : ℤ,L92 γ a b=(n : ℂ)*(2*Real.pi*I):=by
 have h0 : exp (L92 γ a b)=exp 0:=by
  rw [L84 hab hγ hne,hloop,div_self (hne b (right_mem_Icc.mpr hab)),Complex.exp_zero]
 obtain ⟨n,hn⟩:=(Complex.exp_eq_exp_iff_exists_int).mp h0
 exact ⟨n,by simpa using hn⟩
noncomputable def L89 (γ : ℝ→ℂ) (a b : ℝ) : ℤ :=
 if h : a ≤ b∧ContinuousOn γ (Icc a b)∧(∀ t∈Icc a b,γ t≠0)∧γ a=γ b then
  (L30 h.1 h.2.1 h.2.2.1 h.2.2.2).choose
 else 0
lemma L76 {a b : ℝ} (hab : a ≤ b) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) (hloop : γ a=γ b) :
  L92 γ a b=(L89 γ a b : ℂ)*(2*Real.pi*I):=by
 have h0 : a ≤ b∧ContinuousOn γ (Icc a b)∧(∀ t∈Icc a b,γ t≠0)∧γ a=γ b :=
  ⟨hab,hγ,hne,hloop⟩
 rw [L89,dif_pos h0]
 exact (L30 hab hγ hne hloop).choose_spec
lemma L66 {a b : ℝ} (hab : a ≤ b) {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0) (hloop : γ a=γ b)
  (n : ℤ) :
  L89 γ a b=n↔L92 γ a b=(n : ℂ)*(2*Real.pi*I):=by
 have h0 : (2*Real.pi*I : ℂ)≠0:=by
  simp [pi_ne_zero,I_ne_zero]
 rw [L76 hab hγ hne hloop]
 constructor
 · intro h;rw [h]
 ·
  intro h
  have h1 : (L89 γ a b : ℂ)=(n : ℂ):=mul_right_cancel₀ h0 h
  exact Int.cast_injective h1
lemma L22 {a b : ℝ} (hab : a ≤ b) {γ L : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t∈Icc a b,γ t≠0)
  (hL : ContinuousOn L (Icc a b)) (hexp : ∀ t∈Icc a b,exp (L t)=γ t)
  (hLeq : L a=L b) :
  L89 γ a b=0:=by
 have h0 : γ a=γ b:=by
  rw [← hexp a (left_mem_Icc.mpr hab),← hexp b (right_mem_Icc.mpr hab),hLeq]
 rw [L66 hab hγ hne h0 0,L42 hab hγ hne hL hexp,hLeq]
 simp
lemma L65 {r : ℝ} (hr : 0 < r) :
  L89 (fun t : ℝ => (r : ℂ)*exp (2*Real.pi*I*t)) 0 1=1:=by
 let γ : ℝ→ℂ:=fun t => (r : ℂ)*exp (2*Real.pi*I*t)
 let L : ℝ→ℂ:=fun t => Complex.log (r : ℂ)+2*Real.pi*I*t
 have hγ : ContinuousOn γ (Icc 0 1):=by fun_prop
 have hne : ∀ t∈Icc (0 : ℝ) 1,γ t≠0:=fun t _ =>
  mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
 have h0 : γ 0=γ 1:=by
  dsimp [γ]
  simp [Complex.exp_two_pi_mul_I]
 have hL : ContinuousOn L (Icc 0 1):=by fun_prop
 have h1 : ∀ t∈Icc (0 : ℝ) 1,exp (L t)=γ t:=by
  intro t _
  dsimp [L,γ]
  rw [exp_add,Complex.exp_log (ofReal_ne_zero.mpr hr.ne')]
 rw [L66 zero_le_one hγ hne h0 1,
  L42 zero_le_one hγ hne hL h1]
 dsimp [L]
 ring
lemma L14 {a b : ℝ} (hab : a ≤ b) {γ : ℝ→ℂ} {u : ℂ} (hu : u≠0)
  (hγ : ContinuousOn γ (Icc a b)) (hloop : γ a=γ b)
  (hslit : ∀ t∈Icc a b,u*γ t∈Complex.slitPlane) :
  L89 γ a b=0:=by
 have hne : ∀ t∈Icc a b,γ t≠0:=by
  intro t ht h0
  have hs:=hslit t ht
  rw [h0,mul_zero] at hs
  exact Complex.zero_notMem_slitPlane hs
 let L : ℝ→ℂ:=fun t => Complex.log (u*γ t) - Complex.log u
 have hL : ContinuousOn L (Icc a b):=by
  refine ContinuousOn.sub ?_ continuousOn_const
  intro t ht
  exact (L6 (hslit t ht)).comp_continuousWithinAt
   (f:=fun s => u*γ s)
   ((continuousWithinAt_const (b:=u)).mul (hγ t ht))
 have h1 : ∀ t∈Icc a b,exp (L t)=γ t:=by
  intro t ht
  dsimp [L]
  rw [exp_sub,Complex.exp_log (mul_ne_zero hu (hne t ht)),Complex.exp_log hu,
   mul_div_cancel_left₀ _ hu]
 exact L22 hab hγ hne hL h1 (by dsimp [L];rw [hloop])
lemma L35 {S : Type*} [TopologicalSpace S] {a b : ℝ} (hab : a ≤ b)
  {H : S × ℝ→ℂ} {s₀ : S}
  (hH : ∀ t∈Icc a b,ContinuousAt H (s₀,t))
  (hne : ∀ t∈Icc a b,H (s₀,t)≠0)
  (hnear : ∀ᶠ s in 𝓝 s₀,ContinuousOn (fun t => H (s,t)) (Icc a b) ∧
   (∀ t∈Icc a b,H (s,t)≠0)∧H (s,a)=H (s,b)) :
  ∀ᶠ s in 𝓝 s₀,L89 (fun t => H (s,t)) a b=L89 (fun t => H (s₀,t)) a b:=by
 have h3:=L25 hab hH hne (hnear.mono fun _ h => h.1)
 have h2 : ∀ᶠ s in 𝓝 s₀,
   ‖L92 (fun t => H (s,t)) a b - L92 (fun t => H (s₀,t)) a b‖ < Real.pi:=by
  simpa [dist_eq_norm] using h3.eventually (Metric.ball_mem_nhds _ pi_pos)
 have h1:=hnear.self_of_nhds
 filter_upwards [hnear,h2] with s hs hdist
 rw [L76 hab hs.1 hs.2.1 hs.2.2,
  L76 hab h1.1 h1.2.1 h1.2.2] at hdist
 set n1:=L89 (fun t => H (s,t)) a b
 set n0:=L89 (fun t => H (s₀,t)) a b
 have h4 : (n1 : ℂ)*(2*Real.pi*I) - (n0 : ℂ)*(2*Real.pi*I) =
   ((n1 - n0 : ℤ) : ℂ)*(2*Real.pi*I):=by push_cast;ring
 rw [h4,norm_mul,Complex.norm_intCast,norm_mul,norm_mul,Complex.norm_I,mul_one,
  norm_ofNat,norm_real,norm_eq_abs,abs_of_pos pi_pos] at hdist
 have h0 : |n1 - n0|=0:=by
  by_contra hne0
  have h5 : (1 : ℝ) ≤ |((n1 - n0 : ℤ) : ℝ)|:=by
   rw [← Int.cast_abs]
   exact_mod_cast Int.one_le_abs (abs_ne_zero.mp hne0)
  nlinarith [pi_pos]
 exact sub_eq_zero.mp (abs_eq_zero.mp h0)
lemma L54 {a b : ℝ} (hab : a ≤ b) {H : ℝ × ℝ→ℂ}
  (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc a b))
  (hne : ∀ s∈Icc (0 : ℝ) 1,∀ t∈Icc a b,H (s,t)≠0)
  (hloop : ∀ s∈Icc (0 : ℝ) 1,H (s,a)=H (s,b)) :
  L89 (fun t => H (0,t)) a b=L89 (fun t => H (1,t)) a b:=by
 let v0 : ℝ→ℝ:=fun t => max a (min b t)
 have h0 : ∀ t,v0 t∈Icc a b:=by
  intro t
  refine ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
 have hclamp_eq : ∀ t∈Icc a b,v0 t=t:=by
  intro t ⟨h1,h2⟩
  simp [v0,min_eq_right h2,max_eq_right h1]
 let H' : Icc (0 : ℝ) 1 × ℝ→ℂ:=fun p => H (p.1.1,v0 p.2)
 have h3 : Continuous H':=by
  have h8 : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1.1,v0 p.2)) :=
   (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))
  refine hH.comp_continuous h8 fun p => ⟨p.1.2,h0 p.2⟩
 let f : Icc (0 : ℝ) 1→ℤ:=fun s => L89 (fun t => H' (s,t)) a b
 have h5 : IsLocallyConstant f:=by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s₀
  have h1 : ∀ t∈Icc a b,ContinuousAt H' (s₀,t):=fun t _ => h3.continuousAt
  have h2 : ∀ t∈Icc a b,H' (s₀,t)≠0:=fun t ht => by
   dsimp [H'];rw [hclamp_eq t ht];exact hne s₀.1 s₀.2 t ht
  have h6 : ∀ᶠ s in 𝓝 s₀,ContinuousOn (fun t => H' (s,t)) (Icc a b) ∧
    (∀ t∈Icc a b,H' (s,t)≠0)∧H' (s,a)=H' (s,b):=by
   refine Filter.Eventually.of_forall fun s => ?_
   refine ⟨(h3.comp (continuous_const.prodMk continuous_id)).continuousOn,?_,?_⟩
   · intro t ht;dsimp [H'];rw [hclamp_eq t ht];exact hne s.1 s.2 t ht
   ·
    dsimp [H'];rw [hclamp_eq a (left_mem_Icc.mpr hab),hclamp_eq b (right_mem_Icc.mpr hab)]
    exact hloop s.1 s.2
  exact L35 hab h1 h2 h6
 have : ConnectedSpace (Icc (0 : ℝ) 1) :=
  isConnected_iff_connectedSpace.mp (isConnected_Icc (a:=(0 : ℝ)) (b:=1) zero_le_one)
 have h01:=h5.apply_eq_of_isPreconnected isPreconnected_univ
  (mem_univ (⟨0,left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1))
  (mem_univ (⟨1,right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1))
 have h4 : ∀ s : Icc (0 : ℝ) 1,
   L89 (fun t => H' (s,t)) a b=L89 (fun t => H (s.1,t)) a b:=by
  intro s
  have hHc : ContinuousOn (fun t => H (s.1,t)) (Icc a b) :=
   hH.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨s.2,ht⟩
  have h7 : ContinuousOn (fun t => H' (s,t)) (Icc a b) :=
   (h3.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hn1:=fun t ht => hne s.1 s.2 t ht
  have hn2 : ∀ t∈Icc a b,H' (s,t)≠0:=fun t ht => by
   dsimp [H'];rw [hclamp_eq t ht];exact hn1 t ht
  have hl1:=hloop s.1 s.2
  have hl2 : H' (s,a)=H' (s,b):=by
   dsimp [H'];rw [hclamp_eq a (left_mem_Icc.mpr hab),hclamp_eq b (right_mem_Icc.mpr hab)]
   exact hl1
  rw [L66 hab h7 hn2 hl2 (L89 (fun t => H (s.1,t)) a b)]
  obtain ⟨L,hL,hexp⟩:=L68 hab hHc hn1
  rw [L42 hab h7 hn2 hL (fun t ht => by
    dsimp [H'];rw [hclamp_eq t ht];exact hexp t ht),
  ←L42 hab hHc hn1 hL hexp,
   L76 hab hHc hn1 hl1]
 simpa [f,h4] using h01
lemma L73 {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ→ℂ}
  (h1 : ContinuousOn γ₁ (Icc a b)) (hn1 : ∀ t∈Icc a b,γ₁ t≠0) (hl1 : γ₁ a=γ₁ b)
  (heq : Set.EqOn γ₁ γ₂ (Icc a b)) :
  L89 γ₁ a b=L89 γ₂ a b:=by
 have h2 : ContinuousOn γ₂ (Icc a b):=h1.congr (fun t ht => (heq ht).symm)
 have hn2 : ∀ t∈Icc a b,γ₂ t≠0:=fun t ht => by rw [← heq ht];exact hn1 t ht
 have hl2 : γ₂ a=γ₂ b:=by
  rw [← heq (left_mem_Icc.mpr hab),← heq (right_mem_Icc.mpr hab),hl1]
 rw [L66 hab h1 hn1 hl1 (L89 γ₂ a b)]
 obtain ⟨L,hL,hexp⟩:=L68 hab h2 hn2
 rw [L42 hab h1 hn1 hL (fun t ht => by rw [heq ht,hexp t ht]),
 ←L42 hab h2 hn2 hL hexp,
  L76 hab h2 hn2 hl2]
lemma L81 {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ→ℂ}
  (h1 : ContinuousOn γ₁ (Icc a b)) (hn1 : ∀ t∈Icc a b,γ₁ t≠0) (hl1 : γ₁ a=γ₁ b)
  (h2 : ContinuousOn γ₂ (Icc a b)) (hn2 : ∀ t∈Icc a b,γ₂ t≠0) (hl2 : γ₂ a=γ₂ b) :
  L89 (fun t => γ₁ t*γ₂ t) a b=L89 γ₁ a b+L89 γ₂ a b:=by
 have h12 : ContinuousOn (fun t => γ₁ t*γ₂ t) (Icc a b):=h1.mul h2
 rw [L66 hab h12 (fun t ht => mul_ne_zero (hn1 t ht) (hn2 t ht))
  (by rw [hl1,hl2])]
 rw [L86 hab h1 hn1 h2 hn2,L76 hab h1 hn1 hl1,
  L76 hab h2 hn2 hl2]
 push_cast;ring
lemma L79 {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ→ℂ}
  (h1 : ContinuousOn γ₁ (Icc a b)) (hn1 : ∀ t∈Icc a b,γ₁ t≠0) (hl1 : γ₁ a=γ₁ b)
  (h2 : ContinuousOn γ₂ (Icc a b)) (hn2 : ∀ t∈Icc a b,γ₂ t≠0) (hl2 : γ₂ a=γ₂ b) :
  L89 (fun t => γ₁ t / γ₂ t) a b=L89 γ₁ a b - L89 γ₂ a b:=by
 have h12 : ContinuousOn (fun t => γ₁ t / γ₂ t) (Icc a b):=h1.div h2 hn2
 rw [L66 hab h12 (fun t ht => div_ne_zero (hn1 t ht) (hn2 t ht))
  (by rw [hl1,hl2])]
 rw [L83 hab h1 hn1 h2 hn2,L76 hab h1 hn1 hl1,
  L76 hab h2 hn2 hl2]
 push_cast;ring
lemma L12 (c : ℂ) (R : ℝ) :
  IsPathConnected (closedBall c R)ᶜ:=by
 by_cases hR : R < 0
 ·
  have h5 : (closedBall c R)ᶜ=Set.univ:=by
   ext z
   simp only [mem_compl_iff,mem_closedBall,mem_univ,iff_true,not_le]
   exact lt_of_lt_of_le hR dist_nonneg
  rw [h5]
  exact isPathConnected_univ
 push Not at hR
 set r₁ : ℝ:=R+1
 have hr1 : R < r₁:=by linarith
 have h6 : c+(r₁ : ℂ)∈(closedBall c R)ᶜ:=by
  simp only [mem_compl_iff,mem_closedBall,dist_self_add_left,norm_real,
   norm_eq_abs,not_le]
  rw [abs_of_pos (by linarith : 0 < r₁)]
  exact hr1
 refine ⟨c+(r₁ : ℂ),h6,?_⟩
 intro y hy
 simp only [mem_compl_iff,mem_closedBall,not_le] at hy
 set r₂ : ℝ:=‖y - c‖
 have hr2 : R < r₂:=by simpa [r₂,dist_eq_norm] using hy
 have h4 : y - c≠0:=norm_pos_iff.mp (by linarith)
 set θ : ℝ:=Complex.arg (y - c)
 have h0 : c+(r₂ : ℂ)*exp ((θ : ℂ)*I)=y:=by
  have h:=Complex.norm_mul_exp_arg_mul_I (y - c)
  dsimp [r₂,θ]
  rw [h];ring
 let γ : unitInterval→ℂ:=fun t =>
  c+(((1 - (t : ℝ))*r₁+(t : ℝ)*r₂ : ℝ) : ℂ)*exp (((t : ℝ)*θ : ℝ)*I)
 refine ⟨⟨⟨γ,by fun_prop⟩,?_,?_⟩,?_⟩
 · dsimp [γ];simp
 · dsimp [γ];simpa using h0
 ·
  intro t
  simp only [mem_compl_iff,mem_closedBall,not_le]
  dsimp [γ]
  rw [dist_self_add_left,norm_mul,norm_real,norm_eq_abs,
   norm_exp_ofReal_mul_I,mul_one]
  have h3 : R < (1 - (t : ℝ))*r₁+(t : ℝ)*r₂:=by
   have ht0 : 0 ≤ (t : ℝ):=t.2.1
   have ht1 : 0 ≤ 1 - (t : ℝ):=sub_nonneg.mpr t.2.2
   have h7 : min r₁ r₂ ≤ (1 - (t : ℝ))*r₁+(t : ℝ)*r₂:=by
    have h1 : min r₁ r₂ ≤ r₁:=min_le_left _ _
    have h2 : min r₁ r₂ ≤ r₂:=min_le_right _ _
    nlinarith
   exact lt_of_lt_of_le (lt_min hr1 hr2) h7
  rw [abs_of_pos (by linarith)]
  exact h3
lemma L16 (c : ℂ) (R : ℝ) :
  IsPreconnected (closedBall c R)ᶜ :=
 (L12 c R).isConnected.isPreconnected
theorem L49 {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
  (ha : a ∉ K) (hb : b ∉ K)
  (hlog : ∃ g : ℂ→ℂ,ContinuousOn g K∧∀ z∈K,exp (g z)=(z - a) / (z - b)) :
  connectedComponentIn Kᶜ a=connectedComponentIn Kᶜ b:=by
 by_contra hneq
 obtain ⟨R₀,hR₀⟩:=hK.isBounded.subset_closedBall (0 : ℂ)
 have h4 : (closedBall (0 : ℂ) R₀)ᶜ⊆Kᶜ:=compl_subset_compl.mpr hR₀
 have h3 : Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
   Bornology.IsBounded (connectedComponentIn Kᶜ b):=by
  by_contra hboth
  push Not at hboth
  have hV : ∀ x∈Kᶜ,¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) →
    (connectedComponentIn Kᶜ x∩(closedBall (0 : ℂ) R₀)ᶜ).Nonempty:=by
   intro x _ hunb
   by_contra hempty
   rw [Set.not_nonempty_iff_eq_empty] at hempty
   have hsub : connectedComponentIn Kᶜ x⊆closedBall (0 : ℂ) R₀:=by
    intro z hz
    by_contra hz'
    have : z∈connectedComponentIn Kᶜ x∩(closedBall (0 : ℂ) R₀)ᶜ:=⟨hz,hz'⟩
    rw [hempty] at this
    exact this
   exact hunb (isBounded_closedBall.subset hsub)
  obtain ⟨za,hza1,hza2⟩:=hV a ha hboth.1
  obtain ⟨zb,hzb1,hzb2⟩:=hV b hb hboth.2
  have hS:=L16 (0 : ℂ) R₀
  have hca : (closedBall (0 : ℂ) R₀)ᶜ⊆connectedComponentIn Kᶜ a:=by
   have h1 : connectedComponentIn Kᶜ a=connectedComponentIn Kᶜ za :=
    connectedComponentIn_eq hza1
   rw [h1]
   exact hS.subset_connectedComponentIn hza2 h4
  have hi : zb∈connectedComponentIn Kᶜ a:=hca hzb2
  have hF : connectedComponentIn Kᶜ a=connectedComponentIn Kᶜ b:=by
   have h1 : connectedComponentIn Kᶜ a=connectedComponentIn Kᶜ zb :=
    connectedComponentIn_eq hi
   have h2 : connectedComponentIn Kᶜ b=connectedComponentIn Kᶜ zb :=
    connectedComponentIn_eq hzb1
   rw [h1,← h2]
  exact hneq hF
 suffices hmain : ∀ {a' b' : ℂ},a' ∉ K→b' ∉ K →
   (∃ g : ℂ→ℂ,ContinuousOn g K∧∀ z∈K,exp (g z)=(z - a') / (z - b')) →
   Bornology.IsBounded (connectedComponentIn Kᶜ a') →
   connectedComponentIn Kᶜ a'≠connectedComponentIn Kᶜ b'→False by
  rcases h3 with ha_bdd | hb_bdd
  · exact hmain ha hb hlog ha_bdd hneq
  ·
   obtain ⟨g,hg_cont,hg_exp⟩:=hlog
   refine hmain hb ha ⟨fun z => -g z,hg_cont.neg,?_⟩ hb_bdd (Ne.symm hneq)
   intro z hz
   rw [Complex.exp_neg,hg_exp z hz,inv_div]
 intro a' b' ha' hb' ⟨g,hg_cont,hg_exp⟩ hU_bdd hne_ab
 set U : Set ℂ:=connectedComponentIn Kᶜ a'
 have he : IsClosed K:=hK.isClosed
 have ho : IsOpen Kᶜ:=he.isOpen_compl
 have hA : IsOpen U:=ho.connectedComponentIn
 have hM : U⊆Kᶜ:=connectedComponentIn_subset Kᶜ a'
 have hv : a'∈U:=mem_connectedComponentIn ha'
 have hj : b' ∉ U:=by
  intro hmem
  exact hne_ab (connectedComponentIn_eq hmem)
 have hU : frontier U⊆K:=by
  intro z hz
  by_contra hzKc
  have hO : z∈closure U:=hz.1
  have hD : z∈U:=by
   obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp ho z hzKc
   obtain ⟨w,hwU,hwB⟩:=Metric.mem_closure_iff.mp hO δ hδ
   have h5 : IsPreconnected (ball z δ):=(convex_ball z δ).isPreconnected
   have h9 : ball z δ⊆connectedComponentIn Kᶜ w :=
    h5.subset_connectedComponentIn (by simpa [Metric.mem_ball,dist_comm] using hwB) hball
   have hm : connectedComponentIn Kᶜ a'=connectedComponentIn Kᶜ w :=
    connectedComponentIn_eq hwU
   show z∈connectedComponentIn Kᶜ a'
   rw [hm]
   exact h9 (mem_ball_self hδ)
  exact hz.2 (hA.interior_eq.symm ▸ hD)
 let v0 : C(K,ℂ):=⟨fun z => g z.1,continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
 obtain ⟨G,hG_ext⟩:=ContinuousMap.exists_restrict_eq he v0
 have hq : ∀ z∈K,exp (G z)=(z - a') / (z - b'):=by
  intro z hz
  have h1 : G z=g z:=by
   have h2:=congrArg (fun f : C(K,ℂ) => f ⟨z,hz⟩) hG_ext
   exact h2
  rw [h1,hg_exp z hz]
 let Φ : ℂ→ℂ:=fun z => if z∈U then (z - a') / (z - b') else exp (G z)
 have hn : Continuous Φ:=by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hzU : z∈U
  ·
   have heq : Φ =ᶠ[𝓝 z] fun w => (w - a') / (w - b'):=by
    filter_upwards [hA.mem_nhds hzU] with w hw
    simp [Φ,hw]
   have hne_b : z - b'≠0:=sub_ne_zero.mpr (fun h => hj (h ▸ hzU))
   exact ((continuousAt_id.sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) hne_b).congr heq.symm
  ·
   by_cases hzcl : z∈closure U
   ·
    have hzK : z∈K:=hU ⟨hzcl,by rwa [hA.interior_eq]⟩
    have hne_b : z - b'≠0:=sub_ne_zero.mpr (fun h => hb' (h ▸ hzK))
    have hT : (z - a') / (z - b')=exp (G z):=(hq z hzK).symm
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ w in 𝓝 z,dist ((w - a') / (w - b')) (exp (G z)) < ε:=by
     have hc1 : ContinuousAt (fun w => (w - a') / (w - b')) z :=
      (continuousAt_id.sub continuousAt_const).div
       (continuousAt_id.sub continuousAt_const) hne_b
     rw [ContinuousAt,hT,Metric.tendsto_nhds] at hc1
     exact hc1 ε hε
    have h2 : ∀ᶠ w in 𝓝 z,dist (exp (G w)) (exp (G z)) < ε:=by
     have hc2 : ContinuousAt (fun w => exp (G w)) z :=
      Complex.continuous_exp.continuousAt.comp G.continuous.continuousAt
     rw [ContinuousAt,Metric.tendsto_nhds] at hc2
     exact hc2 ε hε
    filter_upwards [h1,h2] with w hw1 hw2
    dsimp [Φ]
    rw [if_neg hzU]
    split_ifs
    · exact hw1
    · exact hw2
   ·
    have heq : Φ =ᶠ[𝓝 z] fun w => exp (G w):=by
     filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzcl] with w hw
     have hwU : w ∉ U:=fun h => hw (subset_closure h)
     simp [Φ,hwU]
    exact (Complex.continuous_exp.continuousAt.comp G.continuous.continuousAt).congr heq.symm
 have hJ : ∀ z : ℂ,z≠a'→Φ z≠0:=by
  intro z hza
  dsimp [Φ]
  split_ifs with hzU
  · exact div_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr (fun h => hj (h ▸ hzU)))
  · exact exp_ne_zero _
 obtain ⟨r₀,hr₀,hball_U⟩:=Metric.isOpen_iff.mp hA a' hv
 set r : ℝ:=r₀ / 2
 have hr : 0 < r:=half_pos hr₀
 have hP : closedBall a' r⊆U :=
  (closedBall_subset_ball (show r < r₀ by dsimp [r];linarith)).trans hball_U
 obtain ⟨R₁,hR₁⟩:=hU_bdd.subset_ball a'
 set R : ℝ:=max R₁ r+1
 have hrR : r < R:=by linarith [le_max_right R₁ r]
 have hh : U⊆ball a' R:=hR₁.trans (ball_subset_ball (by linarith [le_max_left R₁ r]))
 let H : ℝ × ℝ→ℂ:=fun p =>
  Φ (a'+(((1 - p.1)*r+p.1*R : ℝ) : ℂ)*exp (2*Real.pi*I*p.2))
 have hC : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1):=by
  have hN : Continuous H:=by fun_prop
  exact hN.continuousOn
 have hQ : ∀ s∈Icc (0 : ℝ) 1,∀ t∈Icc (0 : ℝ) 1,H (s,t)≠0:=by
  intro s hs t _
  apply hJ
  intro heq
  have h0 : (((1 - s)*r+s*R : ℝ) : ℂ)*exp (2*Real.pi*I*t)=0:=by
   linear_combination heq
  have hW : 0 < (1 - s)*r+s*R:=by nlinarith [hs.1,hs.2]
  exact mul_ne_zero (ofReal_ne_zero.mpr hW.ne') (exp_ne_zero _) h0
 have hu : ∀ s∈Icc (0 : ℝ) 1,H (s,0)=H (s,1):=by
  intro s _
  dsimp [H]
  simp [Complex.exp_two_pi_mul_I]
 have hR:=L54 zero_le_one hC hQ hu
 have hw1 : L89 (fun t => H (1,t)) 0 1=0:=by
  let γ₁ : ℝ→ℂ:=fun t => H (1,t)
  let L₁ : ℝ→ℂ:=fun t => G (a'+(R : ℂ)*exp (2*Real.pi*I*t))
  have hg : ContinuousOn γ₁ (Icc 0 1) :=
   hC.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
    ⟨right_mem_Icc.mpr zero_le_one,ht⟩
  have hk : ContinuousOn L₁ (Icc 0 1):=by fun_prop
  have hy : ∀ t∈Icc (0 : ℝ) 1,exp (L₁ t)=γ₁ t:=by
   intro t _
   dsimp [γ₁,H,L₁,Φ]
   have hsimp : (((1 - (1 : ℝ))*r+1*R : ℝ) : ℂ)=(R : ℂ):=by norm_num
   rw [hsimp]
   have hI : a'+(R : ℂ)*exp (2*Real.pi*I*t) ∉ U:=by
    intro hmem
    have hlt:=hh hmem
    rw [mem_ball,dist_self_add_left,norm_mul,norm_real,norm_eq_abs,
     abs_of_pos (by linarith : 0 < R),
     show 2*Real.pi*I*(t : ℂ)=((2*Real.pi*t : ℝ) : ℂ)*I by
      push_cast;ring,
     norm_exp_ofReal_mul_I,mul_one] at hlt
    exact lt_irrefl R hlt
   rw [if_neg hI]
  have hp : L₁ 0=L₁ 1:=by
   dsimp [L₁];simp [Complex.exp_two_pi_mul_I]
  exact L22 zero_le_one hg
   (fun t ht => hQ 1 (right_mem_Icc.mpr zero_le_one) t ht) hk hy hp
 have hw0 : L89 (fun t => H (0,t)) 0 1=1:=by
  let num : ℝ→ℂ:=fun t => (r : ℂ)*exp (2*Real.pi*I*t)
  let den : ℝ→ℂ:=fun t => a'+num t - b'
  have h6 : ContinuousOn num (Icc 0 1):=by fun_prop
  have hc : ContinuousOn den (Icc 0 1):=by fun_prop
  have hx : ∀ t∈Icc (0 : ℝ) 1,num t≠0:=fun t _ =>
   mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  have hB : ∀ t∈Icc (0 : ℝ) 1,den t≠0:=by
   intro t _
   have hmemU : a'+num t∈U:=by
    apply hP
    rw [mem_closedBall,dist_self_add_left]
    dsimp [num]
    rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos hr,
     show 2*Real.pi*I*(t : ℂ)=((2*Real.pi*t : ℝ) : ℂ)*I by
      push_cast;ring,
     norm_exp_ofReal_mul_I,mul_one]
   exact sub_ne_zero.mpr (fun h => hj (h ▸ hmemU))
  have h7 : num 0=num 1:=by dsimp [num];simp [Complex.exp_two_pi_mul_I]
  have h8 : den 0=den 1:=by dsimp [den];rw [h7]
  have hE : Set.EqOn (fun t => H (0,t)) (fun t => num t / den t) (Icc 0 1):=by
   intro t _
   dsimp [H,Φ,num,den]
   have hsimp : (((1 - (0 : ℝ))*r+0*R : ℝ) : ℂ)=(r : ℂ):=by norm_num
   rw [hsimp]
   have hmemU : a'+(r : ℂ)*exp (2*Real.pi*I*t)∈U:=by
    apply hP
    rw [mem_closedBall,dist_self_add_left,norm_mul,norm_real,norm_eq_abs,
     abs_of_pos hr,
     show 2*Real.pi*I*(t : ℂ)=((2*Real.pi*t : ℝ) : ℂ)*I by
      push_cast;ring,
     norm_exp_ofReal_mul_I,mul_one]
   rw [if_pos hmemU]
   ring_nf
  have hl : ContinuousOn (fun t => H (0,t)) (Icc 0 1) :=
   hC.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
    ⟨left_mem_Icc.mpr zero_le_one,ht⟩
  rw [L73 zero_le_one hl
   (fun t ht => hQ 0 (left_mem_Icc.mpr zero_le_one) t ht)
   (hu 0 (left_mem_Icc.mpr zero_le_one)) hE,
   L79 zero_le_one h6 hx h7 hc hB h8,
   L65 hr]
  have hd : L89 den 0 1=0:=by
   have hH : r < ‖a' - b'‖:=by
    by_contra hle
    push Not at hle
    have hL : b'∈closedBall a' r:=by
     rw [mem_closedBall,dist_comm,dist_eq_norm]
     exact hle
    exact hj (hP hL)
   have hG : a' - b'≠0:=norm_pos_iff.mp (by linarith)
   apply L14 zero_le_one (inv_ne_zero hG) hc h8
   intro t _
   apply L7
   have hsub : (a' - b')⁻¹*den t - 1=(a' - b')⁻¹*num t:=by
    dsimp [den]
    field_simp [hG]
    ring
   rw [hsub,norm_mul,norm_inv]
   have hf : ‖num t‖=r:=by
    dsimp [num]
    rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos hr,
     show 2*Real.pi*I*(t : ℂ)=((2*Real.pi*t : ℝ) : ℂ)*I by
      push_cast;ring,
     norm_exp_ofReal_mul_I,mul_one]
   rw [hf,inv_mul_lt_iff₀ (norm_pos_iff.mpr hG),mul_one]
   exact hH
  rw [hd,sub_zero]
 omega
lemma L4 {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U) :
  IsPathConnected U:=by
 obtain ⟨x₀,hx₀⟩:=hc.nonempty
 refine ⟨x₀,hx₀,?_⟩
 let P : Set ℂ:={y∈U | JoinedIn U x₀ y}
 have h0 : IsOpen P:=by
  rw [Metric.isOpen_iff]
  intro y ⟨hyU,hj⟩
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU y hyU
  refine ⟨r,hr,fun z hz => ⟨hball hz,hj.trans ?_⟩⟩
  exact (convex_ball y r).isPathConnected (nonempty_ball.mpr hr) |>.joinedIn y (mem_ball_self hr) z hz
   |>.mono hball
 have h1 : IsOpen (U \ P):=by
  rw [Metric.isOpen_iff]
  intro y ⟨hyU,hnj⟩
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU y hyU
  refine ⟨r,hr,fun z hz => ⟨hball hz,fun ⟨_,hjz⟩ => hnj ⟨hyU,hjz.trans ?_⟩⟩⟩
  exact ((convex_ball y r).isPathConnected (nonempty_ball.mpr hr)).joinedIn z hz y (mem_ball_self hr)
   |>.mono hball
 have h3 : U⊆P∪(U \ P):=fun y hy => by
  by_cases h : y∈P
  · exact Or.inl h
  · exact Or.inr ⟨hy,h⟩
 have h4 : Disjoint P (U \ P):=disjoint_sdiff_self_right
 have h2 : (U∩P).Nonempty:=⟨x₀,hx₀,hx₀,JoinedIn.refl hx₀⟩
 have h5:=hc.2.subset_left_of_subset_union h0 h1 h4 h3 h2
 intro y hy
 exact (h5 hy).2
theorem L75 {K : Set ℂ} (e : Icc (0 : ℝ) 1 ≃ₜ K) :
  IsPathConnected Kᶜ:=by
 have h5 : IsCompact K:=by
  have h1 : IsCompact (Set.range (fun t : Icc (0 : ℝ) 1 => (e t : ℂ))) :=
   isCompact_range (continuous_subtype_val.comp e.continuous)
  have h2 : Set.range (fun t : Icc (0 : ℝ) 1 => (e t : ℂ))=K:=by
   ext z
   constructor
   · rintro ⟨t,rfl⟩;exact (e t).2
   · intro hz;exact ⟨e.symm ⟨z,hz⟩,by simp⟩
  rwa [h2] at h1
 have h0 : IsOpen Kᶜ:=h5.isClosed.isOpen_compl
 obtain ⟨R,hR⟩:=h5.isBounded.subset_closedBall (0 : ℂ)
 set x₀ : ℂ:=((max R 0+1 : ℝ) : ℂ)
 have h7 : x₀∈Kᶜ:=by
  intro hmem
  have h1:=hR hmem
  rw [mem_closedBall,dist_zero_right,norm_real,norm_eq_abs,
   abs_of_pos (by linarith [le_max_right R 0])] at h1
  linarith [le_max_left R 0]
 apply L4 h0
 refine ⟨⟨x₀,h7⟩,?_⟩
 have hc : ∀ b∈Kᶜ,b∈connectedComponentIn Kᶜ x₀:=by
  intro b hb
  have ha : ∃ g : ℂ→ℂ,ContinuousOn g K ∧
    ∀ z∈K,exp (g z)=(z - x₀) / (z - b):=by
   let v0 : ℝ→Icc (0 : ℝ) 1:=fun t =>
    ⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
   have h3 : Continuous v0 :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
   let γ : ℝ→ℂ:=fun t => ((e (v0 t) : ℂ) - x₀) / ((e (v0 t) : ℂ) - b)
   have h4 : ContinuousOn γ (Icc (0 : ℝ) 1):=by
    have hc1 : Continuous (fun t : ℝ => (e (v0 t) : ℂ)) :=
     continuous_subtype_val.comp (e.continuous.comp h3)
    refine (hc1.sub continuous_const).continuousOn.div (hc1.sub continuous_const).continuousOn ?_
    intro t _
    exact sub_ne_zero.mpr (fun h => hb (h ▸ (e (v0 t)).2))
   have h6 : ∀ t∈Icc (0 : ℝ) 1,γ t≠0:=by
    intro t _
    exact div_ne_zero (sub_ne_zero.mpr (fun h => h7 (h ▸ (e (v0 t)).2)))
     (sub_ne_zero.mpr (fun h => hb (h ▸ (e (v0 t)).2)))
   obtain ⟨L,hL_cont,hL_exp⟩:=L68 zero_le_one h4 h6
   let g : ℂ→ℂ:=fun z =>
    if hz : z∈K then L (e.symm ⟨z,hz⟩).1 else 0
   refine ⟨g,?_,?_⟩
   ·
    rw [continuousOn_iff_continuous_domRestrict]
    have h8 : K.domRestrict g=fun z : K => L (e.symm z).1:=by
     ext ⟨z,hz⟩;simp [g,hz]
    rw [h8]
    exact hL_cont.comp_continuous (continuous_subtype_val.comp e.symm.continuous)
     fun z => (e.symm z).2
   ·
    intro z hz
    dsimp [g]
    rw [dif_pos hz]
    set t : Icc (0 : ℝ) 1:=e.symm ⟨z,hz⟩
    have hct : v0 t.1=t:=by
     ext;dsimp [v0];rw [min_eq_right t.2.2,max_eq_right t.2.1]
    have h1:=hL_exp t.1 t.2
    dsimp [γ] at h1
    rw [hct] at h1
    simpa [t] using h1
  have h9:=L49 h5 h7 hb ha
  rw [h9]
  exact mem_connectedComponentIn hb
 have heq : Kᶜ=connectedComponentIn Kᶜ x₀ :=
  Set.Subset.antisymm hc (connectedComponentIn_subset Kᶜ x₀)
 rw [heq]
 exact isConnected_connectedComponentIn_iff.mpr h7 |>.isPreconnected
end
section
open Set Metric Filter Topology
open scoped Classical
lemma L28 {δ : ℝ} (hδ : 0 < δ) :
  Tendsto (fun ε : ℝ =>
   L92 (fun t : ℝ => ((t : ℂ) - (ε : ℂ)*I)) (-δ) δ -
   L92 (fun t : ℝ => ((t : ℂ)+(ε : ℂ)*I)) (-δ) δ)
   (𝓝[Ioi 0] 0) (𝓝 (2*Real.pi*I)):=by
 have hle : -δ ≤ δ:=by linarith
 have h4 : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
   L92 (fun t : ℝ => ((t : ℂ) - (ε : ℂ)*I)) (-δ) δ -
   L92 (fun t : ℝ => ((t : ℂ)+(ε : ℂ)*I)) (-δ) δ =
   2*(Complex.log ((ε : ℂ)+(δ : ℂ)*I) -
      Complex.log ((ε : ℂ) - (δ : ℂ)*I)):=by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h6 : ContinuousOn (fun t : ℝ => (t : ℂ) - (ε : ℂ)*I) (Icc (-δ) δ):=by
   fun_prop
  have ha : ∀ t∈Icc (-δ) δ,(t : ℂ) - (ε : ℂ)*I≠0:=by
   intro t _ h0
   have him:=congrArg Complex.im h0
   simp at him
   linarith
  have h5 : ContinuousOn (fun t : ℝ => (t : ℂ)+(ε : ℂ)*I) (Icc (-δ) δ):=by
   fun_prop
  have hc : ∀ t∈Icc (-δ) δ,(t : ℂ)+(ε : ℂ)*I≠0:=by
   intro t _ h0
   have him:=congrArg Complex.im h0
   simp at him
   linarith
  have hm1 : L92 (fun t : ℝ => (t : ℂ) - (ε : ℂ)*I) (-δ) δ =
    Complex.log ((ε : ℂ)+(δ : ℂ)*I) -
    Complex.log ((ε : ℂ) - (δ : ℂ)*I):=by
   rw [← L60 hle I_ne_zero h6 ha]
   have hmul_eq : (fun t : ℝ => I*((t : ℂ) - (ε : ℂ)*I)) =
     fun t : ℝ => (ε : ℂ)+(t : ℂ)*I:=by
    ext t;ring_nf;simp [Complex.I_sq]
   rw [hmul_eq]
   have hslit : ∀ t : ℝ,(ε : ℂ)+(t : ℂ)*I∈Complex.slitPlane:=by
    intro t
    rw [Complex.mem_slitPlane_iff]
    left;simpa using hε
   have hL : ContinuousOn (fun t : ℝ => Complex.log ((ε : ℂ)+(t : ℂ)*I))
     (Icc (-δ) δ):=by
    intro t _
    exact (L6 (hslit t)).comp_continuousWithinAt
     (f:=fun s : ℝ => (ε : ℂ)+(s : ℂ)*I)
     (by fun_prop : Continuous fun s : ℝ => (ε : ℂ)+(s : ℂ)*I).continuousWithinAt
   have hcont' : ContinuousOn (fun t : ℝ => (ε : ℂ)+(t : ℂ)*I) (Icc (-δ) δ):=by
    fun_prop
   have hne' : ∀ t∈Icc (-δ) δ,(ε : ℂ)+(t : ℂ)*I≠0 :=
    fun t _ h0 => Complex.zero_notMem_slitPlane (h0 ▸ hslit t)
   rw [L42 hle hcont' hne' hL (fun t ht => Complex.exp_log (hne' t ht))]
   simp only [ofReal_neg,neg_mul]
   ring_nf
  have hm2 : L92 (fun t : ℝ => (t : ℂ)+(ε : ℂ)*I) (-δ) δ =
    Complex.log ((ε : ℂ) - (δ : ℂ)*I) -
    Complex.log ((ε : ℂ)+(δ : ℂ)*I):=by
   rw [← L60 hle (neg_ne_zero.mpr I_ne_zero) h5 hc]
   have hmul_eq : (fun t : ℝ => -I*((t : ℂ)+(ε : ℂ)*I)) =
     fun t : ℝ => (ε : ℂ) - (t : ℂ)*I:=by
    ext t;ring_nf;simp [Complex.I_sq]
   rw [hmul_eq]
   have hslit : ∀ t : ℝ,(ε : ℂ) - (t : ℂ)*I∈Complex.slitPlane:=by
    intro t
    rw [Complex.mem_slitPlane_iff]
    left;simpa using hε
   have hL : ContinuousOn (fun t : ℝ => Complex.log ((ε : ℂ) - (t : ℂ)*I))
     (Icc (-δ) δ):=by
    intro t _
    exact (L6 (hslit t)).comp_continuousWithinAt
     (f:=fun s : ℝ => (ε : ℂ) - (s : ℂ)*I)
     (by fun_prop : Continuous fun s : ℝ => (ε : ℂ) - (s : ℂ)*I).continuousWithinAt
   have hcont' : ContinuousOn (fun t : ℝ => (ε : ℂ) - (t : ℂ)*I) (Icc (-δ) δ):=by
    fun_prop
   have hne' : ∀ t∈Icc (-δ) δ,(ε : ℂ) - (t : ℂ)*I≠0 :=
    fun t _ h0 => Complex.zero_notMem_slitPlane (h0 ▸ hslit t)
   rw [L42 hle hcont' hne' hL (fun t ht => Complex.exp_log (hne' t ht))]
   simp only [ofReal_neg,neg_mul,sub_neg_eq_add]
  rw [hm1,hm2]
  ring
 refine Tendsto.congr' (h4.mono fun _ h => h.symm) ?_
 have h1 : (δ : ℂ)*I∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff];right;simp [hδ.ne']
 have h2 : -((δ : ℂ)*I)∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff];right;simp [hδ.ne']
 have ht1 : Tendsto (fun ε : ℝ => Complex.log ((ε : ℂ)+(δ : ℂ)*I))
   (𝓝[Ioi 0] 0) (𝓝 (Complex.log ((δ : ℂ)*I))):=by
  have hlin : Tendsto (fun ε : ℝ => (ε : ℂ)+(δ : ℂ)*I) (𝓝[Ioi 0] 0)
    (𝓝 ((0 : ℂ)+(δ : ℂ)*I)) :=
   (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
    tendsto_const_nhds
  rw [zero_add] at hlin
  exact (L6 h1).tendsto.comp hlin
 have ht2 : Tendsto (fun ε : ℝ => Complex.log ((ε : ℂ) - (δ : ℂ)*I))
   (𝓝[Ioi 0] 0) (𝓝 (Complex.log (-((δ : ℂ)*I)))):=by
  have hlin : Tendsto (fun ε : ℝ => (ε : ℂ) - (δ : ℂ)*I) (𝓝[Ioi 0] 0)
    (𝓝 ((0 : ℂ) - (δ : ℂ)*I)) :=
   (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
    tendsto_const_nhds
  rw [zero_sub] at hlin
  exact (L6 h2).tendsto.comp hlin
 have h3 : 2*(Complex.log ((δ : ℂ)*I) - Complex.log (-((δ : ℂ)*I))) =
   2*Real.pi*I:=by
  rw [Complex.log,Complex.log]
  have h7 : ‖(δ : ℂ)*I‖=δ:=by
   rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos hδ,Complex.norm_I,mul_one]
  have h8 : ‖-((δ : ℂ)*I)‖=δ:=by rw [norm_neg,h7]
  have hb : Complex.arg ((δ : ℂ)*I)=Real.pi / 2:=by
   rw [mul_comm,Complex.arg_mul_real hδ,Complex.arg_I]
  have h9 : Complex.arg (-((δ : ℂ)*I))=-(Real.pi / 2):=by
   rw [show -((δ : ℂ)*I)=(-I)*(δ : ℂ) by ring,
    Complex.arg_mul_real hδ,Complex.arg_neg_I]
  rw [h7,h8,hb,h9]
  push_cast
  ring
 rw [← h3]
 exact tendsto_const_nhds.mul (ht1.sub ht2)
theorem L78 {γ : ℝ→ℂ} {t₀ : ℝ} {v : ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1)
  (hinj : InjOn γ (Ico 0 1))
  (ht₀ : t₀∈Ioo (0 : ℝ) 1) (hd : HasDerivAt γ v t₀) (hv : v≠0) :
  ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
   γ t₀+(ε : ℂ)*(I*v) ∉ γ '' Icc 0 1 ∧
   γ t₀ - (ε : ℂ)*(I*v) ∉ γ '' Icc 0 1 ∧
   L89 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 -
   L89 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1=1:=by
 let u : ℝ→ℂ:=fun t => (γ t - γ t₀) / v
 have hw : HasDerivAt u 1 t₀:=by
  have h1 : HasDerivAt (fun t => (γ t - γ t₀) / v) (v / v) t₀:=(hd.sub_const (γ t₀)).div_const v
  rwa [div_self hv] at h1
 have hf : ∀ᶠ t in 𝓝 t₀,‖u t - ((t - t₀ : ℝ) : ℂ)‖ ≤ (1 / 8 : ℝ)*|t - t₀|:=by
  have ho:=hw.isLittleO
  have hS:=ho.bound (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [hS] with t ht
  simpa [u,norm_eq_abs] using ht
 obtain ⟨δ₀,hδ₀,hδ₀_spec⟩:=Metric.eventually_nhds_iff.mp hf
 set δ : ℝ:=min (δ₀ / 2) (min t₀ (1 - t₀) / 2)
 have hA : 0 < δ:=by
  dsimp [δ]
  exact lt_min (half_pos hδ₀) (half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2)))
 have hJ : Icc (t₀ - δ) (t₀+δ)⊆Ioo 0 1:=by
  intro t ⟨h1,h2⟩
  have hd1 : δ ≤ t₀ / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hd2 : δ ≤ (1 - t₀) / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
 have h7 : Icc (t₀ - δ) (t₀+δ)⊆Icc 0 1:=hJ.trans Ioo_subset_Icc_self
 have hN : ∀ t∈Icc (t₀ - δ) (t₀+δ),‖u t - ((t - t₀ : ℝ) : ℂ)‖ ≤ (1 / 8 : ℝ)*|t - t₀|:=by
  intro t ⟨h1,h2⟩
  apply hδ₀_spec
  rw [dist_eq,abs_lt]
  have hd0 : δ ≤ δ₀ / 2:=min_le_left _ _
  constructor <;> linarith
 have hq : ∀ t∈Icc 0 (t₀ - δ),γ t - γ t₀≠0:=by
  intro t ht h0
  have heq : γ t=γ t₀:=sub_eq_zero.mp h0
  have hW : t < t₀:=by linarith [ht.2,hA]
  have hteq:=hinj ⟨ht.1,lt_trans hW ht₀.2⟩ ⟨ht₀.1.le,ht₀.2⟩ heq
  linarith
 have he : ∀ t∈Icc (t₀+δ) 1,γ t - γ t₀≠0:=by
  intro t ht h0
  have heq : γ t=γ t₀:=sub_eq_zero.mp h0
  by_cases ht1 : t=1
  ·
   rw [ht1,← hloop] at heq
   have h26:=hinj ⟨le_rfl,zero_lt_one⟩ ⟨ht₀.1.le,ht₀.2⟩ heq
   linarith [ht₀.1]
  ·
   have hY : t₀ < t:=by linarith [ht.1,hA]
   have hteq:=hinj ⟨le_trans ht₀.1.le hY.le,lt_of_le_of_ne ht.2 ht1⟩ ⟨ht₀.1.le,ht₀.2⟩ heq
   linarith
 have hi : IsCompact (Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1):=isCompact_Icc.union isCompact_Icc
 have hC : (Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1).Nonempty :=
  ⟨0,Or.inl ⟨le_rfl,(hJ (left_mem_Icc.mpr (by linarith))).1.le⟩⟩
 have ha : ContinuousOn (fun t => ‖γ t - γ t₀‖) (Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1):=by
  have hsub : Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1⊆Icc 0 1 :=
   union_subset (Icc_subset_Icc_right (h7 (left_mem_Icc.mpr (by linarith))).2)
    (Icc_subset_Icc_left (h7 (right_mem_Icc.mpr (by linarith))).1)
  exact ((hγ.mono hsub).sub continuousOn_const).norm
 obtain ⟨t_out,ht_out,hmin_out⟩:=hi.exists_isMinOn hC ha
 set d_out : ℝ:=‖γ t_out - γ t₀‖
 have hK : 0 < d_out:=by
  rw [norm_pos_iff]
  rcases ht_out with h1 | h2
  · exact hq t_out h1
  · exact he t_out h2
 have h6 : ∀ (ε : ℝ),0 < ε→ε < δ / 8→∀ s∈Icc (0 : ℝ) 1,
   ∀ t∈Icc (t₀ - δ) (t₀+δ),
   (1 - (s : ℂ))*((t - t₀ : ℝ) : ℂ)+(s : ℂ)*u t - (ε : ℂ)*I≠0 ∧
   (1 - (s : ℂ))*((t - t₀ : ℝ) : ℂ)+(s : ℂ)*u t+(ε : ℂ)*I≠0:=by
  intro ε hε hεδ s hs t ht
  set w:=(1 - (s : ℂ))*((t - t₀ : ℝ) : ℂ)+(s : ℂ)*u t
  have hM : ‖w - ((t - t₀ : ℝ) : ℂ)‖ ≤ (1 / 8 : ℝ)*|t - t₀|:=by
   have hdiff : w - ((t - t₀ : ℝ) : ℂ)=(s : ℂ)*(u t - ((t - t₀ : ℝ) : ℂ)):=by
    dsimp [w];ring
   rw [hdiff,norm_mul,norm_real,norm_eq_abs,abs_of_nonneg hs.1]
   calc
       s*‖u t - ((t - t₀ : ℝ) : ℂ)‖ ≤ 1*((1 / 8)*|t - t₀|) :=
        mul_le_mul hs.2 (hN t ht) (norm_nonneg _) zero_le_one
    _=(1 / 8)*|t - t₀|:=one_mul _
  by_cases hbig : 2*ε ≤ |t - t₀|
  ·
   have hj : |w.re - (t - t₀)| ≤ (1 / 8)*|t - t₀|:=by
    have h1:=abs_re_le_norm (w - ((t - t₀ : ℝ) : ℂ))
    simpa using le_trans h1 hM
   have hP : w.re≠0:=by
    intro h0
    rw [h0,zero_sub,abs_neg] at hj
    linarith
   constructor <;> (intro heq;have:=congrArg Complex.re heq;simp at this;exact hP this)
  ·
   push Not at hbig
   have hr : |w.im| ≤ (1 / 8)*|t - t₀|:=by
    have h1:=Complex.abs_im_le_norm (w - ((t - t₀ : ℝ) : ℂ))
    simpa using le_trans h1 hM
   have hQ : |w.im| < ε:=by linarith
   constructor
   ·
    intro heq;have:=congrArg Complex.im heq;simp at this
    have : w.im=ε:=by linarith
    rw [this,abs_of_pos hε] at hQ;exact lt_irrefl _ hQ
   ·
    intro heq;have:=congrArg Complex.im heq;simp at this
    have : w.im=-ε:=by linarith
    rw [this,abs_neg,abs_of_pos hε] at hQ;exact lt_irrefl _ hQ
 have hb : ∀ (ε : ℝ),0 < ε→ε < δ / 8→∀ s∈Icc (0 : ℝ) 1,
   ((1 - (s : ℂ))*(δ : ℂ)+(s : ℂ)*u (t₀+δ) - (ε : ℂ)*I)∈Complex.slitPlane ∧
   ((1 - (s : ℂ))*(δ : ℂ)+(s : ℂ)*u (t₀+δ)+(ε : ℂ)*I)∈Complex.slitPlane ∧
   -(((1 - (s : ℂ))*(-(δ : ℂ))+(s : ℂ)*u (t₀ - δ) - (ε : ℂ)*I))∈Complex.slitPlane ∧
   -(((1 - (s : ℂ))*(-(δ : ℂ))+(s : ℂ)*u (t₀ - δ)+(ε : ℂ)*I))∈Complex.slitPlane:=by
  intro ε hε hεδ s hs
  have hp : ‖u (t₀+δ) - (δ : ℂ)‖ ≤ (1 / 8)*δ:=by
   have h1:=hN (t₀+δ) (right_mem_Icc.mpr (by linarith))
   simpa [add_sub_cancel_left,abs_of_pos hA] using h1
  have hm : ‖u (t₀ - δ) - (-(δ : ℂ))‖ ≤ (1 / 8)*δ:=by
   have h1:=hN (t₀ - δ) (left_mem_Icc.mpr (by linarith))
   simpa [sub_sub_cancel_left,abs_neg,abs_of_pos hA] using h1
  have h20 : 0 < ((1 - (s : ℂ))*(δ : ℂ)+(s : ℂ)*u (t₀+δ)).re:=by
   have hdiff : ((1 - (s : ℂ))*(δ : ℂ)+(s : ℂ)*u (t₀+δ) - (δ : ℂ)).re =
      s*(u (t₀+δ) - (δ : ℂ)).re:=by
    have h1 : (1 - (s : ℂ))*(δ : ℂ)+(s : ℂ)*u (t₀+δ) - (δ : ℂ) =
        (s : ℂ)*(u (t₀+δ) - (δ : ℂ)):=by ring
    rw [h1,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   have hle1 : |s*(u (t₀+δ) - (δ : ℂ)).re| ≤ (1 / 8)*δ:=by
    rw [abs_mul,abs_of_nonneg hs.1]
    calc
         s*|(u (t₀+δ) - (δ : ℂ)).re| ≤ 1*‖u (t₀+δ) - (δ : ℂ)‖ :=
          mul_le_mul hs.2 (abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ ≤ (1 / 8)*δ:=by linarith
   have hge:=(abs_le.mp hle1).1
   rw [sub_re,ofReal_re] at hdiff
   linarith
  have h11 : ((1 - (s : ℂ))*(-(δ : ℂ))+(s : ℂ)*u (t₀ - δ)).re < 0:=by
   have hdiff : ((1 - (s : ℂ))*(-(δ : ℂ))+(s : ℂ)*u (t₀ - δ) - (-(δ : ℂ))).re =
      s*(u (t₀ - δ) - (-(δ : ℂ))).re:=by
    have h1 : (1 - (s : ℂ))*(-(δ : ℂ))+(s : ℂ)*u (t₀ - δ) - (-(δ : ℂ)) =
        (s : ℂ)*(u (t₀ - δ) - (-(δ : ℂ))):=by ring
    rw [h1,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   have hle1 : |s*(u (t₀ - δ) - (-(δ : ℂ))).re| ≤ (1 / 8)*δ:=by
    rw [abs_mul,abs_of_nonneg hs.1]
    calc
         s*|(u (t₀ - δ) - (-(δ : ℂ))).re| ≤ 1*‖u (t₀ - δ) - (-(δ : ℂ))‖ :=
          mul_le_mul hs.2 (abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ ≤ (1 / 8)*δ:=by linarith
   have h31:=(abs_le.mp hle1).2
   rw [sub_re,Complex.neg_re,ofReal_re] at hdiff
   linarith
  refine ⟨?_,?_,?_,?_⟩
  ·
   rw [Complex.mem_slitPlane_iff];left
   rw [sub_re,Complex.mul_I_re,ofReal_im,neg_zero,sub_zero];exact h20
  ·
   rw [Complex.mem_slitPlane_iff];left
   rw [add_re,Complex.mul_I_re,ofReal_im,neg_zero,add_zero];exact h20
  ·
   rw [Complex.mem_slitPlane_iff];left
   rw [Complex.neg_re,sub_re,Complex.mul_I_re,ofReal_im,neg_zero,sub_zero];linarith
  ·
   rw [Complex.mem_slitPlane_iff];left
   rw [Complex.neg_re,add_re,Complex.mul_I_re,ofReal_im,neg_zero,add_zero];linarith
 have hg : ∀ (ε : ℝ),0 < ε→ε < δ / 8→∀ (sgn : ℝ),sgn=1∨sgn=-1 →
   L92 (fun t => u t - ((sgn*ε : ℝ) : ℂ)*I) (t₀ - δ) (t₀+δ) -
   Complex.log (u (t₀+δ) - ((sgn*ε : ℝ) : ℂ)*I) +
   Complex.log (-(u (t₀ - δ) - ((sgn*ε : ℝ) : ℂ)*I)) =
   L92 (fun t => ((t - t₀ : ℝ) : ℂ) - ((sgn*ε : ℝ) : ℂ)*I) (t₀ - δ) (t₀+δ) -
   Complex.log ((δ : ℂ) - ((sgn*ε : ℝ) : ℂ)*I) +
   Complex.log (-(-(δ : ℂ) - ((sgn*ε : ℝ) : ℂ)*I)):=by
  intro ε hε hεδ sgn hsgn
  let c : ℂ:=((sgn*ε : ℝ) : ℂ)*I
  let clamp : ℝ→ℝ:=fun t => max (t₀ - δ) (min (t₀+δ) t)
  have hclamp_mem : ∀ t,clamp t∈Icc (t₀ - δ) (t₀+δ):=fun t =>
   ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t∈Icc (t₀ - δ) (t₀+δ),clamp t=t:=by
   intro t ⟨h1,h2⟩;simp [clamp,min_eq_right h2,max_eq_right h1]
  have hD : ContinuousOn u (Icc (t₀ - δ) (t₀+δ)) :=
   ((hγ.mono h7).sub continuousOn_const).div_const v
  let H : Icc (0 : ℝ) 1 × ℝ→ℂ:=fun p =>
   (1 - (p.1.1 : ℂ))*((clamp p.2 - t₀ : ℝ) : ℂ)+(p.1.1 : ℂ)*u (clamp p.2) - c
  have hH_cont : Continuous H:=by
   have hcl : Continuous clamp:=continuous_const.max (continuous_const.min continuous_id)
   have h1 : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => (1 - (p.1.1 : ℂ))*((clamp p.2 - t₀ : ℝ) : ℂ)) :=
    by fun_prop
   have h2 : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => u (clamp p.2)) :=
    hD.comp_continuous (hcl.comp continuous_snd) fun p => hclamp_mem p.2
   have h3 : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1.1 : ℂ)*u (clamp p.2)) :=
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul h2
   exact (h1.add h3).sub continuous_const
  have h18 : ∀ s : Icc (0 : ℝ) 1,∀ t∈Icc (t₀ - δ) (t₀+δ),H (s,t)≠0:=by
   intro s t ht
   dsimp [H,c]
   rw [hclamp_eq t ht]
   rcases hsgn with rfl | rfl
   · simpa using (h6 ε hε hεδ s.1 s.2 t ht).1
   · simpa [sub_eq_add_neg] using (h6 ε hε hεδ s.1 s.2 t ht).2
  have h9 : ∀ s : Icc (0 : ℝ) 1,H (s,t₀+δ)∈Complex.slitPlane:=by
   intro s
   dsimp [H,c]
   rw [hclamp_eq (t₀+δ) (right_mem_Icc.mpr (by linarith)),add_sub_cancel_left]
   rcases hsgn with rfl | rfl
   · simpa using (hb ε hε hεδ s.1 s.2).1
   · simpa [sub_eq_add_neg] using (hb ε hε hεδ s.1 s.2).2.1
  have hh : ∀ s : Icc (0 : ℝ) 1,-H (s,t₀ - δ)∈Complex.slitPlane:=by
   intro s
   dsimp [H,c]
   rw [hclamp_eq (t₀ - δ) (left_mem_Icc.mpr (by linarith)),sub_sub_cancel_left]
   rcases hsgn with rfl | rfl
   · simpa using (hb ε hε hεδ s.1 s.2).2.2.1
   · simpa [sub_eq_add_neg] using (hb ε hε hεδ s.1 s.2).2.2.2
  let F : Icc (0 : ℝ) 1→ℂ:=fun s =>
   L92 (fun t => H (s,t)) (t₀ - δ) (t₀+δ) -
   Complex.log (H (s,t₀+δ))+Complex.log (-H (s,t₀ - δ))
  have hy : Continuous F:=by
   rw [continuous_iff_continuousAt]
   intro s₀
   have hc1 : ContinuousAt (fun s => L92 (fun t => H (s,t)) (t₀ - δ) (t₀+δ)) s₀ :=
    L25 (by linarith) (fun t _ => hH_cont.continuousAt)
      (fun t ht => h18 s₀ t ht)
      (Filter.Eventually.of_forall fun s => (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
   have hc2 : ContinuousAt (fun s => Complex.log (H (s,t₀+δ))) s₀ :=
    ContinuousAt.comp (g:=Complex.log) (f:=fun s => H (s,t₀+δ))
      (L6 (h9 s₀))
      (hH_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
   have hc3 : ContinuousAt (fun s => Complex.log (-H (s,t₀ - δ))) s₀ :=
    ContinuousAt.comp (g:=Complex.log) (f:=fun s => -H (s,t₀ - δ))
      (L6 (hh s₀))
      ((hH_cont.comp (continuous_id.prodMk continuous_const)).neg).continuousAt
   exact (hc1.sub hc2).add hc3
  have hG : ∀ s : Icc (0 : ℝ) 1,exp (F s)=-1:=by
   intro s
   dsimp [F]
   have hHs : ContinuousOn (fun t => H (s,t)) (Icc (t₀ - δ) (t₀+δ)) :=
    (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
   rw [exp_add,exp_sub,
    L84 (by linarith) hHs (fun t ht => h18 s t ht),
    Complex.exp_log (h18 s (t₀+δ) (right_mem_Icc.mpr (by linarith))),
    Complex.exp_log (neg_ne_zero.mpr (h18 s (t₀ - δ) (left_mem_Icc.mpr (by linarith))))]
   have h15:=h18 s (t₀+δ) (right_mem_Icc.mpr (by linarith))
   have hZ:=h18 s (t₀ - δ) (left_mem_Icc.mpr (by linarith))
   field_simp [h15,hZ]
  have hU : F ⟨1,right_mem_Icc.mpr zero_le_one⟩=F ⟨0,left_mem_Icc.mpr zero_le_one⟩:=by
   let F' : ℝ→ℂ:=fun s => F ⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
   have hu : ContinuousOn F' (Icc 0 1) :=
    (hy.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)).continuousOn
   obtain ⟨k,hk⟩:=L50 zero_le_one hu continuousOn_const
    (fun s _ => by rw [hG,hG])
   have h0:=hk 0 (left_mem_Icc.mpr zero_le_one)
   have h1:=hk 1 (right_mem_Icc.mpr zero_le_one)
   have h23 : F' 0=F ⟨0,left_mem_Icc.mpr zero_le_one⟩:=by
    dsimp [F'];congr 1;ext;norm_num
   have h25 : F' 1=F ⟨1,right_mem_Icc.mpr zero_le_one⟩:=by
    dsimp [F'];congr 1;ext;norm_num
   rw [h23] at h0;rw [h25] at h1
   linear_combination h1 - h0
  have h10 : L92 (fun t => H (⟨1,right_mem_Icc.mpr zero_le_one⟩,t)) (t₀ - δ) (t₀+δ) =
    L92 (fun t => u t - c) (t₀ - δ) (t₀+δ):=by
   have h35 : ContinuousOn (fun t => u t - c) (Icc (t₀ - δ) (t₀+δ)):=hD.sub continuousOn_const
   have h34 : ContinuousOn (fun t => H (⟨1,right_mem_Icc.mpr zero_le_one⟩,t)) (Icc (t₀ - δ) (t₀+δ)) :=
    (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
   obtain ⟨L,hL,hexp⟩:=L68 (by linarith : t₀ - δ ≤ t₀+δ) h35
    (fun t ht => by
      have:=h18 ⟨1,right_mem_Icc.mpr zero_le_one⟩ t ht
      dsimp [H] at this;rw [hclamp_eq t ht] at this;simpa using this)
   rw [L42 (by linarith) h35
      (fun t ht => by
        have:=h18 ⟨1,right_mem_Icc.mpr zero_le_one⟩ t ht
        dsimp [H] at this;rw [hclamp_eq t ht] at this;simpa using this) hL hexp,
    L42 (by linarith) h34
      (fun t ht => h18 ⟨1,right_mem_Icc.mpr zero_le_one⟩ t ht) hL
      (fun t ht => by
        dsimp [H];rw [hclamp_eq t ht];simpa using hexp t ht)]
  have h14 : L92 (fun t => H (⟨0,left_mem_Icc.mpr zero_le_one⟩,t)) (t₀ - δ) (t₀+δ) =
    L92 (fun t => ((t - t₀ : ℝ) : ℂ) - c) (t₀ - δ) (t₀+δ):=by
   have hc0 : ContinuousOn (fun t : ℝ => ((t - t₀ : ℝ) : ℂ) - c) (Icc (t₀ - δ) (t₀+δ)):=by
    fun_prop
   have h33 : ContinuousOn (fun t => H (⟨0,left_mem_Icc.mpr zero_le_one⟩,t)) (Icc (t₀ - δ) (t₀+δ)) :=
    (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
   have h40 : ∀ t∈Icc (t₀ - δ) (t₀+δ),((t - t₀ : ℝ) : ℂ) - c≠0:=by
    intro t ht
    have:=h18 ⟨0,left_mem_Icc.mpr zero_le_one⟩ t ht
    dsimp [H] at this;rw [hclamp_eq t ht] at this;simpa using this
   obtain ⟨L,hL,hexp⟩:=L68 (by linarith : t₀ - δ ≤ t₀+δ) hc0 h40
   rw [L42 (by linarith) hc0 h40 hL hexp,
    L42 (by linarith) h33
      (fun t ht => h18 ⟨0,left_mem_Icc.mpr zero_le_one⟩ t ht) hL
      (fun t ht => by
        dsimp [H];rw [hclamp_eq t ht];simpa using hexp t ht)]
  dsimp [F] at hU
  change L92 (fun t => H (⟨1,right_mem_Icc.mpr zero_le_one⟩,t)) (t₀ - δ) (t₀+δ) -
    Complex.log (H (⟨1,right_mem_Icc.mpr zero_le_one⟩,t₀+δ)) +
    Complex.log (-H (⟨1,right_mem_Icc.mpr zero_le_one⟩,t₀ - δ)) =
   L92 (fun t => H (⟨0,left_mem_Icc.mpr zero_le_one⟩,t)) (t₀ - δ) (t₀+δ) -
    Complex.log (H (⟨0,left_mem_Icc.mpr zero_le_one⟩,t₀+δ)) +
    Complex.log (-H (⟨0,left_mem_Icc.mpr zero_le_one⟩,t₀ - δ)) at hU
  rw [h10,h14] at hU
  have h38 : H (⟨1,right_mem_Icc.mpr zero_le_one⟩,t₀+δ)=u (t₀+δ) - c:=by
   dsimp [H];rw [hclamp_eq (t₀+δ) (right_mem_Icc.mpr (by linarith))];simp
  have h41 : H (⟨1,right_mem_Icc.mpr zero_le_one⟩,t₀ - δ)=u (t₀ - δ) - c:=by
   dsimp [H];rw [hclamp_eq (t₀ - δ) (left_mem_Icc.mpr (by linarith))];simp
  have h39 : H (⟨0,left_mem_Icc.mpr zero_le_one⟩,t₀+δ)=(δ : ℂ) - c:=by
   dsimp [H];rw [hclamp_eq (t₀+δ) (right_mem_Icc.mpr (by linarith))];simp
  have h36 : H (⟨0,left_mem_Icc.mpr zero_le_one⟩,t₀ - δ)=-(δ : ℂ) - c:=by
   dsimp [H];rw [hclamp_eq (t₀ - δ) (left_mem_Icc.mpr (by linarith))];simp
  rw [h38,h41,h39,h36] at hU
  exact hU
 set ε₁ : ℝ:=min (δ / 8) (d_out / (2*‖v‖))
 have hO : 0 < ε₁:=lt_min (by linarith) (div_pos hK (by positivity))
 have h13 : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
   γ t₀+(ε : ℂ)*(I*v) ∉ γ '' Icc 0 1 ∧
   γ t₀ - (ε : ℂ)*(I*v) ∉ γ '' Icc 0 1:=by
  filter_upwards [Ioo_mem_nhdsGT hO] with ε ⟨hε0,hεlt⟩
  have hεδ : ε < δ / 8:=lt_of_lt_of_le hεlt (min_le_left _ _)
  have h29 : ε*‖v‖ < d_out / 2:=by
   have h1 : ε < d_out / (2*‖v‖):=lt_of_lt_of_le hεlt (min_le_right _ _)
   have h2:=mul_lt_mul_of_pos_right h1 (norm_pos_iff.mpr hv)
   have h3 : d_out / (2*‖v‖)*‖v‖=d_out / 2:=by
    have hvn : ‖v‖≠0:=(norm_pos_iff.mpr hv).ne'
    field_simp [hvn]
   linarith
  have check_not : ∀ (sgn : ℝ),sgn=1∨sgn=-1 →
    γ t₀+((sgn*ε : ℝ) : ℂ)*(I*v) ∉ γ '' Icc 0 1:=by
   intro sgn hsgn ⟨t,ht,hteq⟩
   by_cases htin : t∈Icc (t₀ - δ) (t₀+δ)
   ·
    have h16 : u t - ((sgn*ε : ℝ) : ℂ)*I=0:=by
      dsimp [u]
      have hsub : γ t - γ t₀=((sgn*ε : ℝ) : ℂ)*(I*v):=by
        linear_combination hteq
      rw [hsub]
      field_simp [hv]
      ring
    have hV:=h6 ε hε0 hεδ 1 (right_mem_Icc.mpr zero_le_one) t htin
    rcases hsgn with rfl | rfl
    · exact hV.1 (by simpa using h16)
    · exact hV.2 (by simpa [sub_eq_add_neg] using h16)
   ·
    have hX : t∈Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1:=by
      simp only [mem_Icc,not_and_or,not_le] at htin
      rcases htin with h1 | h2
      · exact Or.inl ⟨ht.1,h1.le⟩
      · exact Or.inr ⟨h2.le,ht.2⟩
    have hge : d_out ≤ ‖γ t - γ t₀‖:=hmin_out hX
    have hn : ‖γ t - γ t₀‖=ε*‖v‖:=by
      have hsub : γ t - γ t₀=((sgn*ε : ℝ) : ℂ)*(I*v):=by
        linear_combination hteq
      rw [hsub,norm_mul,norm_mul,norm_real,norm_eq_abs,Complex.norm_I,one_mul]
      rcases hsgn with rfl | rfl
      · simp [abs_of_pos hε0]
      · simp [abs_of_pos hε0]
    linarith
  refine ⟨by simpa using check_not 1 (Or.inl rfl),?_⟩
  simpa [sub_eq_add_neg,neg_mul] using check_not (-1) (Or.inr rfl)
 have h4 : Tendsto (fun ε : ℝ =>
   L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 -
   L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1)
   (𝓝[Ioi 0] 0) (𝓝 (2*Real.pi*I)):=by
  have ht0 : 0 ≤ t₀ - δ:=(h7 (left_mem_Icc.mpr (by linarith))).1
  have ht1 : t₀+δ ≤ 1:=(h7 (right_mem_Icc.mpr (by linarith))).2
  have h8 : ∀ (a b : ℝ),a ≤ b→Icc a b⊆Icc 0 1 →
    (∀ t∈Icc a b,γ t - γ t₀≠0) →
    Tendsto (fun ε : ℝ =>
      L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) a b -
      L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) a b)
      (𝓝[Ioi 0] 0) (𝓝 0):=by
   intro a b hab hsub hne_ab
   let clamp : ℝ→ℝ:=fun t => max a (min b t)
   have hclamp_mem : ∀ t,clamp t∈Icc a b:=fun t => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
   have hclamp_eq : ∀ t∈Icc a b,clamp t=t:=fun t ⟨h1,h2⟩ => by
    simp [clamp,min_eq_right h2,max_eq_right h1]
   let H : ℂ × ℝ→ℂ:=fun p => γ (clamp p.2) - p.1
   have hH_cont : Continuous H:=by
    have hc1 : Continuous (fun p : ℂ × ℝ => γ (clamp p.2)) :=
      (hγ.mono hsub).comp_continuous
        ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_snd)
        fun p => hclamp_mem p.2
    exact hc1.sub continuous_fst
   have hlc : ContinuousAt (fun z : ℂ => L92 (fun t => H (z,t)) a b) (γ t₀) :=
    L25 hab (fun t _ => hH_cont.continuousAt)
      (fun t ht => by dsimp [H];rw [hclamp_eq t ht];exact hne_ab t ht)
      (Filter.Eventually.of_forall fun z => (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
   have hl : ∀ z : ℂ,(∀ t∈Icc a b,γ t - z≠0) →
      L92 (fun t => γ t - z) a b=L92 (fun t => H (z,t)) a b:=by
    intro z hnez
    have hc1 : ContinuousOn (fun t => γ t - z) (Icc a b):=(hγ.mono hsub).sub continuousOn_const
    have hHz : ContinuousOn (fun t => H (z,t)) (Icc a b) :=
      (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨L,hL,hexp⟩:=L68 hab hc1 hnez
    rw [L42 hab hc1 hnez hL hexp,
      L42 hab hHz
        (fun t ht => by dsimp [H];rw [hclamp_eq t ht];exact hnez t ht)
        hL (fun t ht => by dsimp [H];rw [hclamp_eq t ht];exact hexp t ht)]
   have hteq : (fun ε : ℝ =>
      L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) a b -
      L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) a b) =ᶠ[𝓝[Ioi 0] 0]
      (fun ε : ℝ =>
      L92 (fun t => H (γ t₀+(ε : ℂ)*(I*v),t)) a b -
      L92 (fun t => H (γ t₀ - (ε : ℂ)*(I*v),t)) a b):=by
    filter_upwards [h13] with ε ⟨h1,h2⟩
    rw [hl _ (fun t ht h0 => h1 ⟨t,hsub ht,sub_eq_zero.mp h0⟩),
      hl _ (fun t ht h0 => h2 ⟨t,hsub ht,sub_eq_zero.mp h0⟩)]
   refine Tendsto.congr' (hteq.mono fun _ h => h.symm) ?_
   have hp1 : Tendsto (fun ε : ℝ => γ t₀+(ε : ℂ)*(I*v)) (𝓝[Ioi 0] 0) (𝓝 (γ t₀)):=by
    have h : Continuous fun ε : ℝ => γ t₀+(ε : ℂ)*(I*v):=by fun_prop
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0 : ℝ)))
   have hp2 : Tendsto (fun ε : ℝ => γ t₀ - (ε : ℂ)*(I*v)) (𝓝[Ioi 0] 0) (𝓝 (γ t₀)):=by
    have h : Continuous fun ε : ℝ => γ t₀ - (ε : ℂ)*(I*v):=by fun_prop
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0 : ℝ)))
   simpa using (hlc.tendsto.comp hp1).sub (hlc.tendsto.comp hp2)
  have hB:=h8 0 (t₀ - δ) ht0 (Icc_subset_Icc_right (by linarith)) hq
  have hx:=h8 (t₀+δ) 1 ht1 (Icc_subset_Icc_left (by linarith)) he
  have hI : Tendsto (fun ε : ℝ =>
    L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ) -
    L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ))
    (𝓝[Ioi 0] 0) (𝓝 (2*Real.pi*I)):=by
   have hE : (fun ε : ℝ =>
      L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ) -
      L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ)) =ᶠ[𝓝[Ioi 0] 0]
      (fun ε : ℝ =>
      (L92 (fun t : ℝ => ((t : ℂ) - (ε : ℂ)*I)) (-δ) δ -
       L92 (fun t : ℝ => ((t : ℂ)+(ε : ℂ)*I)) (-δ) δ) +
      (Complex.log (u (t₀+δ) - (ε : ℂ)*I) - Complex.log (u (t₀+δ)+(ε : ℂ)*I)) -
      (Complex.log (-(u (t₀ - δ) - (ε : ℂ)*I)) - Complex.log (-(u (t₀ - δ)+(ε : ℂ)*I))) -
      (Complex.log ((δ : ℂ) - (ε : ℂ)*I) - Complex.log ((δ : ℂ)+(ε : ℂ)*I)) +
      (Complex.log (-(-(δ : ℂ) - (ε : ℂ)*I)) - Complex.log (-(-(δ : ℂ)+(ε : ℂ)*I)))):=by
    filter_upwards [Ioo_mem_nhdsGT hO,h13] with ε ⟨hε0,hεlt⟩ ⟨hd1,hd2⟩
    have hεδ : ε < δ / 8:=lt_of_lt_of_le hεlt (min_le_left _ _)
    have hH : L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ) =
        L92 (fun t => u t - (ε : ℂ)*I) (t₀ - δ) (t₀+δ):=by
      have hc : ContinuousOn (fun t => u t - (ε : ℂ)*I) (Icc (t₀ - δ) (t₀+δ)) :=
        (((hγ.mono h7).sub continuousOn_const).div_const v).sub continuousOn_const
      have hne_u : ∀ t∈Icc (t₀ - δ) (t₀+δ),u t - (ε : ℂ)*I≠0:=by
        intro t ht
        simpa using (h6 ε hε0 hεδ 1 (right_mem_Icc.mpr zero_le_one) t ht).1
      rw [← L60 (by linarith) hv hc hne_u]
      congr 1;ext t;dsimp [u];field_simp [hv];ring
    have hT : L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ) =
        L92 (fun t => u t+(ε : ℂ)*I) (t₀ - δ) (t₀+δ):=by
      have hc : ContinuousOn (fun t => u t+(ε : ℂ)*I) (Icc (t₀ - δ) (t₀+δ)) :=
        (((hγ.mono h7).sub continuousOn_const).div_const v).add continuousOn_const
      have hne_u : ∀ t∈Icc (t₀ - δ) (t₀+δ),u t+(ε : ℂ)*I≠0:=by
        intro t ht
        simpa using (h6 ε hε0 hεδ 1 (right_mem_Icc.mpr zero_le_one) t ht).2
      rw [← L60 (by linarith) hv hc hne_u]
      congr 1;ext t;dsimp [u];field_simp [hv];ring
    rw [hH,hT]
    have hi1:=hg ε hε0 hεδ 1 (Or.inl rfl)
    have hi2:=hg ε hε0 hεδ (-1) (Or.inr rfl)
    simp only [one_mul,neg_mul,ofReal_neg,sub_neg_eq_add] at hi1 hi2
    have h37 : L92 (fun t : ℝ => ((t - t₀ : ℝ) : ℂ) - (ε : ℂ)*I) (t₀ - δ) (t₀+δ) =
        L92 (fun t : ℝ => ((t : ℂ) - (ε : ℂ)*I)) (-δ) δ:=by
      have hrep:=L71 (by linarith : -δ ≤ δ) (by linarith : t₀ - δ ≤ t₀+δ)
        (γ:=fun t : ℝ => (t : ℂ) - (ε : ℂ)*I) (φ:=fun t => t - t₀)
        (by fun_prop) (fun t _ h0 => by have:=congrArg Complex.im h0;simp at this;linarith)
        (by fun_prop) (fun t ⟨h1,h2⟩ => ⟨by linarith,by linarith⟩) (by ring) (by ring)
      exact hrep
    have h32 : L92 (fun t : ℝ => ((t - t₀ : ℝ) : ℂ)+(ε : ℂ)*I) (t₀ - δ) (t₀+δ) =
        L92 (fun t : ℝ => ((t : ℂ)+(ε : ℂ)*I)) (-δ) δ:=by
      have hrep:=L71 (by linarith : -δ ≤ δ) (by linarith : t₀ - δ ≤ t₀+δ)
        (γ:=fun t : ℝ => (t : ℂ)+(ε : ℂ)*I) (φ:=fun t => t - t₀)
        (by fun_prop) (fun t _ h0 => by have:=congrArg Complex.im h0;simp at this;linarith)
        (by fun_prop) (fun t ⟨h1,h2⟩ => ⟨by linarith,by linarith⟩) (by ring) (by ring)
      exact hrep
    linear_combination hi1 - hi2+h37 - h32
   refine Tendsto.congr' (hE.mono fun _ h => h.symm) ?_
   have h5 : ∀ z : ℂ,z∈Complex.slitPlane →
      Tendsto (fun ε : ℝ => Complex.log (z - (ε : ℂ)*I) -
        Complex.log (z+(ε : ℂ)*I)) (𝓝[Ioi 0] 0) (𝓝 0):=by
    intro z hz
    have hc:=L6 hz
    have h1 : Tendsto (fun ε : ℝ => z - (ε : ℂ)*I) (𝓝[Ioi 0] 0) (𝓝 z):=by
      have h : Continuous fun ε : ℝ => z - (ε : ℂ)*I:=by fun_prop
      simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0 : ℝ)))
    have h2 : Tendsto (fun ε : ℝ => z+(ε : ℂ)*I) (𝓝[Ioi 0] 0) (𝓝 z):=by
      have h : Continuous fun ε : ℝ => z+(ε : ℂ)*I:=by fun_prop
      simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0 : ℝ)))
    simpa using (hc.tendsto.comp h1).sub (hc.tendsto.comp h2)
   have h28 : u (t₀+δ)∈Complex.slitPlane:=by
    have hre : 0 < (u (t₀+δ)).re:=by
      have hp : ‖u (t₀+δ) - (δ : ℂ)‖ ≤ (1 / 8)*δ:=by
        have h1:=hN (t₀+δ) (right_mem_Icc.mpr (by linarith))
        simpa [add_sub_cancel_left,abs_of_pos hA] using h1
      have h2 : |(u (t₀+δ) - (δ : ℂ)).re| ≤ (1 / 8)*δ :=
        le_trans (abs_re_le_norm _) hp
      have h3:=(abs_le.mp h2).1
      rw [sub_re,ofReal_re] at h3
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
   have h24 : -(u (t₀ - δ))∈Complex.slitPlane:=by
    have hre : 0 < (-(u (t₀ - δ))).re:=by
      have hm : ‖u (t₀ - δ) - (-(δ : ℂ))‖ ≤ (1 / 8)*δ:=by
        have h1:=hN (t₀ - δ) (left_mem_Icc.mpr (by linarith))
        simpa [sub_sub_cancel_left,abs_neg,abs_of_pos hA] using h1
      have h2 : |(u (t₀ - δ) - (-(δ : ℂ))).re| ≤ (1 / 8)*δ :=
        le_trans (abs_re_le_norm _) hm
      have h3:=(abs_le.mp h2).2
      rw [sub_re,Complex.neg_re,ofReal_re] at h3
      rw [Complex.neg_re]
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
   have h30 : (δ : ℂ)∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hA))
   have h17:=h5 (u (t₀+δ)) h28
   have h19 : Tendsto (fun ε : ℝ => Complex.log (-(u (t₀ - δ) - (ε : ℂ)*I)) -
      Complex.log (-(u (t₀ - δ)+(ε : ℂ)*I))) (𝓝[Ioi 0] 0) (𝓝 0):=by
    have:=(h5 (-(u (t₀ - δ))) h24).neg
    simpa [neg_sub,sub_eq_add_neg,add_comm] using this
   have h22:=h5 (δ : ℂ) h30
   have h12 : Tendsto (fun ε : ℝ => Complex.log (-(-(δ : ℂ) - (ε : ℂ)*I)) -
      Complex.log (-(-(δ : ℂ)+(ε : ℂ)*I))) (𝓝[Ioi 0] 0) (𝓝 0):=by
    have:=(h5 (δ : ℂ) h30).neg
    simpa [neg_sub,sub_eq_add_neg,add_comm] using this
   have h21:=((((L28 hA).add h17).sub h19).sub h22).add h12
   simpa using h21
  have hF : (fun ε : ℝ =>
    L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 -
    L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1) =ᶠ[𝓝[Ioi 0] 0]
    (fun ε : ℝ =>
    (L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 (t₀ - δ) -
     L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 (t₀ - δ)) +
    (L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ) -
     L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ)) +
    (L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (t₀+δ) 1 -
     L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (t₀+δ) 1)):=by
   filter_upwards [h13] with ε ⟨hd1,hd2⟩
   have hs1 : L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 =
      L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 (t₀ - δ) +
      L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ) +
      L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (t₀+δ) 1:=by
    have hc1 : ContinuousOn (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (Icc 0 1) :=
      hγ.sub continuousOn_const
    have hne1 : ∀ t∈Icc (0 : ℝ) 1,γ t - (γ t₀+(ε : ℂ)*(I*v))≠0 :=
      fun t ht h0 => hd1 ⟨t,ht,sub_eq_zero.mp h0⟩
    rw [L63 (by linarith : 0 ≤ t₀+δ) ht1 hc1 hne1,
      L63 ht0 (by linarith : t₀ - δ ≤ t₀+δ)
        (hc1.mono (Icc_subset_Icc_right ht1))
        (fun t ht => hne1 t (Icc_subset_Icc_right ht1 ht))]
   have hs2 : L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1 =
      L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 (t₀ - δ) +
      L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (t₀ - δ) (t₀+δ) +
      L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (t₀+δ) 1:=by
    have hc2 : ContinuousOn (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (Icc 0 1) :=
      hγ.sub continuousOn_const
    have hne2 : ∀ t∈Icc (0 : ℝ) 1,γ t - (γ t₀ - (ε : ℂ)*(I*v))≠0 :=
      fun t ht h0 => hd2 ⟨t,ht,sub_eq_zero.mp h0⟩
    rw [L63 (by linarith : 0 ≤ t₀+δ) ht1 hc2 hne2,
      L63 ht0 (by linarith : t₀ - δ ≤ t₀+δ)
        (hc2.mono (Icc_subset_Icc_right ht1))
        (fun t ht => hne2 t (Icc_subset_Icc_right ht1 ht))]
   rw [hs1,hs2];ring
  refine Tendsto.congr' (hF.mono fun _ h => h.symm) ?_
  simpa using (hB.add hI).add hx
 have hR : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
   ‖(L92 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 -
    L92 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1) -
    2*Real.pi*I‖ < Real.pi:=by
  simpa [dist_eq_norm] using h4.eventually (Metric.ball_mem_nhds _ pi_pos)
 filter_upwards [h13,hR] with ε ⟨hd1,hd2⟩ hcl
 refine ⟨hd1,hd2,?_⟩
 have hc1 : ContinuousOn (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) (Icc 0 1) :=
  hγ.sub continuousOn_const
 have hc2 : ContinuousOn (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) (Icc 0 1) :=
  hγ.sub continuousOn_const
 have hne1 : ∀ t∈Icc (0 : ℝ) 1,γ t - (γ t₀+(ε : ℂ)*(I*v))≠0 :=
  fun t ht h0 => hd1 ⟨t,ht,sub_eq_zero.mp h0⟩
 have hne2 : ∀ t∈Icc (0 : ℝ) 1,γ t - (γ t₀ - (ε : ℂ)*(I*v))≠0 :=
  fun t ht h0 => hd2 ⟨t,ht,sub_eq_zero.mp h0⟩
 rw [L76 zero_le_one hc1 hne1 (by simp [hloop]),
  L76 zero_le_one hc2 hne2 (by simp [hloop])] at hcl
 set d : ℤ:=L89 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 -
  L89 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1
 have hdiff : ((L89 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 : ℂ) *
    (2*Real.pi*I) -
   (L89 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1 : ℂ) *
    (2*Real.pi*I)) - 2*Real.pi*I =
   ((d - 1 : ℤ) : ℂ)*(2*Real.pi*I):=by
  dsimp [d];push_cast;ring
 rw [hdiff,norm_mul,Complex.norm_intCast,norm_mul,norm_mul,Complex.norm_I,mul_one,
  norm_ofNat,norm_real,norm_eq_abs,abs_of_pos pi_pos] at hcl
 have h0 : |d - 1|=0:=by
  by_contra h40
  have h27 : (1 : ℝ) ≤ |((d - 1 : ℤ) : ℝ)|:=by
   rw [← Int.cast_abs]
   exact_mod_cast Int.one_le_abs (abs_ne_zero.mp h40)
  nlinarith [pi_pos]
 exact sub_eq_zero.mp (abs_eq_zero.mp h0)
end
section
open Set Metric Filter Topology
open scoped Classical
lemma L21 {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1) {z₀ : ℂ} (hz₀ : z₀ ∉ γ '' Icc 0 1) :
  ∀ᶠ z in 𝓝 z₀,L89 (fun t => γ t - z) 0 1=L89 (fun t => γ t - z₀) 0 1:=by
 let v0 : ℝ→ℝ:=fun t => max 0 (min 1 t)
 have h3 : ∀ t,v0 t∈Icc (0 : ℝ) 1:=fun t => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
 have hclamp_eq : ∀ t∈Icc (0 : ℝ) 1,v0 t=t:=fun t ⟨h1,h2⟩ => by
  simp [v0,min_eq_right h2,max_eq_right h1]
 let H : ℂ × ℝ→ℂ:=fun p => γ (v0 p.2) - p.1
 have h5 : Continuous H :=
  (hγ.comp_continuous ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_snd)
   fun p => h3 p.2).sub continuous_fst
 have h4 : IsClosed (γ '' Icc 0 1):=(isCompact_Icc.image_of_continuousOn hγ).isClosed
 have h7 : ∀ᶠ z in 𝓝 z₀,ContinuousOn (fun t => H (z,t)) (Icc 0 1) ∧
   (∀ t∈Icc (0 : ℝ) 1,H (z,t)≠0)∧H (z,0)=H (z,1):=by
  filter_upwards [h4.isOpen_compl.mem_nhds hz₀] with z hz
  refine ⟨(h5.comp (continuous_const.prodMk continuous_id)).continuousOn,?_,?_⟩
  ·
   intro t ht h0
   dsimp [H] at h0;rw [hclamp_eq t ht] at h0
   exact hz ⟨t,ht,sub_eq_zero.mp h0⟩
  ·
   dsimp [H];rw [hclamp_eq 0 (left_mem_Icc.mpr zero_le_one),
    hclamp_eq 1 (right_mem_Icc.mpr zero_le_one),hloop]
 have h8:=L35 zero_le_one (fun t _ => h5.continuousAt)
  (fun t ht h0 => by
   dsimp [H] at h0;rw [hclamp_eq t ht] at h0
   exact hz₀ ⟨t,ht,sub_eq_zero.mp h0⟩) h7
 have h6 : ∀ z,z ∉ γ '' Icc 0 1 →
   L89 (fun t => H (z,t)) 0 1=L89 (fun t => γ t - z) 0 1:=by
  intro z hz
  have hcH : ContinuousOn (fun t => H (z,t)) (Icc 0 1) :=
   (h5.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine L73 zero_le_one hcH ?_ ?_ ?_
  ·
   intro t ht h0;dsimp [H] at h0;rw [hclamp_eq t ht] at h0
   exact hz ⟨t,ht,sub_eq_zero.mp h0⟩
  ·
   dsimp [H];rw [hclamp_eq 0 (left_mem_Icc.mpr zero_le_one),
    hclamp_eq 1 (right_mem_Icc.mpr zero_le_one),hloop]
  · intro t ht;dsimp [H];rw [hclamp_eq t ht]
 filter_upwards [h8,h4.isOpen_compl.mem_nhds hz₀] with z hzeq hz
 rw [← h6 z hz,← h6 z₀ hz₀,hzeq]
lemma L26 {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1)
  {S : Set ℂ} (hS : IsPreconnected S) (hsub : S⊆(γ '' Icc 0 1)ᶜ)
  {a b : ℂ} (ha : a∈S) (hb : b∈S) :
  L89 (fun t => γ t - a) 0 1=L89 (fun t => γ t - b) 0 1:=by
 let f : ((γ '' Icc 0 1)ᶜ : Set ℂ)→ℤ:=fun z => L89 (fun t => γ t - z.1) 0 1
 have h0 : IsLocallyConstant f:=by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z₀
  have h1:=L21 hγ hloop z₀.2
  exact continuous_subtype_val.continuousAt.eventually h1
 have h2 : IsPreconnected ((Subtype.val : ((γ '' Icc 0 1)ᶜ : Set ℂ)→ℂ) ⁻¹' S):=by
  have h1 : IsPreconnected (S.preimage (Subtype.val : ((γ '' Icc 0 1)ᶜ : Set ℂ)→ℂ)):=by
   have h3 : Subtype.val '' ((Subtype.val : ((γ '' Icc 0 1)ᶜ : Set ℂ)→ℂ) ⁻¹' S)=S:=by
    ext x;simp only [mem_image,mem_preimage,Subtype.exists,exists_and_right,exists_eq_right]
    exact ⟨fun ⟨_,hx⟩ => hx,fun hx => ⟨hsub hx,hx⟩⟩
   exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (h3.symm ▸ hS)
  exact h1
 exact h0.apply_eq_of_isPreconnected h2 (x:=⟨a,hsub ha⟩) (y:=⟨b,hsub hb⟩) ha hb
lemma L10 {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1)
  {c : ℂ} {R : ℝ} (hsub : γ '' Icc 0 1⊆closedBall c R)
  {z : ℂ} (hz : z ∉ closedBall c R) :
  L89 (fun t => γ t - z) 0 1=0:=by
 have h5 : R < ‖c - z‖:=by
  simp only [mem_closedBall,not_le] at hz
  simpa [dist_comm,dist_eq_norm] using hz
 have h2 : c - z≠0:=by
  intro h0
  have h3 : z∈closedBall c R:=by
   have hzc : z=c:=(sub_eq_zero.mp h0).symm
   rw [hzc]
   have h4 : γ 0∈closedBall c R:=hsub ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩
   have h6 : 0 ≤ R:=le_trans dist_nonneg h4
   exact mem_closedBall_self h6
  exact hz h3
 have h1 : ContinuousOn (fun t => γ t - z) (Icc 0 1):=hγ.sub continuousOn_const
 apply L14 zero_le_one (inv_ne_zero h2) h1 (by simp [hloop])
 intro t ht
 apply L7
 have heq : (c - z)⁻¹*(γ t - z) - 1=(c - z)⁻¹*(γ t - c):=by
  field_simp [h2];ring
 rw [heq,norm_mul,norm_inv,inv_mul_lt_iff₀ (norm_pos_iff.mpr h2),mul_one]
 have hle : ‖γ t - c‖ ≤ R:=by simpa [mem_closedBall,dist_eq_norm] using hsub ⟨t,ht,rfl⟩
 exact lt_of_le_of_lt hle h5
lemma L37 {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1) (hinj : InjOn γ (Ico 0 1))
  {a b : ℂ} (ha : a ∉ γ '' Icc 0 1) (hb : b ∉ γ '' Icc 0 1)
  (hw : L89 (fun t => γ t - a) 0 1=L89 (fun t => γ t - b) 0 1) :
  connectedComponentIn (γ '' Icc 0 1)ᶜ a=connectedComponentIn (γ '' Icc 0 1)ᶜ b:=by
 have h6 : IsCompact (γ '' Icc 0 1):=isCompact_Icc.image_of_continuousOn hγ
 apply L49 h6 ha hb
 have hca : ContinuousOn (fun t => γ t - a) (Icc 0 1):=hγ.sub continuousOn_const
 have hcb : ContinuousOn (fun t => γ t - b) (Icc 0 1):=hγ.sub continuousOn_const
 have hna : ∀ t∈Icc (0 : ℝ) 1,γ t - a≠0:=fun t ht h0 => ha ⟨t,ht,sub_eq_zero.mp h0⟩
 have hnb : ∀ t∈Icc (0 : ℝ) 1,γ t - b≠0:=fun t ht h0 => hb ⟨t,ht,sub_eq_zero.mp h0⟩
 have hcq : ContinuousOn (fun t => (γ t - a) / (γ t - b)) (Icc 0 1):=hca.div hcb hnb
 have hnq : ∀ t∈Icc (0 : ℝ) 1,(γ t - a) / (γ t - b)≠0 :=
  fun t ht => div_ne_zero (hna t ht) (hnb t ht)
 obtain ⟨L,hL_cont,hL_exp⟩:=L68 zero_le_one hcq hnq
 have hc : L 1=L 0:=by
  have hlc : L92 (fun t => (γ t - a) / (γ t - b)) 0 1=L 1 - L 0 :=
   L42 zero_le_one hcq hnq hL_cont hL_exp
  rw [L83 zero_le_one hca hna hcb hnb,
   L76 zero_le_one hca hna (by simp [hloop]),
   L76 zero_le_one hcb hnb (by simp [hloop]),hw,sub_self] at hlc
  exact sub_eq_zero.mp hlc.symm
 have h8 : ∀ t₁∈Icc (0 : ℝ) 1,∀ t₂∈Icc (0 : ℝ) 1,γ t₁=γ t₂→L t₁=L t₂:=by
  intro t₁ ht1 t₂ ht2 hge
  by_cases h1 : t₁=1
  ·
   rw [h1,hc]
   rw [h1,← hloop] at hge
   by_cases h2 : t₂=1
   · rw [h2,hc]
   ·
    have:=hinj ⟨le_rfl,zero_lt_one⟩ ⟨ht2.1,lt_of_le_of_ne ht2.2 h2⟩ hge
    rw [this]
  ·
   by_cases h2 : t₂=1
   ·
    rw [h2,hc]
    rw [h2,← hloop] at hge
    have:=hinj ⟨ht1.1,lt_of_le_of_ne ht1.2 h1⟩ ⟨le_rfl,zero_lt_one⟩ hge
    rw [this]
   ·
    have:=hinj ⟨ht1.1,lt_of_le_of_ne ht1.2 h1⟩ ⟨ht2.1,lt_of_le_of_ne ht2.2 h2⟩ hge
    rw [this]
 let g : ℂ→ℂ:=fun z => if hz : z∈γ '' Icc 0 1 then L hz.choose else 0
 have h9 : ∀ t∈Icc (0 : ℝ) 1,g (γ t)=L t:=by
  intro t ht
  have hd : γ t∈γ '' Icc 0 1:=⟨t,ht,rfl⟩
  dsimp [g]
  rw [dif_pos hd]
  exact h8 hd.choose hd.choose_spec.1 t ht hd.choose_spec.2
 refine ⟨g,?_,?_⟩
 ·
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_iff_isClosed]
  intro F hF
  let S : Set ℝ:=Icc (0 : ℝ) 1∩L ⁻¹' F
  have h5 : IsCompact S:=by
   have h4 : IsClosed ((Subtype.val : Icc (0 : ℝ) 1→ℝ) ⁻¹' (L ⁻¹' F)) :=
    hF.preimage (continuousOn_iff_continuous_domRestrict.mp hL_cont)
   have : CompactSpace (Icc (0 : ℝ) 1):=isCompact_iff_compactSpace.mp isCompact_Icc
   have h1 : IsCompact (Subtype.val '' ((Subtype.val : Icc (0 : ℝ) 1→ℝ) ⁻¹' (L ⁻¹' F))) :=
    (isCompact_univ.of_isClosed_subset h4 (subset_univ _)).image continuous_subtype_val
   have h2 : Subtype.val '' ((Subtype.val : Icc (0 : ℝ) 1→ℝ) ⁻¹' (L ⁻¹' F))=S:=by
    ext t;simp [S]
   rwa [h2] at h1
  have h3 : IsClosed (γ '' S) :=
   (h5.image_of_continuousOn (hγ.mono inter_subset_left)).isClosed
  have h7 : ((γ '' Icc 0 1).domRestrict g) ⁻¹' F =
    (Subtype.val : (γ '' Icc 0 1 : Set ℂ)→ℂ) ⁻¹' (γ '' S):=by
   ext ⟨z,hz⟩
   simp only [mem_preimage,Set.domRestrict_apply,mem_image,S,mem_inter_iff]
   obtain ⟨t,ht,rfl⟩:=hz
   rw [h9 t ht]
   constructor
   · intro hLt;exact ⟨t,⟨ht,hLt⟩,rfl⟩
   ·
    rintro ⟨t',⟨ht',hLt'⟩,hge⟩
    rwa [← h8 t' ht' t ht hge]
  rw [h7]
  exact h3.preimage continuous_subtype_val
 ·
  intro z hz
  obtain ⟨t,ht,rfl⟩:=hz
  rw [h9 t ht,hL_exp t ht]
lemma L18 {γ : ℝ→ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1) (hinj : InjOn γ (Ico 0 1))
  {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
  Nonempty (Icc (0 : ℝ) 1 ≃ₜ ↥(γ '' (Icc 0 a∪Icc b 1))):=by
 set K : Set ℂ:=γ '' (Icc 0 a∪Icc b 1)
 let φ : ℝ→ℝ:=fun s =>
  if s ≤ 1 / 2 then b+2*s*(1 - b) else (2*s - 1)*a
 have h5 : ∀ s∈Icc (0 : ℝ) (1 / 2),φ s∈Icc b 1:=by
  intro s ⟨h0,h1⟩;dsimp [φ];rw [if_pos h1]
  exact ⟨by nlinarith,by nlinarith⟩
 have h3 : ∀ s∈Icc (1 / 2 : ℝ) 1,(2*s - 1)*a∈Icc 0 a:=by
  intro s ⟨h0,h1⟩;exact ⟨by nlinarith,by nlinarith⟩
 let ψ : ℝ→ℂ:=fun s => if s ≤ 1 / 2 then γ (b+2*s*(1 - b)) else γ ((2*s - 1)*a)
 have h6 : ContinuousOn ψ (Icc 0 1):=by
  have h9 : Icc (0 : ℝ) 1=Icc 0 (1 / 2)∪Icc (1 / 2) 1:=by
   ext s;simp only [mem_Icc,mem_union]
   constructor
   ·
    intro ⟨h0,h1⟩
    by_cases h : s ≤ 1 / 2
    · exact Or.inl ⟨h0,h⟩
    · exact Or.inr ⟨le_of_not_ge h,h1⟩
   · rintro (⟨h0,h1⟩ | ⟨h0,h1⟩) <;> constructor <;> linarith
  rw [h9]
  have h1 : ContinuousOn ψ (Icc 0 (1 / 2)):=by
   have hc : ContinuousOn (fun s => γ (b+2*s*(1 - b))) (Icc 0 (1 / 2)) :=
    hγ.comp (by fun_prop) fun s ⟨hs0,hs1⟩ => ⟨by nlinarith,by nlinarith⟩
   exact hc.congr fun s ⟨_,hs1⟩ => by dsimp [ψ];rw [if_pos hs1]
  have h2 : ContinuousOn ψ (Icc (1 / 2) 1):=by
   have hc : ContinuousOn (fun s => γ ((2*s - 1)*a)) (Icc (1 / 2) 1) :=
    hγ.comp (by fun_prop) fun s ⟨hs0,hs1⟩ => ⟨by nlinarith,by nlinarith⟩
   refine hc.congr fun s ⟨hs0,_⟩ => ?_
   dsimp [ψ]
   split_ifs with hle
   ·
    have hh : s=1 / 2:=le_antisymm hle hs0
    subst hh
    have h1' : b+2*(1 / 2 : ℝ)*(1 - b)=1:=by ring
    have h2' : (2*(1 / 2 : ℝ) - 1)*a=0:=by ring
    rw [h1',h2',hloop]
   · rfl
  exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
 have hψ_maps : ∀ s∈Icc (0 : ℝ) 1,ψ s∈K:=by
  intro s ⟨hs0,hs1⟩
  dsimp [ψ,K]
  split_ifs with hle
  · exact ⟨b+2*s*(1 - b),Or.inr ⟨by nlinarith,by nlinarith⟩,rfl⟩
  · exact ⟨(2*s - 1)*a,Or.inl ⟨by nlinarith,by nlinarith⟩,rfl⟩
 have h8 : InjOn ψ (Icc 0 1):=by
  intro s₁ hs1 s₂ hs2 heq
  dsimp [ψ] at heq
  by_cases h1 : s₁ ≤ 1 / 2 <;> by_cases h2 : s₂ ≤ 1 / 2
  ·
   rw [if_pos h1,if_pos h2] at heq
   by_cases h1eq : s₁=1 / 2
   ·
    subst h1eq
    have hv1 : b+2*(1 / 2 : ℝ)*(1 - b)=1:=by ring
    rw [hv1,← hloop] at heq
    by_cases h2eq : s₂=1 / 2
    · exact h2eq.symm
    ·
     have hlt : b+2*s₂*(1 - b) < 1:=by nlinarith [lt_of_le_of_ne h2 h2eq]
     have h0eq:=hinj ⟨le_rfl,zero_lt_one⟩ ⟨by nlinarith [hs2.1],hlt⟩ heq
     nlinarith [hs2.1]
   ·
    by_cases h2eq : s₂=1 / 2
    ·
     subst h2eq
     have hv2 : b+2*(1 / 2 : ℝ)*(1 - b)=1:=by ring
     rw [hv2,← hloop] at heq
     have hlt : b+2*s₁*(1 - b) < 1:=by nlinarith [lt_of_le_of_ne h1 h1eq]
     have h0eq:=hinj ⟨by nlinarith [hs1.1],hlt⟩ ⟨le_rfl,zero_lt_one⟩ heq
     nlinarith [hs1.1]
    ·
     have hlt1 : b+2*s₁*(1 - b) < 1:=by nlinarith [lt_of_le_of_ne h1 h1eq]
     have hlt2 : b+2*s₂*(1 - b) < 1:=by nlinarith [lt_of_le_of_ne h2 h2eq]
     have heq':=hinj ⟨by nlinarith [hs1.1],hlt1⟩ ⟨by nlinarith [hs2.1],hlt2⟩ heq
     nlinarith
  ·
   rw [if_pos h1,if_neg h2] at heq
   have hd : 1 / 2 < s₂:=lt_of_not_ge h2
   by_cases h1eq : s₁=1 / 2
   ·
    subst h1eq
    have hv1 : b+2*(1 / 2 : ℝ)*(1 - b)=1:=by ring
    rw [hv1,← hloop] at heq
    have hlt2 : (2*s₂ - 1)*a < 1:=by nlinarith [hs2.2]
    have h0eq:=hinj ⟨le_rfl,zero_lt_one⟩ ⟨by nlinarith,hlt2⟩ heq
    nlinarith
   ·
    have hlt1 : b+2*s₁*(1 - b) < 1:=by nlinarith [lt_of_le_of_ne h1 h1eq]
    have hlt2 : (2*s₂ - 1)*a < 1:=by nlinarith [hs2.2]
    have heq':=hinj ⟨by nlinarith [hs1.1],hlt1⟩ ⟨by nlinarith,hlt2⟩ heq
    nlinarith [hs1.1,hs2.2]
  ·
   rw [if_neg h1,if_pos h2] at heq
   have hb : 1 / 2 < s₁:=lt_of_not_ge h1
   by_cases h2eq : s₂=1 / 2
   ·
    subst h2eq
    have hv2 : b+2*(1 / 2 : ℝ)*(1 - b)=1:=by ring
    rw [hv2,← hloop] at heq
    have hlt1 : (2*s₁ - 1)*a < 1:=by nlinarith [hs1.2]
    have h0eq:=hinj ⟨by nlinarith,hlt1⟩ ⟨le_rfl,zero_lt_one⟩ heq
    nlinarith
   ·
    have hlt1 : (2*s₁ - 1)*a < 1:=by nlinarith [hs1.2]
    have hlt2 : b+2*s₂*(1 - b) < 1:=by nlinarith [lt_of_le_of_ne h2 h2eq]
    have heq':=hinj ⟨by nlinarith,hlt1⟩ ⟨by nlinarith [hs2.1],hlt2⟩ heq
    nlinarith [hs1.2,hs2.1]
  ·
   rw [if_neg h1,if_neg h2] at heq
   have hlt1 : (2*s₁ - 1)*a < 1:=by nlinarith [hs1.2,lt_of_not_ge h1]
   have hlt2 : (2*s₂ - 1)*a < 1:=by nlinarith [hs2.2,lt_of_not_ge h2]
   have heq':=hinj ⟨by nlinarith [lt_of_not_ge h1],hlt1⟩ ⟨by nlinarith [lt_of_not_ge h2],hlt2⟩ heq
   nlinarith
 have h4 : ψ '' Icc 0 1=K:=by
  refine Set.Subset.antisymm (by rintro _ ⟨s,hs,rfl⟩;exact hψ_maps s hs) ?_
  rintro _ ⟨t,ht,rfl⟩
  rcases ht with ⟨ht0,hta⟩ | ⟨htb,ht1⟩
  ·
   by_cases ht0' : t=0
   ·
    subst ht0'
    refine ⟨1 / 2,⟨by norm_num,by norm_num⟩,?_⟩
    dsimp [ψ];rw [if_pos le_rfl]
    have : b+2*(1 / 2 : ℝ)*(1 - b)=1:=by ring
    rw [this,hloop]
   ·
    set s:=(1+t / a) / 2
    have ha : 0 < t:=lt_of_le_of_ne ht0 (Ne.symm ht0')
    have hf : 1 / 2 < s:=by dsimp [s];have : 0 < t / a:=div_pos ha ha0;linarith
    have hg : s ≤ 1:=by dsimp [s];have : t / a ≤ 1:=(div_le_one ha0).mpr hta;linarith
    refine ⟨s,⟨by linarith,hg⟩,?_⟩
    dsimp [ψ];rw [if_neg (not_le_of_gt hf)]
    congr 1;dsimp [s];field_simp [ha0.ne'];ring
  ·
   set s:=(t - b) / (2*(1 - b))
   have h1b : 0 < 1 - b:=sub_pos.mpr hb1
   have hs0 : 0 ≤ s:=div_nonneg (sub_nonneg.mpr htb) (by linarith)
   have hs1 : s ≤ 1 / 2:=by
    dsimp [s]
    rw [div_le_iff₀ (by linarith : 0 < 2*(1 - b))]
    linarith
   refine ⟨s,⟨hs0,by linarith⟩,?_⟩
   dsimp [ψ];rw [if_pos hs1]
   congr 1;dsimp [s];field_simp [h1b.ne'];ring
 let f : Icc (0 : ℝ) 1→K:=fun s => ⟨ψ s.1,hψ_maps s.1 s.2⟩
 have h7 : Continuous f :=
  Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h6) _
 have he : Function.Bijective f:=by
  refine ⟨fun s₁ s₂ h => Subtype.ext (h8 s₁.2 s₂.2 (congrArg Subtype.val h)),?_⟩
  rintro ⟨z,hz⟩
  rw [← h4] at hz
  obtain ⟨s,hs,rfl⟩:=hz
  exact ⟨⟨s,hs⟩,rfl⟩
 have : CompactSpace (Icc (0 : ℝ) 1):=isCompact_iff_compactSpace.mp isCompact_Icc
 exact ⟨h7.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f he)⟩
lemma L13 {γ : ℝ→ℂ} {t₀ : ℝ} {v : ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1) (hinj : InjOn γ (Ico 0 1))
  (ht₀ : t₀∈Ioo (0 : ℝ) 1) (hsd : HasStrictDerivAt γ v t₀) (hv : v≠0) :
  ∃ (δ' ρ ε : ℝ),0 < δ'∧Icc (t₀ - δ') (t₀+δ')⊆Ioo 0 1∧0 < ρ∧0 < ε ∧
   γ '' Icc (t₀ - δ') (t₀+δ')⊆ball (γ t₀) ρ ∧
   γ t₀+(ε : ℂ)*(I*v) ∉ γ '' Icc 0 1 ∧
   γ t₀ - (ε : ℂ)*(I*v) ∉ γ '' Icc 0 1 ∧
   L89 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 -
     L89 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1=1 ∧
   ∀ z∈ball (γ t₀) ρ \ (γ '' Icc 0 1),
     L89 (fun t => γ t - z) 0 1 =
      L89 (fun t => γ t - (γ t₀+(ε : ℂ)*(I*v))) 0 1 ∨
     L89 (fun t => γ t - z) 0 1 =
      L89 (fun t => γ t - (γ t₀ - (ε : ℂ)*(I*v))) 0 1:=by
 let u : ℝ→ℂ:=fun t => (γ t - γ t₀) / v
 have hA : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀,t₀),
   ‖(u p.1 - u p.2) - ((p.1 - p.2 : ℝ) : ℂ)‖ ≤ (1 / 4 : ℝ)*|p.1 - p.2|:=by
  have hb:=hsd.isLittleO.bound (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (norm_pos_iff.mpr hv))
  filter_upwards [hb] with p hp
  have heq : (u p.1 - u p.2) - ((p.1 - p.2 : ℝ) : ℂ) =
     (γ p.1 - γ p.2 - ((p.1 - p.2 : ℝ) : ℂ)*v) / v:=by
   dsimp [u]
   field_simp [hv]
   ring
  rw [heq,norm_div,div_le_iff₀ (norm_pos_iff.mpr hv)]
  have hp' : ‖γ p.1 - γ p.2 - ((p.1 - p.2 : ℝ) : ℂ)*v‖ ≤ (1 / 4*‖v‖)*|p.1 - p.2|:=by
   simpa [norm_eq_abs,real_smul] using hp
  linarith
 rw [nhds_prod_eq,Filter.eventually_prod_iff] at hA
 obtain ⟨P1,hP1,P2,hP2,hP12⟩:=hA
 obtain ⟨δ₁,hδ₁,hB1⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem hP1 hP2)
 set δ : ℝ:=min (δ₁ / 2) (min t₀ (1 - t₀) / 2)
 have hδ : 0 < δ:=lt_min (half_pos hδ₁) (half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2)))
 have hw : Icc (t₀ - δ) (t₀+δ)⊆Ioo 0 1:=by
  intro t ⟨h1,h2⟩
  have hd1 : δ ≤ t₀ / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hd2 : δ ≤ (1 - t₀) / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
 have hz : Icc (t₀ - δ) (t₀+δ)⊆Icc 0 1:=hw.trans Ioo_subset_Icc_self
 have ho : ∀ t₁∈Icc (t₀ - δ) (t₀+δ),∀ t₂∈Icc (t₀ - δ) (t₀+δ),
   ‖(u t₁ - u t₂) - ((t₁ - t₂ : ℝ) : ℂ)‖ ≤ (1 / 4 : ℝ)*|t₁ - t₂|:=by
  intro t₁ ht1 t₂ ht2
  have h1 : t₁∈ball t₀ δ₁:=by
   rw [mem_ball,dist_eq,abs_lt]
   have hd0 : δ ≤ δ₁ / 2:=min_le_left _ _
   constructor <;> linarith [ht1.1,ht1.2]
  have h2 : t₂∈ball t₀ δ₁:=by
   rw [mem_ball,dist_eq,abs_lt]
   have hd0 : δ ≤ δ₁ / 2:=min_le_left _ _
   constructor <;> linarith [ht2.1,ht2.2]
  exact hP12 (hB1 h1).1 (hB1 h2).2
 have hj : ∀ t₁∈Icc (t₀ - δ) (t₀+δ),∀ t₂∈Icc (t₀ - δ) (t₀+δ),
   t₁ ≤ t₂→(3 / 4 : ℝ)*(t₂ - t₁) ≤ (u t₂).re - (u t₁).re:=by
  intro t₁ ht1 t₂ ht2 hle
  have hp:=ho t₂ ht2 t₁ ht1
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hp
  have hre:=le_trans (abs_re_le_norm _) hp
  have hge:=(abs_le.mp hre).1
  simp only [sub_re,ofReal_re] at hge
  linarith
 have hk : ∀ t∈Icc (t₀ - δ) (t₀+δ),|(u t).im| ≤ (1 / 4 : ℝ)*|t - t₀|:=by
  intro t ht
  have hp:=ho t ht t₀ ⟨by linarith,by linarith⟩
  have hu0 : u t₀=0:=by simp [u]
  rw [hu0,sub_zero] at hp
  have him:=le_trans (Complex.abs_im_le_norm _) hp
  simpa using him
 have h4 : IsCompact (Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1):=isCompact_Icc.union isCompact_Icc
 have hf : (Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1).Nonempty :=
  ⟨0,Or.inl ⟨le_rfl,(hw (left_mem_Icc.mpr (by linarith))).1.le⟩⟩
 have hc : Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1⊆Icc 0 1 :=
  union_subset (Icc_subset_Icc_right (hz (left_mem_Icc.mpr (by linarith))).2)
   (Icc_subset_Icc_left (hz (right_mem_Icc.mpr (by linarith))).1)
 obtain ⟨t_out,ht_out,hmin_out⟩:=h4.exists_isMinOn hf
  (((hγ.mono hc).sub continuousOn_const).norm)
 set d_out : ℝ:=‖γ t_out - γ t₀‖
 have hx : 0 < d_out:=by
  rw [norm_pos_iff]
  intro h0
  have heq : γ t_out=γ t₀:=sub_eq_zero.mp h0
  rcases ht_out with h1 | h2
  ·
   have:=hinj ⟨h1.1,lt_trans (by linarith [h1.2]) ht₀.2⟩ ⟨ht₀.1.le,ht₀.2⟩ heq
   linarith [h1.2]
  ·
   by_cases ht1 : t_out=1
   ·
     rw [ht1,← hloop] at heq
     have:=hinj ⟨le_rfl,zero_lt_one⟩ ⟨ht₀.1.le,ht₀.2⟩ heq
     linarith [ht₀.1]
   ·
     have:=hinj ⟨by linarith [h2.1,ht₀.1],lt_of_le_of_ne h2.2 ht1⟩ ⟨ht₀.1.le,ht₀.2⟩ heq
     linarith [h2.1]
 set R_u : ℝ:=min (δ / 4) (d_out / (4*‖v‖))
 have hRu : 0 < R_u:=lt_min (by linarith) (div_pos hx (by positivity))
 have hC:=L78 hγ hloop hinj ht₀ hsd.hasDerivAt hv
 have hev:=Filter.Eventually.and hC (Ioo_mem_nhdsGT (half_pos hRu))
 obtain ⟨ε,⟨hnp,hnm,hwjump⟩,⟨hε0,hεlt⟩⟩:=hev.exists
 set ρ : ℝ:=(R_u / 2)*‖v‖
 have hρ : 0 < ρ:=mul_pos (half_pos hRu) (norm_pos_iff.mpr hv)
 set δ' : ℝ:=min (δ / 2) (R_u / 4)
 have hF : 0 < δ':=lt_min (half_pos hδ) (by linarith)
 have hn : Icc (t₀ - δ') (t₀+δ')⊆Ioo 0 1 :=
  (Icc_subset_Icc (by linarith [min_le_left (δ / 2) (R_u / 4)])
   (by linarith [min_le_left (δ / 2) (R_u / 4)])).trans hw
 refine ⟨δ',ρ,ε,hF,hn,hρ,hε0,?_,hnp,hnm,hwjump,?_⟩
 ·
  rintro _ ⟨t,ht,rfl⟩
  rw [mem_ball,dist_eq_norm]
  have htI : t∈Icc (t₀ - δ) (t₀+δ) :=
   ⟨by linarith [ht.1,min_le_left (δ / 2) (R_u / 4)],
    by linarith [ht.2,min_le_left (δ / 2) (R_u / 4)]⟩
  have hp:=ho t htI t₀ ⟨by linarith,by linarith⟩
  have hu0 : u t₀=0:=by simp [u]
  rw [hu0,sub_zero] at hp
  have hun : ‖u t‖ ≤ (5 / 4 : ℝ)*|t - t₀|:=by
   calc
       ‖u t‖=‖(u t - ((t - t₀ : ℝ) : ℂ))+((t - t₀ : ℝ) : ℂ)‖:=by ring_nf
     _ ≤ ‖u t - ((t - t₀ : ℝ) : ℂ)‖+‖((t - t₀ : ℝ) : ℂ)‖:=norm_add_le _ _
     _ ≤ (1 / 4)*|t - t₀|+|t - t₀|:=by
      rw [norm_real,norm_eq_abs];linarith
     _=(5 / 4)*|t - t₀|:=by ring
  have hH : |t - t₀| ≤ δ':=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hI : ‖γ t - γ t₀‖=‖u t‖*‖v‖:=by
   dsimp [u];rw [norm_div,div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne']
  rw [hI]
  have h1 : ‖u t‖ < R_u / 2:=by
   have : δ' ≤ R_u / 4:=min_le_right _ _
   linarith
  exact mul_lt_mul_of_pos_right h1 (norm_pos_iff.mpr hv)
 ·
  intro z ⟨hzB,hzΓ⟩
  set w : ℂ:=(z - γ t₀) / v
  have hl : ‖w‖ < R_u / 2:=by
   rw [mem_ball,dist_eq_norm] at hzB
   dsimp [w,ρ] at hzB ⊢
   rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr hv)]
   exact hzB
  have hwx : |w.re| < R_u / 2:=lt_of_le_of_lt (abs_re_le_norm w) hl
  have hwy : |w.im| < R_u / 2:=lt_of_le_of_lt (Complex.abs_im_le_norm w) hl
  have he : ∀ q : ℂ,‖q‖ < 2*R_u→(∀ t∈Icc (t₀ - δ) (t₀+δ),u t≠q) →
     γ t₀+q*v ∉ γ '' Icc 0 1:=by
   intro q hq hno ⟨t,ht,hteq⟩
   by_cases htI : t∈Icc (t₀ - δ) (t₀+δ)
   ·
     apply hno t htI
     dsimp [u];rw [hteq];field_simp [hv];ring
   ·
     have hD : t∈Icc 0 (t₀ - δ)∪Icc (t₀+δ) 1:=by
      simp only [mem_Icc,not_and_or,not_le] at htI
      rcases htI with h1 | h2
      · exact Or.inl ⟨ht.1,h1.le⟩
      · exact Or.inr ⟨h2.le,ht.2⟩
     have hge : d_out ≤ ‖γ t - γ t₀‖:=hmin_out hD
     have hlt : ‖γ t - γ t₀‖ < d_out:=by
      have hsub : γ t - γ t₀=q*v:=by linear_combination hteq
      rw [hsub,norm_mul]
      have h1 : 2*R_u*‖v‖ ≤ d_out / 2:=by
        have hR1 : R_u ≤ d_out / (4*‖v‖):=min_le_right _ _
        have h2:=mul_le_mul_of_nonneg_right hR1 (norm_nonneg v)
        have hvn : ‖v‖≠0:=(norm_pos_iff.mpr hv).ne'
        have h3 : d_out / (4*‖v‖)*‖v‖=d_out / 4:=by field_simp [hvn]
        linarith
      have h2 : ‖q‖*‖v‖ < 2*R_u*‖v‖:=mul_lt_mul_of_pos_right hq (norm_pos_iff.mpr hv)
      linarith
     linarith
  have h5 : ContinuousOn (fun t => (u t).re) (Icc (t₀ - δ) (t₀+δ)) :=
   Complex.continuous_re.comp_continuousOn (((hγ.mono hz).sub continuousOn_const).div_const v)
  have hi : (u (t₀ - δ)).re ≤ w.re:=by
   have h1:=hj (t₀ - δ) (left_mem_Icc.mpr (by linarith)) t₀ ⟨by linarith,by linarith⟩ (by linarith)
   have hu0 : (u t₀).re=0:=by simp [u]
   have hRδ : R_u ≤ δ / 4:=min_le_left _ _
   linarith [(abs_lt.mp hwx).1]
  have h6 : w.re ≤ (u (t₀+δ)).re:=by
   have h1:=hj t₀ ⟨by linarith,by linarith⟩ (t₀+δ) (right_mem_Icc.mpr (by linarith)) (by linarith)
   have hu0 : (u t₀).re=0:=by simp [u]
   have hRδ : R_u ≤ δ / 4:=min_le_left _ _
   linarith [(abs_lt.mp hwx).2]
  obtain ⟨t_w,ht_w,htw_re⟩:=intermediate_value_Icc (by linarith : t₀ - δ ≤ t₀+δ) h5
   ⟨hi,h6⟩
  dsimp only at htw_re
  have hg : ∀ t∈Icc (t₀ - δ) (t₀+δ),(u t).re=w.re→t=t_w:=by
   intro t ht htre
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have:=hj t ht t_w ht_w hlt.le;linarith
   · have:=hj t_w ht_w t ht hgt.le;linarith
  have h9 : w.im≠(u t_w).im:=by
   intro him
   have hE : u t_w=w:=Complex.ext htw_re him.symm
   apply hzΓ
   refine ⟨t_w,hz ht_w,?_⟩
   dsimp [u,w] at hE
   have h1:=congrArg (·*v) hE
   rw [div_mul_cancel₀ _ hv,div_mul_cancel₀ _ hv] at h1
   linear_combination h1
  have h8 : ∀ t∈Icc (t₀ - δ) (t₀+δ),|(u t).re| ≤ R_u / 2→|(u t).im| < R_u / 2:=by
   intro t ht hre
   have hm : (3 / 4 : ℝ)*|t - t₀| ≤ |(u t).re|:=by
     have hu0 : (u t₀).re=0:=by simp [u]
     rcases le_total t₀ t with hle | hle
     ·
      have h1:=hj t₀ ⟨by linarith,by linarith⟩ t ht hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hu0,sub_zero] at h1
      rw [abs_of_nonneg (by linarith)];exact h1
     ·
      have h1:=hj t ht t₀ ⟨by linarith,by linarith⟩ hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      rw [hu0,zero_sub] at h1
      rw [abs_of_nonpos (by linarith)];linarith
   have him:=hk t ht
   linarith
  have hu : ∀ q₁ q₂ : ℂ,
     (∀ s∈Icc (0 : ℝ) 1,‖(1 - (s : ℂ))*q₁+(s : ℂ)*q₂‖ < 2*R_u) →
     (∀ s∈Icc (0 : ℝ) 1,∀ t∈Icc (t₀ - δ) (t₀+δ),
      u t≠(1 - (s : ℂ))*q₁+(s : ℂ)*q₂) →
     L89 (fun t => γ t - (γ t₀+q₁*v)) 0 1 =
     L89 (fun t => γ t - (γ t₀+q₂*v)) 0 1:=by
   intro q₁ q₂ hnorm hno
   let seg : ℝ→ℂ:=fun s => γ t₀+((1 - (s : ℂ))*q₁+(s : ℂ)*q₂)*v
   have hG : IsPreconnected (seg '' Icc (0 : ℝ) 1) :=
     isPreconnected_Icc.image seg (by fun_prop : Continuous seg).continuousOn
   have hsub : seg '' Icc (0 : ℝ) 1⊆(γ '' Icc 0 1)ᶜ:=by
     rintro _ ⟨s,hs,rfl⟩
     exact he _ (hnorm s hs) (hno s hs)
   have h0 : γ t₀+q₁*v∈seg '' Icc (0 : ℝ) 1 :=
     ⟨0,left_mem_Icc.mpr zero_le_one,by simp [seg]⟩
   have h1 : γ t₀+q₂*v∈seg '' Icc (0 : ℝ) 1 :=
     ⟨1,right_mem_Icc.mpr zero_le_one,by simp [seg]⟩
   exact L26 hγ hloop hG hsub h0 h1
  have hB : z=γ t₀+w*v:=by dsimp [w];rw [div_mul_cancel₀ _ hv];ring
  have hr : γ t₀+(ε : ℂ)*(I*v)=γ t₀+((ε : ℂ)*I)*v:=by ring
  have hy : γ t₀ - (ε : ℂ)*(I*v)=γ t₀+(-((ε : ℂ)*I))*v:=by ring
  set h : ℝ:=R_u / 2
  have hh : 0 < h:=half_pos hRu
  rcases lt_or_gt_of_ne h9 with hlt | hgt
  ·
   right
   rw [hB,hy]
   set q1 : ℂ:=⟨w.re,-h⟩
   set q2 : ℂ:=⟨0,-h⟩
   have hnorm_seg : ∀ a b : ℂ,‖a‖ < 2*R_u→‖b‖ < 2*R_u →
      ∀ s∈Icc (0 : ℝ) 1,‖(1 - (s : ℂ))*a+(s : ℂ)*b‖ < 2*R_u:=by
     intro a b ha hb s hs
     calc
         ‖(1 - (s : ℂ))*a+(s : ℂ)*b‖
        ≤ ‖(1 - (s : ℂ))*a‖+‖(s : ℂ)*b‖:=norm_add_le _ _
      _=(1 - s)*‖a‖+s*‖b‖:=by
        rw [norm_mul,norm_mul,
          show 1 - (s : ℂ)=((1 - s : ℝ) : ℂ) by push_cast;ring,
          norm_real,norm_real,norm_eq_abs,norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
      _ < (1 - s)*(2*R_u)+s*(2*R_u):=by
        have h1 : (1 - s)*‖a‖ ≤ (1 - s)*(2*R_u):=mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hs.2)
        have h2 : s*‖b‖ ≤ s*(2*R_u):=mul_le_mul_of_nonneg_left hb.le hs.1
        by_cases hs0 : s=0
        · rw [hs0];linarith
        ·
          have hspos : 0 < s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have h2' : s*‖b‖ < s*(2*R_u):=mul_lt_mul_of_pos_left hb hspos
          linarith
      _=2*R_u:=by ring
   have hnq1 : ‖q1‖ < 2*R_u:=by
     have h1 : ‖q1‖ ≤ |q1.re|+|q1.im|:=Complex.norm_le_abs_re_add_abs_im q1
     have hre : q1.re=w.re:=rfl
     have him : q1.im=-h:=rfl
     rw [hre,him,abs_neg,abs_of_pos hh] at h1
     have hh_eq : h=R_u / 2:=rfl
     linarith
   have hnq2 : ‖q2‖ < 2*R_u:=by
     have h1 : ‖q2‖ ≤ |q2.re|+|q2.im|:=Complex.norm_le_abs_re_add_abs_im q2
     have hre : q2.re=0:=rfl
     have him : q2.im=-h:=rfl
     rw [hre,him,abs_zero,abs_neg,abs_of_pos hh] at h1
     have hh_eq : h=R_u / 2:=rfl
     linarith
   have hneps : ‖-((ε : ℂ)*I)‖ < 2*R_u:=by
     rw [norm_neg,norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0,
      Complex.norm_I,mul_one]
     have hh_eq : h=R_u / 2:=rfl;linarith
   have hs1 : L89 (fun t => γ t - (γ t₀+w*v)) 0 1 =
      L89 (fun t => γ t - (γ t₀+q1*v)) 0 1:=by
     apply hu w q1 (hnorm_seg w q1 (by have hh_eq : h=R_u / 2:=rfl;linarith) hnq1)
     intro s hs t ht heq
     have hre : (u t).re=w.re:=by
      have:=congrArg Complex.re heq
      simp only [add_re,mul_re,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,sub_zero,q1] at this
      linarith
     have httw : t=t_w:=hg t ht hre
     rw [httw] at heq
     have him : (u t_w).im=(1 - s)*w.im+s*(-h):=by
      have h1:=congrArg Complex.im heq
      simp only [add_im,mul_im,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,add_zero,q1] at h1
      exact h1
     have hd : -h < (u t_w).im:=by
      have:=h8 t_w ht_w (by rw [htw_re];exact hwx.le)
      exact (abs_lt.mp this).1
     have h1 : (1 - s)*w.im+s*(-h) < (1 - s)*(u t_w).im+s*(u t_w).im:=by
      by_cases hs0 : s=0
      · rw [hs0];linarith
      ·
        have hspos : 0 < s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have ha : (1 - s)*w.im ≤ (1 - s)*(u t_w).im:=mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.mpr hs.2)
        have hb : s*(-h) < s*(u t_w).im:=mul_lt_mul_of_pos_left hd hspos
        linarith
     linarith
   have hs2 : L89 (fun t => γ t - (γ t₀+q1*v)) 0 1 =
      L89 (fun t => γ t - (γ t₀+q2*v)) 0 1:=by
     apply hu q1 q2 (hnorm_seg q1 q2 hnq1 hnq2)
     intro s hs t ht heq
     have hre : |(u t).re| ≤ R_u / 2:=by
      have h1:=congrArg Complex.re heq
      simp only [add_re,mul_re,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,sub_zero,mul_zero,add_zero,q1,q2] at h1
      rw [h1,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      have hh_eq : h=R_u / 2:=rfl
      nlinarith [hs.1,hs.2,hwx,abs_nonneg w.re]
     have him : (u t).im=-h:=by
      have h1:=congrArg Complex.im heq
      simp only [add_im,mul_im,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,add_zero,q1,q2] at h1
      have : (1 - s)*(-h)+s*(-h)=-h:=by ring
      linarith
     have:=h8 t ht hre
     rw [him,abs_neg,abs_of_pos hh] at this
     have hh_eq : h=R_u / 2:=rfl
     linarith
   have hs3 : L89 (fun t => γ t - (γ t₀+q2*v)) 0 1 =
      L89 (fun t => γ t - (γ t₀+(-((ε : ℂ)*I))*v)) 0 1:=by
     apply hu q2 (-((ε : ℂ)*I)) (hnorm_seg q2 _ hnq2 hneps)
     intro s hs t ht heq
     have hre : (u t).re=0:=by
      have h1:=congrArg Complex.re heq
      simp [q2] at h1
      exact h1
     have htt0 : t=t₀:=by
      by_contra hne
      have hu0 : (u t₀).re=0:=by simp [u]
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have:=hj t ht t₀ ⟨by linarith,by linarith⟩ h1.le;linarith
      · have:=hj t₀ ⟨by linarith,by linarith⟩ t ht h2.le;linarith
     rw [htt0] at heq
     have him : (u t₀).im=(1 - s)*(-h)+s*(-ε):=by
      have h1:=congrArg Complex.im heq
      simp [q2] at h1
      linarith
     have hu0 : (u t₀).im=0:=by simp [u]
     rw [hu0] at him
     have hK : (1 - s)*(-h)+s*(-ε) < 0:=by
      by_cases hs0 : s=0
      · rw [hs0];linarith
      ·
        have hspos : 0 < s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have ha : (1 - s)*(-h) ≤ 0:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (by linarith)
        have hb : s*(-ε) < 0:=mul_neg_of_pos_of_neg hspos (by linarith)
        linarith
     linarith
   exact hs1.trans (hs2.trans hs3)
  ·
   left
   rw [hB,hr]
   set q1 : ℂ:=⟨w.re,h⟩
   set q2 : ℂ:=⟨0,h⟩
   have hnorm_seg : ∀ a b : ℂ,‖a‖ < 2*R_u→‖b‖ < 2*R_u →
      ∀ s∈Icc (0 : ℝ) 1,‖(1 - (s : ℂ))*a+(s : ℂ)*b‖ < 2*R_u:=by
     intro a b ha hb s hs
     calc
         ‖(1 - (s : ℂ))*a+(s : ℂ)*b‖
        ≤ ‖(1 - (s : ℂ))*a‖+‖(s : ℂ)*b‖:=norm_add_le _ _
      _=(1 - s)*‖a‖+s*‖b‖:=by
        rw [norm_mul,norm_mul,
          show 1 - (s : ℂ)=((1 - s : ℝ) : ℂ) by push_cast;ring,
          norm_real,norm_real,norm_eq_abs,norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
      _ < (1 - s)*(2*R_u)+s*(2*R_u):=by
        have h1 : (1 - s)*‖a‖ ≤ (1 - s)*(2*R_u):=mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hs.2)
        by_cases hs0 : s=0
        · rw [hs0];linarith
        ·
          have hspos : 0 < s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have h2' : s*‖b‖ < s*(2*R_u):=mul_lt_mul_of_pos_left hb hspos
          linarith
      _=2*R_u:=by ring
   have hnq1 : ‖q1‖ < 2*R_u:=by
     have h1 : ‖q1‖ ≤ |q1.re|+|q1.im|:=Complex.norm_le_abs_re_add_abs_im q1
     have hre : q1.re=w.re:=rfl
     have him : q1.im=h:=rfl
     rw [hre,him,abs_of_pos hh] at h1
     have hh_eq : h=R_u / 2:=rfl
     linarith
   have hnq2 : ‖q2‖ < 2*R_u:=by
     have h1 : ‖q2‖ ≤ |q2.re|+|q2.im|:=Complex.norm_le_abs_re_add_abs_im q2
     have hre : q2.re=0:=rfl
     have him : q2.im=h:=rfl
     rw [hre,him,abs_zero,abs_of_pos hh] at h1
     have hh_eq : h=R_u / 2:=rfl
     linarith
   have hneps : ‖(ε : ℂ)*I‖ < 2*R_u:=by
     rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0,
      Complex.norm_I,mul_one]
     have hh_eq : h=R_u / 2:=rfl;linarith
   have hs1 : L89 (fun t => γ t - (γ t₀+w*v)) 0 1 =
      L89 (fun t => γ t - (γ t₀+q1*v)) 0 1:=by
     apply hu w q1 (hnorm_seg w q1 (by have hh_eq : h=R_u / 2:=rfl;linarith) hnq1)
     intro s hs t ht heq
     have hre : (u t).re=w.re:=by
      have:=congrArg Complex.re heq
      simp only [add_re,mul_re,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,sub_zero,q1] at this
      linarith
     have httw : t=t_w:=hg t ht hre
     rw [httw] at heq
     have him : (u t_w).im=(1 - s)*w.im+s*h:=by
      have h1:=congrArg Complex.im heq
      simp only [add_im,mul_im,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,add_zero,q1] at h1
      exact h1
     have h7 : (u t_w).im < h:=by
      have:=h8 t_w ht_w (by rw [htw_re];exact hwx.le)
      exact (abs_lt.mp this).2
     have h1 : (1 - s)*(u t_w).im+s*(u t_w).im < (1 - s)*w.im+s*h:=by
      by_cases hs0 : s=0
      · rw [hs0];linarith
      ·
        have hspos : 0 < s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have ha : (1 - s)*(u t_w).im ≤ (1 - s)*w.im:=mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.mpr hs.2)
        have hb : s*(u t_w).im < s*h:=mul_lt_mul_of_pos_left h7 hspos
        linarith
     linarith
   have hs2 : L89 (fun t => γ t - (γ t₀+q1*v)) 0 1 =
      L89 (fun t => γ t - (γ t₀+q2*v)) 0 1:=by
     apply hu q1 q2 (hnorm_seg q1 q2 hnq1 hnq2)
     intro s hs t ht heq
     have hre : |(u t).re| ≤ R_u / 2:=by
      have h1:=congrArg Complex.re heq
      simp only [add_re,mul_re,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,sub_zero,mul_zero,add_zero,q1,q2] at h1
      rw [h1,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      have hh_eq : h=R_u / 2:=rfl
      nlinarith [hs.1,hs.2,hwx,abs_nonneg w.re]
     have him : (u t).im=h:=by
      have h1:=congrArg Complex.im heq
      simp only [add_im,mul_im,sub_re,one_re,
        ofReal_re,sub_im,one_im,ofReal_im,sub_self,
        zero_mul,add_zero,q1,q2] at h1
      have : (1 - s)*h+s*h=h:=by ring
      linarith
     have:=h8 t ht hre
     rw [him,abs_of_pos hh] at this
     have hh_eq : h=R_u / 2:=rfl
     linarith
   have hs3 : L89 (fun t => γ t - (γ t₀+q2*v)) 0 1 =
      L89 (fun t => γ t - (γ t₀+((ε : ℂ)*I)*v)) 0 1:=by
     apply hu q2 ((ε : ℂ)*I) (hnorm_seg q2 _ hnq2 hneps)
     intro s hs t ht heq
     have hre : (u t).re=0:=by
      have h1:=congrArg Complex.re heq
      simp [q2] at h1
      exact h1
     have htt0 : t=t₀:=by
      by_contra hne
      have hu0 : (u t₀).re=0:=by simp [u]
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have:=hj t ht t₀ ⟨by linarith,by linarith⟩ h1.le;linarith
      · have:=hj t₀ ⟨by linarith,by linarith⟩ t ht h2.le;linarith
     rw [htt0] at heq
     have him : (u t₀).im=(1 - s)*h+s*ε:=by
      have h1:=congrArg Complex.im heq
      simp [q2] at h1
      linarith
     have hu0 : (u t₀).im=0:=by simp [u]
     rw [hu0] at him
     have hJ : 0 < (1 - s)*h+s*ε:=by
      by_cases hs0 : s=0
      · rw [hs0];linarith
      ·
        have hspos : 0 < s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have ha : 0 ≤ (1 - s)*h:=mul_nonneg (sub_nonneg.mpr hs.2) hh.le
        have hb : 0 < s*ε:=mul_pos hspos hε0
        linarith
     linarith
   exact hs1.trans (hs2.trans hs3)
theorem L5 {γ : ℝ→ℂ} {t₀ : ℝ} {v : ℂ}
  (hγ : ContinuousOn γ (Icc 0 1)) (hloop : γ 0=γ 1) (hinj : InjOn γ (Ico 0 1))
  (ht₀ : t₀∈Ioo (0 : ℝ) 1) (hsd : HasStrictDerivAt γ v t₀) (hv : v≠0) :
  let Γ:=γ '' Icc 0 1
  let w : ℂ→ℤ:=fun z => L89 (fun t => γ t - z) 0 1
  ∃ ε₀ : ℤ,(ε₀=1∨ε₀=-1) ∧
   (∀ z∈Γᶜ,w z=0∨w z=ε₀) ∧
   IsOpen {z∈Γᶜ | w z=ε₀}∧IsConnected {z∈Γᶜ | w z=ε₀} ∧
   Bornology.IsBounded {z∈Γᶜ | w z=ε₀} ∧
   IsOpen {z∈Γᶜ | w z=0}∧IsConnected {z∈Γᶜ | w z=0} ∧
   Γ⊆closure {z∈Γᶜ | w z=ε₀}∧Γ⊆closure {z∈Γᶜ | w z=0}:=by
 intro Γ w
 have hi : IsCompact Γ:=isCompact_Icc.image_of_continuousOn hγ
 have h5 : IsClosed Γ:=hi.isClosed
 obtain ⟨δ',ρ,ε,hδ',hI'_sub,hρ,hε,hI'_ball,hnp,hnm,hwjump,hbox_w⟩ :=
  L13 hγ hloop hinj ht₀ hsd hv
 set z_p : ℂ:=γ t₀+(ε : ℂ)*(I*v)
 set z_m : ℂ:=γ t₀ - (ε : ℂ)*(I*v)
 obtain ⟨eK⟩:=L18 hγ hloop hinj
  (hI'_sub (left_mem_Icc.mpr (by linarith))).1 (by linarith)
  (hI'_sub (right_mem_Icc.mpr (by linarith))).2
 set K : Set ℂ:=γ '' (Icc 0 (t₀ - δ')∪Icc (t₀+δ') 1)
 have hQ : IsPathConnected Kᶜ:=L75 eK
 have h9 : K⊆Γ:=image_mono (union_subset
  (Icc_subset_Icc_right (hI'_sub (left_mem_Icc.mpr (by linarith))).2.le)
  (Icc_subset_Icc_left (hI'_sub (right_mem_Icc.mpr (by linarith))).1.le))
 have hM : ∀ a∈Γᶜ,w a=w z_p∨w a=w z_m:=by
  intro a ha
  by_cases hzm : w a=w z_m
  · exact Or.inr hzm
  obtain ⟨P,hP_mem⟩:=hQ.joinedIn a (fun h => ha (h9 h)) z_m (fun h => hnm (h9 h))
  set S : Set ℝ:={s : ℝ | s∈Icc (0 : ℝ) 1∧∃ hs : s∈Icc (0 : ℝ) 1,P ⟨s,hs⟩∈Γ}
  have hS_ne : S.Nonempty:=by
   by_contra hempty
   rw [Set.not_nonempty_iff_eq_empty] at hempty
   have hP_sub : Set.range P⊆Γᶜ:=by
    rintro _ ⟨⟨s,hs⟩,rfl⟩ hmem
    have : s∈S:=⟨hs,hs,hmem⟩
    rw [hempty] at this;exact this
   have heq:=L26 hγ hloop
    (isPreconnected_range P.continuous) hP_sub
    ⟨0,P.source⟩ ⟨1,P.target⟩
   exact hzm heq
  have hS_bdd : BddBelow S:=⟨0,fun s hs => hs.1.1⟩
  set s₀ : ℝ:=sInf S
  have hx : s₀∈Icc (0 : ℝ) 1:=by
   refine ⟨le_csInf hS_ne (fun s hs => hs.1.1),?_⟩
   obtain ⟨s,hs⟩:=hS_ne
   exact le_trans (csInf_le hS_bdd hs) hs.1.2
  have hw : P ⟨s₀,hx⟩∈Γ:=by
   have hcl : IsClosed S:=by
    have hS_eq : S=(fun s : ℝ => P ⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩) ⁻¹' Γ∩Icc 0 1:=by
     ext s;simp only [S,mem_ofPred_eq,mem_inter_iff,mem_preimage]
     constructor
     ·
       rintro ⟨hs,_,hP⟩
       refine ⟨?_,hs⟩
       have hcl_eq : (⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩ : unitInterval)=⟨s,hs⟩:=by
        ext;simp [min_eq_right hs.2,max_eq_right hs.1]
       rwa [hcl_eq]
     ·
       rintro ⟨hP,hs⟩
       refine ⟨hs,hs,?_⟩
       have hcl_eq : (⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩ : unitInterval)=⟨s,hs⟩:=by
        ext;simp [min_eq_right hs.2,max_eq_right hs.1]
       rwa [← hcl_eq]
    rw [hS_eq]
    exact (h5.preimage (P.continuous.comp
     ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))).inter isClosed_Icc
   exact (hcl.csInf_mem hS_ne hS_bdd).2.2
  have ho : 0 < s₀:=by
   by_contra hle
   have hX : s₀=0:=le_antisymm (le_of_not_gt hle) hx.1
   have hPa : P ⟨s₀,hx⟩=a:=by
    have : (⟨s₀,hx⟩ : unitInterval)=0:=Subtype.ext hX
    rw [this,P.source]
   exact ha (hPa ▸ hw)
  have h6 : P ⟨s₀,hx⟩∈ball (γ t₀) ρ:=by
   obtain ⟨t,ht,hteq⟩:=hw
   have hE : P ⟨s₀,hx⟩ ∉ K:=hP_mem ⟨s₀,hx⟩
   have hY : t∈Icc (t₀ - δ') (t₀+δ'):=by
    by_contra hnot
    simp only [mem_Icc,not_and_or,not_le] at hnot
    apply hE
    rcases hnot with h1 | h2
    · exact ⟨t,Or.inl ⟨ht.1,h1.le⟩,hteq⟩
    · exact ⟨t,Or.inr ⟨h2.le,ht.2⟩,hteq⟩
   exact hI'_ball ⟨t,hY,hteq⟩
  have hO : (P ⁻¹' ball (γ t₀) ρ)∈𝓝 (⟨s₀,hx⟩ : unitInterval) :=
   P.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h6)
  obtain ⟨η,hη,hη_ball⟩:=Metric.mem_nhds_iff.mp hO
  set s₁ : ℝ:=max 0 (s₀ - η / 2)
  have hN : s₁ < s₀:=max_lt ho (by linarith)
  have hD : s₁∈Icc (0 : ℝ) 1:=⟨le_max_left _ _,le_trans hN.le hx.2⟩
  have hPs1_ball : P ⟨s₁,hD⟩∈ball (γ t₀) ρ:=by
   apply hη_ball
   rw [Metric.mem_ball,Subtype.dist_eq,dist_eq,abs_of_nonpos (sub_nonpos.mpr hN.le)]
   have : s₀ - η / 2 ≤ s₁:=le_max_right _ _
   linarith
  have hl : ∀ s∈Icc (0 : ℝ) s₁,
    ∃ hs : s∈Icc (0 : ℝ) 1,P ⟨s,hs⟩ ∉ Γ:=by
   intro s ⟨h0,hle⟩
   have hs : s∈Icc (0 : ℝ) 1:=⟨h0,le_trans hle hD.2⟩
   refine ⟨hs,fun hmem => ?_⟩
   have hge : s₀ ≤ s:=csInf_le hS_bdd ⟨hs,hs,hmem⟩
   linarith
  have hk : P ⟨s₁,hD⟩ ∉ Γ:=(hl s₁ ⟨hD.1,le_rfl⟩).2
  let Q : ℝ→ℂ:=fun s => P ⟨max 0 (min s₁ s),le_max_left _ _,
   max_le zero_le_one (le_trans (min_le_left _ _) hD.2)⟩
  have hQ_pre : IsPreconnected (Q '' Icc 0 s₁) :=
   isPreconnected_Icc.image Q (P.continuous.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)).continuousOn
  have hQ_sub : Q '' Icc 0 s₁⊆Γᶜ:=by
   rintro _ ⟨s,hs,rfl⟩
   have hcl : max 0 (min s₁ s)=s:=by rw [min_eq_right hs.2,max_eq_right hs.1]
   obtain ⟨hs',hnot⟩:=hl s hs
   have heq : Q s=P ⟨s,hs'⟩:=by dsimp [Q];congr 1;exact Subtype.ext hcl
   rwa [heq]
  have hQ0 : a∈Q '' Icc 0 s₁ :=
   ⟨0,left_mem_Icc.mpr hD.1,by
    dsimp [Q]
    have h0eq : (⟨max 0 (min s₁ 0),le_max_left _ _,
       max_le zero_le_one (le_trans (min_le_left _ _) hD.2)⟩ : unitInterval)=0:=by
     ext;simp [min_eq_right hD.1]
    rw [h0eq,P.source]⟩
  have hQ1 : P ⟨s₁,hD⟩∈Q '' Icc 0 s₁ :=
   ⟨s₁,right_mem_Icc.mpr hD.1,by
    dsimp [Q];congr 1;ext;simp [max_eq_right hD.1]⟩
  have hH:=L26 hγ hloop hQ_pre hQ_sub hQ0 hQ1
  change w a=w z_p∨w a=w z_m
  dsimp [w]
  rw [hH]
  exact hbox_w (P ⟨s₁,hD⟩) ⟨hPs1_ball,hk⟩
 obtain ⟨R,hR⟩:=hi.isBounded.subset_closedBall (0 : ℂ)
 set z_far : ℂ:=((max R 0+1 : ℝ) : ℂ)
 have he : z_far ∉ closedBall (0 : ℂ) R:=by
  simp only [mem_closedBall,dist_zero_right,z_far,norm_real,norm_eq_abs,not_le]
  rw [abs_of_pos (by linarith [le_max_right R 0])];linarith [le_max_left R 0]
 have hj : z_far ∉ Γ:=fun h => he (hR h)
 have hT : w z_far=0:=L10 hγ hloop hR he
 have hg : 0=w z_p∨0=w z_m:=by rw [← hT];exact hM z_far hj
 have hC : w z_p - w z_m=1:=hwjump
 have hb : ∃ ε₀ : ℤ,(ε₀=1∨ε₀=-1) ∧
   (∀ z∈Γᶜ,w z=0∨w z=ε₀)∧(∃ z∈Γᶜ,w z=ε₀):=by
  rcases hg with hp0 | hm0
  ·
   refine ⟨-1,Or.inr rfl,?_,z_m,hnm,by omega⟩
   intro z hz
   rcases hM z hz with h1 | h2 <;> omega
  ·
   refine ⟨1,Or.inl rfl,?_,z_p,hnp,by omega⟩
   intro z hz
   rcases hM z hz with h1 | h2 <;> omega
 obtain ⟨ε₀,hε₀_pm,hall_0e,⟨z_in,hz_in_nΓ,hw_zin⟩⟩:=hb
 have h7 : ε₀≠0:=by rcases hε₀_pm with rfl | rfl <;> decide
 set U_in : Set ℂ:={z∈Γᶜ | w z=ε₀}
 set U_out : Set ℂ:={z∈Γᶜ | w z=0}
 have h3 : ∀ k : ℤ,IsOpen {z∈Γᶜ | w z=k}:=by
  intro k
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hzΓ,hwk⟩
  filter_upwards [h5.isOpen_compl.mem_nhds hzΓ,
   L21 hγ hloop hzΓ] with y hyΓ hwy
  exact ⟨hyΓ,hwy.trans hwk⟩
 have h4 : ∀ k : ℤ,∀ z₀∈{z∈Γᶜ | w z=k},IsConnected {z∈Γᶜ | w z=k}:=by
  intro k z₀ hz₀
  refine ⟨⟨z₀,hz₀⟩,?_⟩
  have heq : {z∈Γᶜ | w z=k}=connectedComponentIn Γᶜ z₀:=by
   ext z
   constructor
   ·
    intro ⟨hzΓ,hzk⟩
    have hZ:=L37 hγ hloop hinj hz₀.1 hzΓ (hz₀.2.trans hzk.symm)
    rw [hZ]
    exact mem_connectedComponentIn hzΓ
   ·
    intro hmem
    have hzΓ : z∈Γᶜ:=connectedComponentIn_subset Γᶜ z₀ hmem
    have h11:=(isConnected_connectedComponentIn_iff.mpr hz₀.1).isPreconnected
    have hweq:=L26 hγ hloop h11 (connectedComponentIn_subset Γᶜ z₀)
     (mem_connectedComponentIn hz₀.1) hmem
    exact ⟨hzΓ,hweq.symm.trans hz₀.2⟩
  rw [heq]
  exact (isConnected_connectedComponentIn_iff.mpr hz₀.1).isPreconnected
 have hh : Bornology.IsBounded U_in:=by
  refine isBounded_closedBall (x:=(0 : ℂ)) (r:=R) |>.subset ?_
  intro z ⟨_,hze⟩
  by_contra hout
  have h0:=L10 hγ hloop hR hout
  exact h7 (hze.symm.trans h0)
 have hn : ∀ p∈Γ,p∈closure U_in∧p∈closure U_out:=by
  intro p hp
  rw [Metric.mem_closure_iff,Metric.mem_closure_iff]
  suffices hboth : ∀ r > 0,(∃ x∈U_in,dist p x < r)∧(∃ y∈U_out,dist p y < r) by
   exact ⟨fun r hr => (hboth r hr).1,fun r hr => (hboth r hr).2⟩
  intro r hr
  obtain ⟨t_p,htp,rfl⟩:=hp
  have hB : ∃ K_p : Set ℂ,Nonempty (Icc (0 : ℝ) 1 ≃ₜ K_p)∧K_p⊆Γ ∧
    Γ \ K_p⊆ball (γ t_p) r:=by
   by_cases hmid : t_p∈Ioo (0 : ℝ) 1
   ·
    have hf : ContinuousWithinAt γ (Icc 0 1) t_p:=hγ t_p htp
    obtain ⟨η,hη,hη_spec⟩:=Metric.continuousWithinAt_iff.mp hf r hr
    set d : ℝ:=min (η / 2) (min t_p (1 - t_p) / 2)
    have hd : 0 < d:=lt_min (half_pos hη) (half_pos (lt_min hmid.1 (sub_pos.mpr hmid.2)))
    have hd1 : d ≤ t_p / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hd2 : d ≤ (1 - t_p) / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    obtain ⟨e⟩:=L18 hγ hloop hinj
     (a:=t_p - d) (b:=t_p+d) (by linarith [hmid.1]) (by linarith) (by linarith [hmid.2])
    refine ⟨γ '' (Icc 0 (t_p - d)∪Icc (t_p+d) 1),⟨e⟩,
     image_mono (union_subset (Icc_subset_Icc_right (by linarith [hmid.2]))
       (Icc_subset_Icc_left (by linarith [hmid.1]))),?_⟩
    rintro _ ⟨⟨t,ht,rfl⟩,hnotK⟩
    have h14 : t∈Ioo (t_p - d) (t_p+d):=by
     by_contra hnot
     simp only [mem_Ioo,not_and_or,not_lt] at hnot
     rcases hnot with h1 | h2
     · exact hnotK ⟨t,Or.inl ⟨ht.1,h1⟩,rfl⟩
     · exact hnotK ⟨t,Or.inr ⟨h2,ht.2⟩,rfl⟩
    rw [mem_ball]
    apply hη_spec ht
    rw [dist_eq,abs_lt]
    have hd0 : d ≤ η / 2:=min_le_left _ _
    constructor <;> linarith [h14.1,h14.2]
   ·
    have hV : γ t_p=γ 0:=by
     simp only [mem_Ioo,not_and_or,not_lt] at hmid
     rcases hmid with h0 | h1
     · rw [le_antisymm h0 htp.1]
     · rw [le_antisymm htp.2 h1,hloop]
    obtain ⟨η₀,hη₀,hη₀_spec⟩:=Metric.continuousWithinAt_iff.mp (hγ 0 (left_mem_Icc.mpr zero_le_one)) r hr
    obtain ⟨η₁,hη₁,hη₁_spec⟩:=Metric.continuousWithinAt_iff.mp (hγ 1 (right_mem_Icc.mpr zero_le_one)) r hr
    set d : ℝ:=min (min η₀ η₁ / 2) (1 / 4)
    have hd : 0 < d:=lt_min (half_pos (lt_min hη₀ hη₁)) (by norm_num)
    have hdl : d < 1 - d:=by linarith [min_le_right (min η₀ η₁ / 2) (1 / 4)]
    let ψ : ℝ→ℂ:=fun s => γ (d+s*(1 - 2*d))
    have hm : ContinuousOn ψ (Icc 0 1) :=
     hγ.comp (by fun_prop) fun s ⟨h0,h1⟩ => ⟨by nlinarith,by nlinarith⟩
    have hq : InjOn ψ (Icc 0 1):=by
     intro s₁ hs1 s₂ hs2 heq
     have h12:=hinj ⟨by nlinarith [hs1.1],by nlinarith [hs1.2]⟩
       ⟨by nlinarith [hs2.1],by nlinarith [hs2.2]⟩ heq
     nlinarith
    have hF : ψ '' Icc 0 1=γ '' Icc d (1 - d):=by
     ext z;simp only [mem_image,mem_Icc,ψ]
     constructor
     · rintro ⟨s,⟨h0,h1⟩,rfl⟩;exact ⟨d+s*(1 - 2*d),⟨by nlinarith,by nlinarith⟩,rfl⟩
     ·
       rintro ⟨t,⟨h1,h2⟩,rfl⟩
       set s:=(t - d) / (1 - 2*d)
       have h10 : 0 < 1 - 2*d:=by linarith
       refine ⟨s,⟨div_nonneg (sub_nonneg.mpr h1) h10.le,(div_le_one h10).mpr (by linarith)⟩,?_⟩
       congr 1;dsimp [s];rw [div_mul_cancel₀ _ h10.ne'];ring
    let f : Icc (0 : ℝ) 1→↥(γ '' Icc d (1 - d)):=fun s =>
     ⟨ψ s.1,hF ▸ ⟨s.1,s.2,rfl⟩⟩
    have hA : Continuous f :=
     Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hm) _
    have hU : Function.Bijective f:=by
     refine ⟨fun s₁ s₂ h => Subtype.ext (hq s₁.2 s₂.2 (congrArg Subtype.val h)),?_⟩
     rintro ⟨z,hz⟩
     rw [← hF] at hz
     obtain ⟨s,hs,rfl⟩:=hz
     exact ⟨⟨s,hs⟩,rfl⟩
    have : CompactSpace (Icc (0 : ℝ) 1):=isCompact_iff_compactSpace.mp isCompact_Icc
    refine ⟨γ '' Icc d (1 - d),⟨hA.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f hU)⟩,
     image_mono (Icc_subset_Icc hd.le (by linarith)),?_⟩
    rintro _ ⟨⟨t,ht,rfl⟩,hnotK⟩
    rw [mem_ball,hV]
    by_cases htl : t < d
    ·
     apply hη₀_spec ht
     rw [dist_eq,sub_zero,abs_of_nonneg ht.1]
     have : d ≤ η₀ / 2:=le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
     linarith
    ·
     have htr : 1 - d < t:=by
       by_contra hle;exact hnotK ⟨t,⟨le_of_not_gt htl,le_of_not_gt hle⟩,rfl⟩
     rw [hloop]
     apply hη₁_spec ht
     rw [dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
     have : d ≤ η₁ / 2:=le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
     linarith
  obtain ⟨K_p,⟨eKp⟩,hKp_sub,hKp_ball⟩:=hB
  have hu : IsPathConnected K_pᶜ:=L75 eKp
  obtain ⟨P,hP_mem⟩:=hu.joinedIn z_in (fun h => hz_in_nΓ (hKp_sub h))
   z_far (fun h => hj (hKp_sub h))
  set S : Set ℝ:={s : ℝ | s∈Icc (0 : ℝ) 1∧∃ hs : s∈Icc (0 : ℝ) 1,P ⟨s,hs⟩∈Γ}
  have hS_ne : S.Nonempty:=by
   by_contra hempty
   rw [Set.not_nonempty_iff_eq_empty] at hempty
   have hP_sub : Set.range P⊆Γᶜ:=by
    rintro _ ⟨⟨s,hs⟩,rfl⟩ hmem
    have : s∈S:=⟨hs,hs,hmem⟩
    rw [hempty] at this;exact this
   have heq:=L26 hγ hloop (isPreconnected_range P.continuous) hP_sub
    ⟨0,P.source⟩ ⟨1,P.target⟩
   exact h7 (hw_zin.symm.trans (heq.trans hT))
  have hc : IsClosed S:=by
   have hS_eq : S=(fun s : ℝ => P ⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩) ⁻¹' Γ∩Icc 0 1:=by
    ext s;simp only [S,mem_ofPred_eq,mem_inter_iff,mem_preimage]
    constructor
    ·
     rintro ⟨hs,_,hP⟩
     refine ⟨?_,hs⟩
     have hcl_eq : (⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩ : unitInterval)=⟨s,hs⟩:=by
       ext;simp [min_eq_right hs.2,max_eq_right hs.1]
     rwa [hcl_eq]
    ·
     rintro ⟨hP,hs⟩
     refine ⟨hs,hs,?_⟩
     have hcl_eq : (⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩ : unitInterval)=⟨s,hs⟩:=by
       ext;simp [min_eq_right hs.2,max_eq_right hs.1]
     rwa [← hcl_eq]
   rw [hS_eq]
   exact (h5.preimage (P.continuous.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))).inter isClosed_Icc
  constructor
  ·
   have hS_bdd : BddBelow S:=⟨0,fun s hs => hs.1.1⟩
   set s₁:=sInf S
   have hK : s₁∈S:=hc.csInf_mem hS_ne hS_bdd
   have hG : 0 < s₁:=by
    by_contra hle
    have h0 : s₁=0:=le_antisymm (le_of_not_gt hle) hK.1.1
    have : P ⟨s₁,hK.1⟩=z_in:=by
     have hsub : (⟨s₁,hK.1⟩ : unitInterval)=0:=Subtype.ext h0
     rw [hsub,P.source]
    exact hz_in_nΓ (this ▸ hK.2.2)
   have hPs1_ball : P ⟨s₁,hK.1⟩∈ball (γ t_p) r :=
    hKp_ball ⟨hK.2.2,hP_mem ⟨s₁,hK.1⟩⟩
   obtain ⟨η,hη,hη_ball⟩:=Metric.mem_nhds_iff.mp
    (P.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hPs1_ball))
   set s':=max 0 (s₁ - η / 2)
   have hI : s' < s₁:=max_lt hG (by linarith)
   have hs'_mem : s'∈Icc (0 : ℝ) 1:=⟨le_max_left _ _,le_trans hI.le hK.1.2⟩
   have hPs'_ball : P ⟨s',hs'_mem⟩∈ball (γ t_p) r:=by
    apply hη_ball
    rw [Metric.mem_ball,Subtype.dist_eq,dist_eq,abs_of_nonpos (sub_nonpos.mpr hI.le)]
    linarith [le_max_right 0 (s₁ - η / 2)]
   let Q : ℝ→ℂ:=fun s => P ⟨max 0 (min s' s),le_max_left _ _,
    max_le zero_le_one (le_trans (min_le_left _ _) hs'_mem.2)⟩
   have hQ_sub : Q '' Icc 0 s'⊆Γᶜ:=by
    rintro _ ⟨s,hs,rfl⟩ hmem
    have hcl : max 0 (min s' s)=s:=by rw [min_eq_right hs.2,max_eq_right hs.1]
    have hS : s₁ ≤ s:=csInf_le hS_bdd ⟨⟨hs.1,le_trans hs.2 hs'_mem.2⟩,
     ⟨hs.1,le_trans hs.2 hs'_mem.2⟩,by
       have : Q s=P ⟨s,⟨hs.1,le_trans hs.2 hs'_mem.2⟩⟩:=by
        dsimp [Q];congr 1;exact Subtype.ext hcl
       rwa [← this]⟩
    linarith [hs.2]
   have hQ_pre : IsPreconnected (Q '' Icc 0 s') :=
    isPreconnected_Icc.image Q (P.continuous.comp
     ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)).continuousOn
   have hQ0_mem : z_in∈Q '' Icc 0 s' :=
    ⟨0,left_mem_Icc.mpr hs'_mem.1,by
     dsimp [Q]
     have h0eq : (⟨max 0 (min s' 0),le_max_left _ _,
        max_le zero_le_one (le_trans (min_le_left _ _) hs'_mem.2)⟩ : unitInterval)=0:=by
       ext;simp [min_eq_right hs'_mem.1]
     rw [h0eq,P.source]⟩
   have hQ1_mem : P ⟨s',hs'_mem⟩∈Q '' Icc 0 s' :=
    ⟨s',right_mem_Icc.mpr hs'_mem.1,by
     dsimp [Q];congr 1;ext;simp [max_eq_right hs'_mem.1]⟩
   have hweq:=L26 hγ hloop hQ_pre hQ_sub hQ0_mem hQ1_mem
   refine ⟨P ⟨s',hs'_mem⟩,⟨hQ_sub hQ1_mem,hweq.symm.trans hw_zin⟩,
    by simpa [mem_ball,dist_comm] using hPs'_ball⟩
  ·
   have hS_bdd : BddAbove S:=⟨1,fun s hs => hs.1.2⟩
   set s₂:=sSup S
   have hJ : s₂∈S:=hc.csSup_mem hS_ne hS_bdd
   have hy : s₂ < 1:=by
    by_contra hge
    have h1 : s₂=1:=le_antisymm hJ.1.2 (le_of_not_gt hge)
    have : P ⟨s₂,hJ.1⟩=z_far:=by
     have hsub : (⟨s₂,hJ.1⟩ : unitInterval)=1:=Subtype.ext h1
     rw [hsub,P.target]
    exact hj (this ▸ hJ.2.2)
   have h8 : P ⟨s₂,hJ.1⟩∈ball (γ t_p) r :=
    hKp_ball ⟨hJ.2.2,hP_mem ⟨s₂,hJ.1⟩⟩
   obtain ⟨η,hη,hη_ball⟩:=Metric.mem_nhds_iff.mp
    (P.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h8))
   set s':=min 1 (s₂+η / 2)
   have hL : s₂ < s':=lt_min hy (by linarith)
   have hs'_mem : s'∈Icc (0 : ℝ) 1:=⟨le_trans hJ.1.1 hL.le,min_le_left _ _⟩
   have hPs'_ball : P ⟨s',hs'_mem⟩∈ball (γ t_p) r:=by
    apply hη_ball
    rw [Metric.mem_ball,Subtype.dist_eq,dist_eq,abs_of_nonneg (sub_nonneg.mpr hL.le)]
    linarith [min_le_right 1 (s₂+η / 2)]
   let Q : ℝ→ℂ:=fun s => P ⟨max s' (min 1 s),
    le_trans hs'_mem.1 (le_max_left _ _),max_le hs'_mem.2 (min_le_left _ _)⟩
   have hQ_sub : Q '' Icc s' 1⊆Γᶜ:=by
    rintro _ ⟨s,hs,rfl⟩ hmem
    have hcl : max s' (min 1 s)=s:=by rw [min_eq_right hs.2,max_eq_right hs.1]
    have hW : s ≤ s₂:=le_csSup hS_bdd ⟨⟨le_trans hs'_mem.1 hs.1,hs.2⟩,
     ⟨le_trans hs'_mem.1 hs.1,hs.2⟩,by
       have : Q s=P ⟨s,⟨le_trans hs'_mem.1 hs.1,hs.2⟩⟩:=by
        dsimp [Q];congr 1;exact Subtype.ext hcl
       rwa [← this]⟩
    linarith [hs.1]
   have hQ_pre : IsPreconnected (Q '' Icc s' 1) :=
    isPreconnected_Icc.image Q (P.continuous.comp
     ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)).continuousOn
   have hQ0_mem : P ⟨s',hs'_mem⟩∈Q '' Icc s' 1 :=
    ⟨s',left_mem_Icc.mpr hs'_mem.2,by
     dsimp [Q];congr 1;ext;simp [min_eq_right hs'_mem.2]⟩
   have hQ1_mem : z_far∈Q '' Icc s' 1 :=
    ⟨1,right_mem_Icc.mpr hs'_mem.2,by
     dsimp [Q]
     have h13 : (⟨max s' (min 1 1),le_trans hs'_mem.1 (le_max_left _ _),
        max_le hs'_mem.2 (min_le_left _ _)⟩ : unitInterval)=1:=by
       ext;simp [max_eq_right hs'_mem.2]
     rw [h13,P.target]⟩
   have hweq:=L26 hγ hloop hQ_pre hQ_sub hQ0_mem hQ1_mem
   refine ⟨P ⟨s',hs'_mem⟩,⟨hQ_sub hQ0_mem,hweq.trans hT⟩,
    by simpa [mem_ball,dist_comm] using hPs'_ball⟩
 exact ⟨ε₀,hε₀_pm,hall_0e,h3 ε₀,h4 ε₀ z_in ⟨hz_in_nΓ,hw_zin⟩,hh,
  h3 0,h4 0 z_far ⟨hj,hT⟩,
  fun p hp => (hn p hp).1,fun p hp => (hn p hp).2⟩
end
section
open Set Metric Filter Topology
open scoped Classical
noncomputable def L94 (θ₁ θ₀ : ℝ) : ℝ :=
 if θ₁ < θ₀ then θ₀ - θ₁ else θ₀ - θ₁+2*Real.pi
lemma L48 {θ₁ θ₀ : ℝ}
  (h1 : θ₁∈Ioc (-Real.pi) Real.pi) (h0 : θ₀∈Ioc (-Real.pi) Real.pi) (hne : θ₁≠θ₀) :
  0 < L94 θ₁ θ₀∧L94 θ₁ θ₀ < 2*Real.pi:=by
 dsimp [L94]
 split_ifs with hlt
 · exact ⟨sub_pos.mpr hlt,by linarith [h1.1,h0.2]⟩
 ·
  have hgt : θ₀ < θ₁:=lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
  exact ⟨by linarith [h0.1,h1.2],by linarith⟩
lemma L72 {θ₁ θ₀ : ℝ} (hne : θ₁≠θ₀) :
  L94 θ₁ θ₀+L94 θ₀ θ₁=2*Real.pi:=by
 dsimp [L94]
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · rw [if_pos hlt,if_neg (not_lt_of_gt hlt)];ring
 · rw [if_neg (not_lt_of_gt hgt),if_pos hgt];ring
noncomputable def L90 (c : ℂ) (r : ℝ) (α : ℝ→ℂ) (t : ℝ) : ℂ :=
 let θ₁:=Complex.arg (α 1 - c)
 let θ₀:=Complex.arg (α 0 - c)
 let Δ:=L94 θ₁ θ₀
 if t ≤ 1 / 2 then α (2*t)
 else c+(r : ℂ)*exp (((θ₁+(2*t - 1)*Δ : ℝ) : ℂ)*I)
def L95 (c : ℂ) (r : ℝ) (α : ℝ→ℂ) : Set ℂ :=
 {z∈ball c r \ (α '' Icc 0 1) | L89 (fun t => L90 c r α t - z) 0 1=1}
def L91 (c : ℂ) (r : ℝ) (α : ℝ→ℂ) : Set ℂ :=
 {z∈ball c r \ (α '' Icc 0 1) | L89 (fun t => L90 c r α t - z) 0 1=0}
lemma L62 {c a b : ℂ} {r : ℝ}
  (ha : ‖a - c‖=r) (hb : ‖b - c‖=r) (hne : a≠b) :
  Complex.arg (a - c)≠Complex.arg (b - c):=by
 intro heq
 apply hne
 have h1:=Complex.norm_mul_exp_arg_mul_I (a - c)
 have h2:=Complex.norm_mul_exp_arg_mul_I (b - c)
 rw [ha,heq] at h1
 rw [hb] at h2
 have h0 : a - c=b - c:=h1.symm.trans h2
 linear_combination h0
lemma L74 {c : ℂ} {r : ℝ} (hr : 0 < r) {α : ℝ→ℂ}
  (hα : ContinuousOn α (Icc 0 1)) (hinj : InjOn α (Icc 0 1))
  (h0 : ‖α 0 - c‖=r) (h1 : ‖α 1 - c‖=r)
  (hint : ∀ t∈Ioo (0 : ℝ) 1,‖α t - c‖ < r) :
  let γ:=L90 c r α
  ContinuousOn γ (Icc 0 1)∧γ 0=γ 1∧InjOn γ (Ico 0 1) ∧
  γ '' Icc 0 1⊆closedBall c r ∧
  (∃ v : ℂ,v≠0∧HasStrictDerivAt γ v (3 / 4) ∧
   ∃ k : ℝ,0 < k∧I*v=-((k : ℂ)*(γ (3 / 4) - c))):=by
 intro γ
 set θ₁:=Complex.arg (α 1 - c)
 set θ₀:=Complex.arg (α 0 - c)
 set Δ:=L94 θ₁ θ₀
 have hj : α 0≠α 1:=fun h => by
  have:=hinj (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) h
  norm_num at this
 have hf : θ₁≠θ₀:=(L62 h0 h1 hj).symm
 have hΔ : 0 < Δ∧Δ < 2*Real.pi :=
  L48 (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) hf
 have h5 : c+(r : ℂ)*exp ((θ₁ : ℂ)*I)=α 1:=by
  have h:=Complex.norm_mul_exp_arg_mul_I (α 1 - c)
  rw [h1] at h;dsimp [θ₁];linear_combination h
 have h8 : c+(r : ℂ)*exp (((θ₁+Δ : ℝ) : ℂ)*I)=α 0:=by
  have h:=Complex.norm_mul_exp_arg_mul_I (α 0 - c)
  rw [h0] at h
  have hexp : exp (((θ₁+Δ : ℝ) : ℂ)*I)=exp ((θ₀ : ℂ)*I):=by
   dsimp [Δ,L94]
   split_ifs
   · congr 1;push_cast;ring
   ·
    rw [show ((θ₁+(θ₀ - θ₁+2*Real.pi) : ℝ) : ℂ)*I =
       (θ₀ : ℂ)*I+2*Real.pi*I by push_cast;ring,
      exp_add,Complex.exp_two_pi_mul_I,mul_one]
  rw [hexp];dsimp [θ₀];linear_combination h
 have hl : γ 0=γ 1:=by
  dsimp [γ,L90]
  rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
  have h1' : (2 : ℝ)*0=0:=by norm_num
  have h2' : θ₁+(2*(1 : ℝ) - 1)*Δ=θ₁+Δ:=by ring
  rw [h1',h2',h8]
 have hh : ContinuousOn γ (Icc 0 1):=by
  have hd : Icc (0 : ℝ) 1=Icc 0 (1 / 2)∪Icc (1 / 2) 1:=by
   ext t;simp only [mem_Icc,mem_union]
   constructor
   ·
    intro ⟨ha,hb⟩;by_cases h : t ≤ 1 / 2
    · exact Or.inl ⟨ha,h⟩
    · exact Or.inr ⟨le_of_not_ge h,hb⟩
   · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩) <;> constructor <;> linarith
  rw [hd]
  have hc1 : ContinuousOn γ (Icc 0 (1 / 2)):=by
   have hc : ContinuousOn (fun t => α (2*t)) (Icc 0 (1 / 2)) :=
    hα.comp (by fun_prop) fun t ⟨ha,hb⟩ => ⟨by linarith,by linarith⟩
   exact hc.congr fun t ⟨_,hb⟩ => by dsimp [γ,L90];rw [if_pos hb]
  have hc2 : ContinuousOn γ (Icc (1 / 2) 1):=by
   have hc : ContinuousOn (fun t : ℝ => c+(r : ℂ) *
      exp (((θ₁+(2*t - 1)*Δ : ℝ) : ℂ)*I)) (Icc (1 / 2) 1):=by
    fun_prop
   refine hc.congr fun t ⟨ha,_⟩ => ?_
   dsimp [γ,L90]
   split_ifs with hle
   ·
    have hteq : t=1 / 2:=le_antisymm hle ha
    rw [hteq]
    have ha1 : (2 : ℝ)*(1 / 2)=1:=by norm_num
    rw [ha1,sub_self,zero_mul,add_zero,h5]
   · rfl
  exact ContinuousOn.union_of_isClosed hc1 hc2 isClosed_Icc isClosed_Icc
 have h2 : ∀ t∈Icc (1 / 2 : ℝ) 1,‖γ t - c‖=r:=by
  intro t ⟨ha,_⟩
  dsimp [γ,L90]
  split_ifs with hle
  ·
   have hteq : t=1 / 2:=le_antisymm hle ha
   rw [hteq,show (2 : ℝ)*(1 / 2)=1 by norm_num,h1]
  ·
   rw [add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs,abs_of_pos hr,
    norm_exp_ofReal_mul_I,mul_one]
 have h9 : γ '' Icc 0 1⊆closedBall c r:=by
  rintro _ ⟨t,ht,rfl⟩
  rw [mem_closedBall,dist_eq_norm]
  by_cases hle : t ≤ 1 / 2
  ·
   dsimp [γ,L90];rw [if_pos hle]
   by_cases ht0 : t=0
   · rw [ht0,mul_zero,h0]
   ·
    by_cases ht2 : t=1 / 2
    · rw [ht2,show (2 : ℝ)*(1 / 2)=1 by norm_num,h1]
    ·
      exact (hint (2*t) ⟨by linarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)],
       by linarith [lt_of_le_of_ne hle ht2]⟩).le
  · rw [h2 t ⟨le_of_not_ge hle,ht.2⟩]
 have h7 : InjOn γ (Ico 0 1):=by
  intro t₁ ht1 t₂ ht2 heq
  by_cases h1le : t₁ ≤ 1 / 2 <;> by_cases h2le : t₂ ≤ 1 / 2
  ·
   dsimp [γ,L90] at heq
   rw [if_pos h1le,if_pos h2le] at heq
   have:=hinj ⟨by linarith [ht1.1],by linarith⟩ ⟨by linarith [ht2.1],by linarith⟩ heq
   linarith
  ·
   have hv : 1 / 2 < t₂:=lt_of_not_ge h2le
   have hn2 : ‖γ t₂ - c‖=r:=h2 t₂ ⟨hv.le,ht2.2.le⟩
   by_cases ht1_0 : t₁=0
   ·
    rw [ht1_0] at heq
    have hL : γ 0=c+(r : ℂ)*exp (((θ₁+Δ : ℝ) : ℂ)*I):=by
      dsimp [γ,L90];rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),mul_zero,h8]
    have hR : γ t₂=c+(r : ℂ)*exp (((θ₁+(2*t₂ - 1)*Δ : ℝ) : ℂ)*I):=by
      dsimp [γ,L90];rw [if_neg h2le]
    rw [hL,hR] at heq
    have hexp : exp (((θ₁+Δ : ℝ) : ℂ)*I) =
       exp (((θ₁+(2*t₂ - 1)*Δ : ℝ) : ℂ)*I) :=
      mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (by linear_combination heq)
    obtain ⟨k,hk⟩:=(Complex.exp_eq_exp_iff_exists_int).mp hexp
    have him:=congrArg Complex.im hk
    simp at him
    have hdiff : (2 - 2*t₂)*Δ=(k : ℝ)*(2*Real.pi):=by linarith
    have hpos : 0 < (2 - 2*t₂)*Δ:=mul_pos (by linarith [ht2.2]) hΔ.1
    have hlt2pi : (2 - 2*t₂)*Δ < 2*Real.pi:=by nlinarith [ht2.2,hv,hΔ.1,hΔ.2]
    have hkpos : 0 < (k : ℝ):=by nlinarith [pi_pos]
    have hklt1 : (k : ℝ) < 1:=by nlinarith [pi_pos]
    have hk1 : (1 : ℤ) ≤ k:=Int.cast_pos.mp hkpos
    have : (1 : ℝ) ≤ (k : ℝ):=by exact_mod_cast hk1
    linarith
   ·
    by_cases ht1_h : t₁=1 / 2
    ·
      rw [ht1_h] at heq
      have hL : γ (1 / 2)=c+(r : ℂ)*exp ((θ₁ : ℂ)*I):=by
       dsimp [γ,L90];rw [if_pos le_rfl,show (2 : ℝ)*(1 / 2)=1 by norm_num,h5]
      have hR : γ t₂=c+(r : ℂ)*exp (((θ₁+(2*t₂ - 1)*Δ : ℝ) : ℂ)*I):=by
       dsimp [γ,L90];rw [if_neg h2le]
      rw [hL,hR] at heq
      have hexp : exp ((θ₁ : ℂ)*I) =
        exp (((θ₁+(2*t₂ - 1)*Δ : ℝ) : ℂ)*I) :=
       mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (by linear_combination heq)
      obtain ⟨k,hk⟩:=(Complex.exp_eq_exp_iff_exists_int).mp hexp
      have him:=congrArg Complex.im hk
      simp at him
      have hdiff : (2*t₂ - 1)*Δ=-(k : ℝ)*(2*Real.pi):=by linarith
      have hpos : 0 < (2*t₂ - 1)*Δ:=mul_pos (by linarith) hΔ.1
      have hlt2pi : (2*t₂ - 1)*Δ < 2*Real.pi:=by nlinarith [ht2.2,hv,hΔ.1,hΔ.2]
      have hnegk_pos : (0 : ℝ) < ((-k : ℤ) : ℝ):=by push_cast;nlinarith [pi_pos]
      have hnegk_lt1 : ((-k : ℤ) : ℝ) < 1:=by push_cast;nlinarith [pi_pos]
      have hk1 : (1 : ℤ) ≤ -k:=Int.cast_pos.mp hnegk_pos
      have : (1 : ℝ) ≤ ((-k : ℤ) : ℝ):=by exact_mod_cast hk1
      linarith
    ·
      have hn1 : ‖γ t₁ - c‖ < r:=by
       dsimp [γ,L90];rw [if_pos h1le]
       exact hint (2*t₁) ⟨by linarith [lt_of_le_of_ne ht1.1 (Ne.symm ht1_0)],
        by linarith [lt_of_le_of_ne h1le ht1_h]⟩
      rw [heq] at hn1;linarith
  ·
   have hq : 1 / 2 < t₁:=lt_of_not_ge h1le
   have hn1 : ‖γ t₁ - c‖=r:=h2 t₁ ⟨hq.le,ht1.2.le⟩
   by_cases ht2_0 : t₂=0
   ·
    rw [ht2_0] at heq
    have hL : γ t₁=c+(r : ℂ)*exp (((θ₁+(2*t₁ - 1)*Δ : ℝ) : ℂ)*I):=by
      dsimp [γ,L90];rw [if_neg h1le]
    have hR : γ 0=c+(r : ℂ)*exp (((θ₁+Δ : ℝ) : ℂ)*I):=by
      dsimp [γ,L90];rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),mul_zero,h8]
    rw [hL,hR] at heq
    have hexp : exp (((θ₁+(2*t₁ - 1)*Δ : ℝ) : ℂ)*I) =
       exp (((θ₁+Δ : ℝ) : ℂ)*I) :=
      mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (by linear_combination heq)
    obtain ⟨k,hk⟩:=(Complex.exp_eq_exp_iff_exists_int).mp hexp
    have him:=congrArg Complex.im hk
    simp at him
    have hdiff : (2 - 2*t₁)*Δ=-(k : ℝ)*(2*Real.pi):=by linarith
    have hpos : 0 < (2 - 2*t₁)*Δ:=mul_pos (by linarith [ht1.2]) hΔ.1
    have hlt2pi : (2 - 2*t₁)*Δ < 2*Real.pi:=by nlinarith [ht1.2,hq,hΔ.1,hΔ.2]
    have hnegk_pos : (0 : ℝ) < ((-k : ℤ) : ℝ):=by push_cast;nlinarith [pi_pos]
    have hnegk_lt1 : ((-k : ℤ) : ℝ) < 1:=by push_cast;nlinarith [pi_pos]
    have hk1 : (1 : ℤ) ≤ -k:=Int.cast_pos.mp hnegk_pos
    have : (1 : ℝ) ≤ ((-k : ℤ) : ℝ):=by exact_mod_cast hk1
    linarith
   ·
    by_cases ht2_h : t₂=1 / 2
    ·
      rw [ht2_h] at heq
      have hL : γ t₁=c+(r : ℂ)*exp (((θ₁+(2*t₁ - 1)*Δ : ℝ) : ℂ)*I):=by
       dsimp [γ,L90];rw [if_neg h1le]
      have hR : γ (1 / 2)=c+(r : ℂ)*exp ((θ₁ : ℂ)*I):=by
       dsimp [γ,L90];rw [if_pos le_rfl,show (2 : ℝ)*(1 / 2)=1 by norm_num,h5]
      rw [hL,hR] at heq
      have hexp : exp (((θ₁+(2*t₁ - 1)*Δ : ℝ) : ℂ)*I) =
        exp ((θ₁ : ℂ)*I) :=
       mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (by linear_combination heq)
      obtain ⟨k,hk⟩:=(Complex.exp_eq_exp_iff_exists_int).mp hexp
      have him:=congrArg Complex.im hk
      simp at him
      have hdiff : (2*t₁ - 1)*Δ=(k : ℝ)*(2*Real.pi):=by linarith
      have hpos : 0 < (2*t₁ - 1)*Δ:=mul_pos (by linarith) hΔ.1
      have hlt2pi : (2*t₁ - 1)*Δ < 2*Real.pi:=by nlinarith [ht1.2,hq,hΔ.1,hΔ.2]
      have hkpos : 0 < (k : ℝ):=by nlinarith [pi_pos]
      have hklt1 : (k : ℝ) < 1:=by nlinarith [pi_pos]
      have hk1 : (1 : ℤ) ≤ k:=Int.cast_pos.mp hkpos
      have : (1 : ℝ) ≤ (k : ℝ):=by exact_mod_cast hk1
      linarith
    ·
      have hn2 : ‖γ t₂ - c‖ < r:=by
       dsimp [γ,L90];rw [if_pos h2le]
       exact hint (2*t₂) ⟨by linarith [lt_of_le_of_ne ht2.1 (Ne.symm ht2_0)],
        by linarith [lt_of_le_of_ne h2le ht2_h]⟩
      rw [← heq] at hn2;linarith
  ·
   dsimp [γ,L90] at heq
   rw [if_neg h1le,if_neg h2le] at heq
   have hexp : exp (((θ₁+(2*t₁ - 1)*Δ : ℝ) : ℂ)*I) =
      exp (((θ₁+(2*t₂ - 1)*Δ : ℝ) : ℂ)*I) :=
    mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (by linear_combination heq)
   obtain ⟨k,hk⟩:=(Complex.exp_eq_exp_iff_exists_int).mp hexp
   have him:=congrArg Complex.im hk
   simp at him
   have hdiff : 2*(t₁ - t₂)*Δ=(k : ℝ)*(2*Real.pi):=by linarith
   have hp : |2*(t₁ - t₂)*Δ| < 2*Real.pi:=by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_pos hΔ.1]
    have h3 : |t₁ - t₂| < 1 / 2:=abs_lt.mpr
      ⟨by linarith [lt_of_not_ge h1le,ht2.2],by linarith [lt_of_not_ge h2le,ht1.2]⟩
    nlinarith [hΔ.1,hΔ.2]
   have hk0 : k=0:=by
    by_contra hkne
    have hge : (1 : ℝ) ≤ |(k : ℝ)|:=by
      rw [← Int.cast_abs];exact_mod_cast Int.one_le_abs hkne
    have h1 : |2*(t₁ - t₂)*Δ|=|(k : ℝ)| * (2*Real.pi):=by
      rw [hdiff,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith [pi_pos]
   rw [hk0,Int.cast_zero,zero_mul] at hdiff
   have h0' : t₁ - t₂=0:=by nlinarith [hΔ.1]
   linarith
 let arc : ℝ→ℂ:=fun t => c+(r : ℂ)*exp (((θ₁+(2*t - 1)*Δ : ℝ) : ℂ)*I)
 have hg : γ =ᶠ[𝓝 (3 / 4 : ℝ)] arc:=by
  filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with t ht
  dsimp [γ,L90,arc]
  rw [if_neg (not_le_of_gt ht)]
 set v : ℂ:=((2*Δ : ℝ) : ℂ)*I*(γ (3 / 4) - c)
 have h4 : HasStrictDerivAt arc v (3 / 4):=by
  have h6 : HasStrictDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) (3 / 4):=by
   have hn : HasStrictFDerivAt (fun t : ℝ => (t : ℂ)) Complex.ofRealCLM (3 / 4) :=
    Complex.ofRealCLM.hasStrictFDerivAt
   have heq : Complex.ofRealCLM=ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ):=by
    ext;simp
   rw [heq] at hn
   exact hn
  have hu : HasStrictDerivAt (fun t : ℝ => ((θ₁+(2*t - 1)*Δ : ℝ) : ℂ)*I)
    (((2*Δ : ℝ) : ℂ)*I) (3 / 4):=by
   have h1:=((h6.const_mul (((2*Δ : ℝ) : ℂ)*I)).const_add
    (((θ₁ - Δ : ℝ) : ℂ)*I))
   have hm : (fun t : ℝ => ((θ₁ - Δ : ℝ) : ℂ)*I +
      ((2*Δ : ℝ) : ℂ)*I*(t : ℂ)) =
      fun t : ℝ => ((θ₁+(2*t - 1)*Δ : ℝ) : ℂ)*I:=by
    ext t;push_cast;ring
   rw [hm,mul_one] at h1
   exact h1
  have hexp:=(Complex.hasStrictDerivAt_exp _).comp (3 / 4) hu
  have hs:=(hexp.const_mul (r : ℂ)).const_add c
  have ho : (r : ℂ)*(exp (((θ₁+(2*(3 / 4 : ℝ) - 1)*Δ : ℝ) : ℂ)*I) *
    (((2*Δ : ℝ) : ℂ)*I))=v:=by
   dsimp [v,γ,L90]
   rw [if_neg (by norm_num : ¬ (3 / 4 : ℝ) ≤ 1 / 2)]
   ring
  rwa [ho] at hs
 have he : HasStrictDerivAt γ v (3 / 4):=h4.congr_of_eventuallyEq hg.symm
 have hi : v≠0:=by
  dsimp [v]
  refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (by linarith [hΔ.1])) I_ne_zero) ?_
  rw [← norm_pos_iff,h2 (3 / 4) (by norm_num)]
  exact hr
 have hIv : I*v=-(((2*Δ : ℝ) : ℂ)*(γ (3 / 4) - c)):=by
  dsimp [v]
  calc
     I*(((2*Δ : ℝ) : ℂ)*I*(γ (3 / 4) - c))
   =((2*Δ : ℝ) : ℂ)*(I*I)*(γ (3 / 4) - c):=by ring
   _=((2*Δ : ℝ) : ℂ)*(-1)*(γ (3 / 4) - c):=by rw [Complex.I_mul_I]
   _=-(((2*Δ : ℝ) : ℂ)*(γ (3 / 4) - c)):=by ring
 exact ⟨hh,hl,h7,h9,v,hi,he,2*Δ,by linarith [hΔ.1],hIv⟩
lemma L20 {c z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z∈ball c r) (θ₁ : ℝ) :
  L89 (fun t : ℝ => c+(r : ℂ)*exp (((θ₁+t*(2*Real.pi) : ℝ) : ℂ)*I) - z) 0 1=1:=by
 let H : ℝ × ℝ→ℂ:=fun p =>
  c+(r : ℂ)*exp (((θ₁+p.2*(2*Real.pi) : ℝ) : ℂ)*I) -
   ((1 - (p.1 : ℂ))*z+(p.1 : ℂ)*c)
 have h3 : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1):=by
  have : Continuous H:=by fun_prop
  exact this.continuousOn
 have h5 : ∀ s∈Icc (0 : ℝ) 1,∀ t∈Icc (0 : ℝ) 1,H (s,t)≠0:=by
  intro s hs t _ h0
  have heq : (r : ℂ)*exp (((θ₁+t*(2*Real.pi) : ℝ) : ℂ)*I) =
    (1 - (s : ℂ))*(z - c):=by
   dsimp [H] at h0;linear_combination h0
  have hn:=congrArg norm heq
  rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos hr,
   norm_exp_ofReal_mul_I,mul_one,norm_mul,
   show 1 - (s : ℂ)=((1 - s : ℝ) : ℂ) by push_cast;ring,
   norm_real,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)] at hn
  have hlt : ‖z - c‖ < r:=by simpa [mem_ball,dist_eq_norm] using hz
  have hle : (1 - s)*‖z - c‖ ≤ 1*‖z - c‖ :=
   mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)
  linarith
 have h4 : ∀ s∈Icc (0 : ℝ) 1,H (s,0)=H (s,1):=by
  intro s _
  dsimp [H]
  have h6 : exp (((θ₁+1*(2*Real.pi) : ℝ) : ℂ)*I) =
    exp (((θ₁+0*(2*Real.pi) : ℝ) : ℂ)*I):=by
   rw [show ((θ₁+1*(2*Real.pi) : ℝ) : ℂ)*I =
     ((θ₁+0*(2*Real.pi) : ℝ) : ℂ)*I+2*Real.pi*I by push_cast;ring,
    exp_add,Complex.exp_two_pi_mul_I,mul_one]
  rw [h6]
 have h7:=L54 zero_le_one h3 h5 h4
 have h0 : (fun t => H (0,t))=fun t : ℝ =>
   c+(r : ℂ)*exp (((θ₁+t*(2*Real.pi) : ℝ) : ℂ)*I) - z:=by
  ext t;dsimp [H];ring
 have h1 : (fun t => H (1,t))=fun t : ℝ =>
   exp ((θ₁ : ℂ)*I)*((r : ℂ)*exp (2*Real.pi*I*t)):=by
  ext t;dsimp [H]
  rw [show ((θ₁+t*(2*Real.pi) : ℝ) : ℂ)*I =
    (θ₁ : ℂ)*I+2*Real.pi*I*t by push_cast;ring,
   exp_add]
  ring
 rw [h0,h1] at h7
 rw [h7]
 have hc1 : ContinuousOn (fun t : ℝ => (r : ℂ)*exp (2*Real.pi*I*t)) (Icc 0 1):=by
  fun_prop
 have hn1 : ∀ t∈Icc (0 : ℝ) 1,(r : ℂ)*exp (2*Real.pi*I*t)≠0 :=
  fun t _ => mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
 have hl1 : (r : ℂ)*exp (2*Real.pi*I*(0 : ℝ)) =
   (r : ℂ)*exp (2*Real.pi*I*(1 : ℝ)):=by
  simp [Complex.exp_two_pi_mul_I]
 rw [L81 zero_le_one continuousOn_const (fun _ _ => exp_ne_zero _) rfl hc1 hn1 hl1,
  L65 hr]
 have h2 : L89 (fun _ => exp ((θ₁ : ℂ)*I)) 0 1=0 :=
  L22 zero_le_one continuousOn_const (fun _ _ => exp_ne_zero _)
   continuousOn_const (fun _ _ => rfl) rfl
 rw [h2,zero_add]
theorem L67 {c : ℂ} {r : ℝ} (hr : 0 < r) {α : ℝ→ℂ}
  (hα : ContinuousOn α (Icc 0 1)) (hinj : InjOn α (Icc 0 1))
  (h0 : ‖α 0 - c‖=r) (h1 : ‖α 1 - c‖=r)
  (hint : ∀ t∈Ioo (0 : ℝ) 1,‖α t - c‖ < r) :
  IsOpen (L95 c r α)∧IsConnected (L95 c r α) ∧
  IsOpen (L91 c r α)∧IsConnected (L91 c r α) ∧
  Disjoint (L95 c r α) (L91 c r α) ∧
  L95 c r α∪L91 c r α=ball c r \ (α '' Icc 0 1) ∧
  α '' Ioo 0 1⊆closure (L95 c r α) ∧
  α '' Ioo 0 1⊆closure (L91 c r α):=by
 have h6 : ∀ (β : ℝ→ℂ),ContinuousOn β (Icc 0 1)→InjOn β (Icc 0 1) →
   ‖β 0 - c‖=r→‖β 1 - c‖=r→(∀ t∈Ioo (0 : ℝ) 1,‖β t - c‖ < r) →
   (∀ z∈(L90 c r β '' Icc 0 1)ᶜ,
     L89 (fun t => L90 c r β t - z) 0 1=0 ∨
     L89 (fun t => L90 c r β t - z) 0 1=1) ∧
   L95 c r β={z∈(L90 c r β '' Icc 0 1)ᶜ |
     L89 (fun t => L90 c r β t - z) 0 1=1} ∧
   IsOpen (L95 c r β)∧IsConnected (L95 c r β) ∧
   β '' Ioo 0 1⊆closure (L95 c r β):=by
  intro β hβ hβinj hβ0 hβ1 hβint
  obtain ⟨hγ_cont,hγ_loop,hγ_inj,hγ_cb,v,hv,hsd,k,hk,hIv⟩ :=
   L74 hr hβ hβinj hβ0 hβ1 hβint
  set γ:=L90 c r β
  set Γ:=γ '' Icc 0 1
  set w : ℂ→ℤ:=fun z => L89 (fun t => γ t - z) 0 1
  obtain ⟨ε₀,hε₀_pm,hall,hUin_open,hUin_conn,_,_,_,hΓ_cl_in,_⟩ :=
   L5 hγ_cont hγ_loop hγ_inj
     (by norm_num : (3 / 4 : ℝ)∈Ioo 0 1) hsd hv
  have hd : ε₀=1:=by
   have hM:=L78 hγ_cont hγ_loop hγ_inj
     (by norm_num : (3 / 4 : ℝ)∈Ioo 0 1) hsd.hasDerivAt hv
   obtain ⟨ε,⟨hnp,hnm,hwj⟩,hε0⟩:=(hM.and self_mem_nhdsWithin).exists
   have hU : 0 < ε:=hε0
   have hA : γ (3 / 4) - (ε : ℂ)*(I*v) ∉ closedBall c r:=by
     rw [hIv,mul_neg,sub_neg_eq_add]
     have hh : ‖γ (3 / 4) - c‖=r:=by
      dsimp [γ,L90]
      rw [if_neg (by norm_num : ¬ (3 / 4 : ℝ) ≤ 1 / 2),add_sub_cancel_left,norm_mul,
       norm_real,norm_eq_abs,abs_of_pos hr,norm_exp_ofReal_mul_I,mul_one]
     have heq : γ (3 / 4)+(ε : ℂ)*((k : ℂ)*(γ (3 / 4) - c)) - c =
       ((1+ε*k : ℝ) : ℂ)*(γ (3 / 4) - c):=by push_cast;ring
     simp only [mem_closedBall,dist_eq_norm,not_le]
     rw [heq,norm_mul,norm_real,norm_eq_abs,hh,
      abs_of_pos (by nlinarith [hU,hk])]
     have h8 : 0 < ε*k:=mul_pos hU hk
     nlinarith [h8,hr]
   have h14 : w (γ (3 / 4) - (ε : ℂ)*(I*v))=0 :=
     L10 hγ_cont hγ_loop hγ_cb hA
   have hY : w (γ (3 / 4)+(ε : ℂ)*(I*v))=1:=by
     have h10 : w (γ (3 / 4)+(ε : ℂ)*(I*v)) -
       w (γ (3 / 4) - (ε : ℂ)*(I*v))=1:=hwj
     omega
   rcases hall _ hnp with h0' | he'
   · have : (1 : ℤ)=0:=hY.symm.trans h0';omega
   · exact he'.symm.trans hY
  rw [hd] at hall hUin_open hUin_conn hΓ_cl_in
  have h2 : ∀ z∈Γᶜ,z ∉ ball c r→w z=0:=by
   intro z hzΓ hzB
   have hge : r ≤ ‖z - c‖:=by simpa [mem_ball,dist_eq_norm,not_lt] using hzB
   let ray : ℝ→ℂ:=fun s => c+((1+s : ℝ) : ℂ)*(z - c)
   have hm : IsPreconnected (ray '' Icc (0 : ℝ) 1) :=
     isPreconnected_Icc.image ray (by fun_prop : Continuous ray).continuousOn
   have ho : ray '' Icc (0 : ℝ) 1⊆Γᶜ:=by
     rintro _ ⟨s,hs,rfl⟩ hmem
     by_cases hs0 : s=0
     · rw [hs0] at hmem;apply hzΓ;convert hmem using 1;dsimp [ray];simp
     ·
      have hV : 0 < s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hlt : ‖ray s - c‖ ≤ r:=by simpa [mem_closedBall,dist_eq_norm] using hγ_cb hmem
      have hQ : ‖ray s - c‖=(1+s)*‖z - c‖:=by
       dsimp [ray];rw [add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs,
        abs_of_pos (by linarith)]
      nlinarith
   have hO : z∈ray '' Icc (0 : ℝ) 1:=⟨0,left_mem_Icc.mpr zero_le_one,by dsimp [ray];simp⟩
   have hW : ray 1∈ray '' Icc (0 : ℝ) 1:=⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩
   have hc : ray 1 ∉ closedBall c r:=by
     simp only [mem_closedBall,dist_eq_norm,not_le,ray,add_sub_cancel_left]
     rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1+1)]
     linarith
   exact (L26 hγ_cont hγ_loop hm ho hO hW).trans
     (L10 hγ_cont hγ_loop hγ_cb hc)
  have hq : L95 c r β={z∈Γᶜ | w z=1}:=by
   ext z
   simp only [L95,mem_ofPred_eq,Set.mem_sdiff,mem_compl_iff]
   constructor
   ·
     rintro ⟨⟨hzB,hzβ⟩,hw1⟩
     refine ⟨?_,hw1⟩
     rintro ⟨t,ht,rfl⟩
     by_cases hle : t ≤ 1 / 2
     ·
      apply hzβ;refine ⟨2*t,⟨by linarith [ht.1],by linarith⟩,?_⟩
      dsimp [γ,L90];rw [if_pos hle]
     ·
      have hn : ‖γ t - c‖=r:=by
       dsimp [γ,L90];rw [if_neg hle,add_sub_cancel_left,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos hr,norm_exp_ofReal_mul_I,mul_one]
      rw [mem_ball,dist_eq_norm] at hzB;linarith
   ·
     rintro ⟨hzΓ,hw1⟩
     have hzB : z∈ball c r:=by
      by_contra hnotB
      have:=h2 z hzΓ hnotB
      omega
     have hzβ : z ∉ β '' Icc 0 1:=by
      rintro ⟨t,ht,rfl⟩
      apply hzΓ
      refine ⟨t / 2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      dsimp [γ,L90]
      rw [if_pos (by linarith [ht.2]),show 2*(t / 2)=t by ring]
     exact ⟨⟨hzB,hzβ⟩,hw1⟩
  have h4 : β '' Ioo 0 1⊆Γ:=by
   rintro _ ⟨t,ht,rfl⟩
   refine ⟨t / 2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
   dsimp [γ,L90]
   rw [if_pos (by linarith [ht.2]),show 2*(t / 2)=t by ring]
  rw [← hq] at hUin_open hUin_conn hΓ_cl_in
  exact ⟨hall,hq,hUin_open,hUin_conn,h4.trans hΓ_cl_in⟩
 obtain ⟨hall_α,hleft_α_eq,hleft_open,hleft_conn,hcl_left⟩ :=
  h6 α hα hinj h0 h1 hint
 let v0 : ℝ→ℂ:=fun t => α (1 - t)
 have h9 : ContinuousOn v0 (Icc 0 1) :=
  hα.comp (continuous_const.sub continuous_id).continuousOn fun t ⟨ha,hb⟩ => ⟨by linarith,by linarith⟩
 have hf : InjOn v0 (Icc 0 1):=by
  intro t₁ ht1 t₂ ht2 heq
  have:=hinj ⟨by linarith [ht1.2],by linarith [ht1.1]⟩ ⟨by linarith [ht2.2],by linarith [ht2.1]⟩ heq
  linarith
 have hE : ‖v0 0 - c‖=r:=by simpa [v0] using h1
 have hF : ‖v0 1 - c‖=r:=by simpa [v0] using h0
 have hj : ∀ t∈Ioo (0 : ℝ) 1,‖v0 t - c‖ < r :=
  fun t ⟨ha,hb⟩ => hint (1 - t) ⟨by linarith,by linarith⟩
 obtain ⟨hall_rev,hleft_rev_eq,hrev_open,hrev_conn,hcl_rev⟩ :=
  h6 v0 h9 hf hE hF hj
 have he : ∀ z∈ball c r \ (α '' Icc 0 1),
   L89 (fun t => L90 c r α t - z) 0 1 +
   L89 (fun t => L90 c r v0 t - z) 0 1=1:=by
  intro z ⟨hzB,hzα⟩
  have hα_rev_img : v0 '' Icc 0 1=α '' Icc 0 1:=by
   ext w;simp only [mem_image,mem_Icc,v0]
   constructor
   · rintro ⟨t,⟨ha,hb⟩,rfl⟩;exact ⟨1 - t,⟨by linarith,by linarith⟩,rfl⟩
   · rintro ⟨t,⟨ha,hb⟩,rfl⟩;exact ⟨1 - t,⟨by linarith,by linarith⟩,by ring_nf⟩
  obtain ⟨hc1,hl1,_,_,_⟩:=L74 hr hα hinj h0 h1 hint
  obtain ⟨hc2,hl2,_,_,_⟩:=L74 hr h9 hf hE hF hj
  have hI : ∀ (β : ℝ→ℂ),(β '' Icc 0 1=α '' Icc 0 1) →
     ∀ t∈Icc (0 : ℝ) 1,L90 c r β t - z≠0:=by
   intro β hβimg t ht hsub0
   have heq:=sub_eq_zero.mp hsub0
   by_cases hle : t ≤ 1 / 2
   ·
     apply hzα;rw [← hβimg]
     refine ⟨2*t,⟨by linarith [ht.1],by linarith⟩,?_⟩
     dsimp [L90] at heq;rwa [if_pos hle] at heq
   ·
     have hn : ‖L90 c r β t - c‖=r:=by
      dsimp [L90];rw [if_neg hle,add_sub_cancel_left,norm_mul,
       norm_real,norm_eq_abs,abs_of_pos hr,norm_exp_ofReal_mul_I,mul_one]
     rw [heq] at hn
     rw [mem_ball,dist_eq_norm] at hzB;linarith
  have hn1:=hI α rfl
  have hn2:=hI v0 hα_rev_img
  have hB : (2*Real.pi*I : ℂ)≠0:=by simp [pi_ne_zero,I_ne_zero]
  have hl : L92 (fun t => L90 c r α t - z) 0 1 +
     L92 (fun t => L90 c r v0 t - z) 0 1=2*Real.pi*I:=by
   have hc1z : ContinuousOn (fun t => L90 c r α t - z) (Icc 0 1):=hc1.sub continuousOn_const
   have hc2z : ContinuousOn (fun t => L90 c r v0 t - z) (Icc 0 1):=hc2.sub continuousOn_const
   rw [L63 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hc1z hn1,
     L63 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hc2z hn2]
   have hw : L92 (fun t => L90 c r α t - z) 0 (1 / 2) =
      L92 (fun t => α t - z) 0 1:=by
     have hg : L92 (fun t => L90 c r α t - z) 0 (1 / 2) =
       L92 (fun t => α (2*t) - z) 0 (1 / 2):=by
      have hca : ContinuousOn (fun t => α (2*t) - z) (Icc 0 (1 / 2)) :=
       (hα.comp (show ContinuousOn (fun t : ℝ => 2*t) (Icc 0 (1 / 2)) by fun_prop)
        (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)).sub continuousOn_const
      have hna : ∀ t∈Icc (0 : ℝ) (1 / 2),α (2*t) - z≠0:=fun t ⟨ha,hb⟩ h0' =>
       hzα ⟨2*t,⟨by linarith,by linarith⟩,sub_eq_zero.mp h0'⟩
      obtain ⟨L,hL,hexp⟩:=L68 (by norm_num : (0 : ℝ) ≤ 1 / 2) hca hna
      rw [L42 (by norm_num) hca hna hL hexp,
       L42 (by norm_num) (hc1z.mono (Icc_subset_Icc_right (by norm_num)))
        (fun t ht => hn1 t (Icc_subset_Icc_right (by norm_num) ht)) hL
        (fun t ht => by dsimp [L90];rw [if_pos ht.2];exact hexp t ht)]
     rw [hg]
     have hαz : ContinuousOn (fun t => α t - z) (Icc 0 1):=hα.sub continuousOn_const
     exact L71 zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (γ:=fun t => α t - z) (φ:=fun t => 2*t)
      hαz (fun t ht h0' => hzα ⟨t,ht,sub_eq_zero.mp h0'⟩)
      (by fun_prop) (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩) (by norm_num) (by norm_num)
   have hx : L92 (fun t => L90 c r v0 t - z) 0 (1 / 2) =
      -L92 (fun t => α t - z) 0 1:=by
     have hi : L92 (fun t => L90 c r v0 t - z) 0 (1 / 2) =
       L92 (fun t => v0 (2*t) - z) 0 (1 / 2):=by
      have hca : ContinuousOn (fun t => v0 (2*t) - z) (Icc 0 (1 / 2)) :=
       (h9.comp (show ContinuousOn (fun t : ℝ => 2*t) (Icc 0 (1 / 2)) by fun_prop)
        (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)).sub continuousOn_const
      have hna : ∀ t∈Icc (0 : ℝ) (1 / 2),v0 (2*t) - z≠0:=fun t ⟨ha,hb⟩ h0' => by
       apply hzα;rw [← hα_rev_img];exact ⟨2*t,⟨by linarith,by linarith⟩,sub_eq_zero.mp h0'⟩
      obtain ⟨L,hL,hexp⟩:=L68 (by norm_num : (0 : ℝ) ≤ 1 / 2) hca hna
      rw [L42 (by norm_num) hca hna hL hexp,
       L42 (by norm_num) (hc2z.mono (Icc_subset_Icc_right (by norm_num)))
        (fun t ht => hn2 t (Icc_subset_Icc_right (by norm_num) ht)) hL
        (fun t ht => by dsimp [L90];rw [if_pos ht.2];exact hexp t ht)]
     rw [hi]
     have hK : ContinuousOn (fun t => v0 t - z) (Icc 0 1):=h9.sub continuousOn_const
     have h11:=L71 zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (γ:=fun t => v0 t - z) (φ:=fun t => 2*t)
      hK
      (fun t ht h0' => by apply hzα;rw [← hα_rev_img];exact ⟨t,ht,sub_eq_zero.mp h0'⟩)
      (by fun_prop) (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩) (by norm_num) (by norm_num)
     change L92 ((fun t => v0 t - z) ∘ fun t => 2*t) 0 (1 / 2)=_
     rw [h11]
     have hαz : ContinuousOn (fun t => α t - z) (Icc 0 1):=hα.sub continuousOn_const
     have hy:=L69 zero_le_one hαz
      (fun t ht h0' => hzα ⟨t,ht,sub_eq_zero.mp h0'⟩)
     simpa [v0] using hy
   set θ₁:=Complex.arg (α 1 - c)
   set θ₀:=Complex.arg (α 0 - c)
   set Δ₁:=L94 θ₁ θ₀
   set Δ₂:=L94 θ₀ θ₁
   have hR : α 0≠α 1:=fun h => by
     have:=hinj (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) h
     norm_num at this
   have hC : θ₁≠θ₀:=(L62 h0 h1 hR).symm
   have hZ:=L48 (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) hC
   have h13:=L48 (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) hC.symm
   have hD : Δ₁+Δ₂=2*Real.pi:=L72 hC
   let v1 : ℝ→ℂ:=fun t => c+(r : ℂ)*exp (((θ₁+t*(2*Real.pi) : ℝ) : ℂ)*I) - z
   have h5 : ContinuousOn v1 (Icc 0 1):=by fun_prop
   have hp : ∀ t∈Icc (0 : ℝ) 1,v1 t≠0:=by
     intro t _ h0'
     have hn : ‖c+(r : ℂ)*exp (((θ₁+t*(2*Real.pi) : ℝ) : ℂ)*I) - c‖=r:=by
      rw [add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs,abs_of_pos hr,
       norm_exp_ofReal_mul_I,mul_one]
     have hzc : c+(r : ℂ)*exp (((θ₁+t*(2*Real.pi) : ℝ) : ℂ)*I)=z :=
      sub_eq_zero.mp h0'
     rw [hzc] at hn;rw [mem_ball,dist_eq_norm] at hzB;linarith
   set s_mid : ℝ:=Δ₁ / (2*Real.pi)
   have hG : s_mid∈Ioo (0 : ℝ) 1 :=
     ⟨div_pos hZ.1 (by positivity),(div_lt_one (by positivity)).mpr hZ.2⟩
   have hN : L92 (fun t => L90 c r α t - z) (1 / 2) 1 =
      L92 v1 0 s_mid:=by
     have hcongr : L92 (fun t => L90 c r α t - z) (1 / 2) 1 =
       L92 (fun t => v1 ((2*t - 1)*s_mid)) (1 / 2) 1:=by
      have hsub : MapsTo (fun t : ℝ => (2*t - 1)*s_mid) (Icc (1 / 2) 1) (Icc 0 1) :=
       fun t ⟨ha,hb⟩ => ⟨by nlinarith [hG.1],by nlinarith [hG.2]⟩
      have hc_rhs : ContinuousOn (fun t => v1 ((2*t - 1)*s_mid)) (Icc (1 / 2) 1) :=
       h5.comp (by fun_prop) hsub
      have hn_rhs : ∀ t∈Icc (1 / 2 : ℝ) 1,v1 ((2*t - 1)*s_mid)≠0 :=
       fun t ht => hp _ (hsub ht)
      obtain ⟨L,hL,hexp⟩:=L68 (by norm_num : (1 / 2 : ℝ) ≤ 1) hc_rhs hn_rhs
      rw [L42 (by norm_num) hc_rhs hn_rhs hL hexp,
       L42 (by norm_num) (hc1z.mono (Icc_subset_Icc_left (by norm_num)))
        (fun t ht => hn1 t (Icc_subset_Icc_left (by norm_num) ht)) hL ?_]
      intro t ⟨ha,hb⟩
      rw [hexp t ⟨ha,hb⟩]
      dsimp [v1,L90]
      have h12 : (2*t - 1)*s_mid*(2*Real.pi)=(2*t - 1)*Δ₁:=by
       dsimp [s_mid];field_simp [pi_ne_zero]
      rw [h12]
      split_ifs with hle
      ·
       have hteq : t=1 / 2:=le_antisymm hle ha
       rw [hteq]
       have ha1 : (2 : ℝ)*(1 / 2)=1:=by norm_num
       rw [ha1,sub_self,zero_mul,add_zero]
       have hpol:=Complex.norm_mul_exp_arg_mul_I (α 1 - c)
       rw [h1] at hpol;dsimp [θ₁];linear_combination hpol
      · rfl
     rw [hcongr]
     exact L71 hG.1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (h5.mono (Icc_subset_Icc_right hG.2.le))
      (fun t ht => hp t (Icc_subset_Icc_right hG.2.le ht))
      (by fun_prop) (fun t ⟨ha,hb⟩ => ⟨by nlinarith [hG.1],by nlinarith [hG.1]⟩)
      (by ring) (by ring)
   have hP : L92 (fun t => L90 c r v0 t - z) (1 / 2) 1 =
      L92 v1 s_mid 1:=by
     have hcongr : L92 (fun t => L90 c r v0 t - z) (1 / 2) 1 =
       L92 (fun t => v1 (s_mid+(2*t - 1)*(1 - s_mid))) (1 / 2) 1:=by
      have hsub : MapsTo (fun t : ℝ => s_mid+(2*t - 1)*(1 - s_mid)) (Icc (1 / 2) 1) (Icc 0 1) :=
       fun t ⟨ha,hb⟩ => ⟨by nlinarith [hG.1,hG.2],by nlinarith [hG.1,hG.2]⟩
      have hc_rhs : ContinuousOn (fun t => v1 (s_mid+(2*t - 1)*(1 - s_mid))) (Icc (1 / 2) 1) :=
       h5.comp (by fun_prop) hsub
      have hn_rhs : ∀ t∈Icc (1 / 2 : ℝ) 1,v1 (s_mid+(2*t - 1)*(1 - s_mid))≠0 :=
       fun t ht => hp _ (hsub ht)
      obtain ⟨L,hL,hexp⟩:=L68 (by norm_num : (1 / 2 : ℝ) ≤ 1) hc_rhs hn_rhs
      rw [L42 (by norm_num) hc_rhs hn_rhs hL hexp,
       L42 (by norm_num) (hc2z.mono (Icc_subset_Icc_left (by norm_num)))
        (fun t ht => hn2 t (Icc_subset_Icc_left (by norm_num) ht)) hL ?_]
      intro t ⟨ha,hb⟩
      rw [hexp t ⟨ha,hb⟩]
      dsimp [v1,L90,v0]
      have hX : Complex.arg (α (1 - 1) - c)=θ₀:=by simp [θ₀]
      have hJ : Complex.arg (α (1 - 0) - c)=θ₁:=by simp [θ₁]
      rw [hX,hJ]
      have hH : exp (((θ₁+(s_mid+(2*t - 1)*(1 - s_mid))*(2*Real.pi) : ℝ) : ℂ)*I) =
        exp (((θ₀+(2*t - 1)*Δ₂ : ℝ) : ℂ)*I):=by
       have h1' : (s_mid+(2*t - 1)*(1 - s_mid))*(2*Real.pi)=Δ₁+(2*t - 1)*Δ₂:=by
        have hs1 : s_mid*(2*Real.pi)=Δ₁:=by dsimp [s_mid];field_simp [pi_ne_zero]
        have hs2 : (1 - s_mid)*(2*Real.pi)=Δ₂:=by linarith
        calc
           (s_mid+(2*t - 1)*(1 - s_mid))*(2*Real.pi)
         =s_mid*(2*Real.pi)+(2*t - 1)*((1 - s_mid)*(2*Real.pi)):=by ring
         _=Δ₁+(2*t - 1)*Δ₂:=by rw [hs1,hs2]
       rw [h1']
       dsimp [Δ₁,L94]
       split_ifs
       · congr 1;push_cast;ring
       ·
        rw [show ((θ₁+(θ₀ - θ₁+2*Real.pi+(2*t - 1)*Δ₂) : ℝ) : ℂ)*I =
          ((θ₀+(2*t - 1)*Δ₂ : ℝ) : ℂ)*I+2*Real.pi*I by push_cast;ring,
         exp_add,Complex.exp_two_pi_mul_I,mul_one]
      rw [hH]
      split_ifs with hle
      ·
       have hteq : t=1 / 2:=le_antisymm hle ha
       rw [hteq]
       have ha1 : 1 - (2 : ℝ)*(1 / 2)=0:=by norm_num
       have ha2 : θ₀+(2*(1 / 2 : ℝ) - 1)*Δ₂=θ₀:=by ring
       rw [ha1,ha2]
       have hpol:=Complex.norm_mul_exp_arg_mul_I (α 0 - c)
       rw [h0] at hpol;dsimp [θ₀];linear_combination hpol
      · rfl
     rw [hcongr]
     exact L71 hG.2.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (h5.mono (Icc_subset_Icc_left hG.1.le))
      (fun t ht => hp t (Icc_subset_Icc_left hG.1.le ht))
      (by fun_prop) (fun t ⟨ha,hb⟩ => ⟨by nlinarith [hG.2],by nlinarith [hG.2]⟩)
      (by ring) (by ring)
   rw [hw,hx,hN,hP]
   have hT:=L63 hG.1.le hG.2.le h5 hp
   have h3 : v1 0=v1 1:=by
     dsimp [v1]
     rw [show ((θ₁+1*(2*Real.pi) : ℝ) : ℂ)*I =
       ((θ₁+0*(2*Real.pi) : ℝ) : ℂ)*I+2*Real.pi*I by push_cast;ring,
      exp_add,Complex.exp_two_pi_mul_I,mul_one]
   have hcw:=L76 zero_le_one h5 hp h3
   rw [L20 hr hzB θ₁] at hcw
   linear_combination -hT+hcw
  have hc1z : ContinuousOn (fun t => L90 c r α t - z) (Icc 0 1):=hc1.sub continuousOn_const
  have hc2z : ContinuousOn (fun t => L90 c r v0 t - z) (Icc 0 1):=hc2.sub continuousOn_const
  rw [L76 zero_le_one hc1z hn1 (by simp [hl1]),
   L76 zero_le_one hc2z hn2 (by simp [hl2])] at hl
  have hS : ((L89 (fun t => L90 c r α t - z) 0 1 +
     L89 (fun t => L90 c r v0 t - z) 0 1 : ℤ) : ℂ) *
     (2*Real.pi*I)=((1 : ℤ) : ℂ)*(2*Real.pi*I):=by
   push_cast;linear_combination hl
  exact Int.cast_injective (mul_right_cancel₀ hB hS)
 have h7 : L91 c r α=L95 c r v0:=by
  have hα_rev_img : v0 '' Icc 0 1=α '' Icc 0 1:=by
   ext w;simp only [mem_image,mem_Icc,v0]
   constructor
   · rintro ⟨t,⟨ha,hb⟩,rfl⟩;exact ⟨1 - t,⟨by linarith,by linarith⟩,rfl⟩
   · rintro ⟨t,⟨ha,hb⟩,rfl⟩;exact ⟨1 - t,⟨by linarith,by linarith⟩,by ring_nf⟩
  ext z
  simp only [L91,L95,mem_ofPred_eq,hα_rev_img]
  constructor
  ·
   rintro ⟨hz,hw0⟩
   have hs:=he z hz
   exact ⟨hz,by omega⟩
  ·
   rintro ⟨hz,hw1⟩
   have hs:=he z hz
   exact ⟨hz,by omega⟩
 have hu : v0 '' Ioo 0 1=α '' Ioo 0 1:=by
  ext w;simp only [mem_image,mem_Ioo,v0]
  constructor
  · rintro ⟨t,⟨ha,hb⟩,rfl⟩;exact ⟨1 - t,⟨by linarith,by linarith⟩,rfl⟩
  · rintro ⟨t,⟨ha,hb⟩,rfl⟩;exact ⟨1 - t,⟨by linarith,by linarith⟩,by ring_nf⟩
 refine ⟨hleft_open,hleft_conn,h7 ▸ hrev_open,h7 ▸ hrev_conn,?_,?_,hcl_left,
  by rw [h7,← hu];exact hcl_rev⟩
 · rw [Set.disjoint_left];rintro z ⟨_,h1⟩ ⟨_,h0'⟩;omega
 ·
  ext z
  simp only [mem_union,L95,L91,mem_ofPred_eq]
  constructor
  · rintro (⟨hz,_⟩ | ⟨hz,_⟩) <;> exact hz
  ·
   intro hz
   have hzΓ : z∈(L90 c r α '' Icc 0 1)ᶜ:=by
     rintro ⟨t,ht,rfl⟩
     by_cases hle : t ≤ 1 / 2
     ·
      apply hz.2;refine ⟨2*t,⟨by linarith [ht.1],by linarith⟩,?_⟩
      dsimp [L90];rw [if_pos hle]
     ·
      have hn : ‖L90 c r α t - c‖=r:=by
       dsimp [L90];rw [if_neg hle,add_sub_cancel_left,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos hr,norm_exp_ofReal_mul_I,mul_one]
      have hlt : ‖L90 c r α t - c‖ < r:=by simpa [mem_ball,dist_eq_norm] using hz.1
      linarith
   rcases hall_α z hzΓ with hw0 | hw1
   · exact Or.inr ⟨hz,hw0⟩
   · exact Or.inl ⟨hz,hw1⟩
lemma L9 {γ₁ γ₂ : ℝ→ℂ} {a₁ b₁ a₂ b₂ : ℝ} {φ : ℝ→ℝ}
  {c₀ : ℂ} {r₀ : ℝ}
  (hγ1 : ContinuousOn γ₁ (Icc 0 1)) (hloop1 : γ₁ 0=γ₁ 1)
  (hγ2 : ContinuousOn γ₂ (Icc 0 1)) (hloop2 : γ₂ 0=γ₂ 1)
  (ha1 : 0 ≤ a₁) (hab1 : a₁ ≤ b₁) (hb1 : b₁ ≤ 1)
  (ha2 : 0 ≤ a₂) (hab2 : a₂ ≤ b₂) (hb2 : b₂ ≤ 1)
  (hφ_cont : ContinuousOn φ (Icc a₂ b₂)) (hφ_maps : MapsTo φ (Icc a₂ b₂) (Icc a₁ b₁))
  (hφa : φ a₂=a₁) (hφb : φ b₂=b₁) (hφ_eq : ∀ t∈Icc a₂ b₂,γ₁ (φ t)=γ₂ t)
  (hout1 : ∀ t∈Icc 0 a₁∪Icc b₁ 1,γ₁ t ∉ ball c₀ r₀)
  (hout2 : ∀ t∈Icc 0 a₂∪Icc b₂ 1,γ₂ t ∉ ball c₀ r₀) :
  ∃ C : ℤ,∀ z∈ball c₀ r₀ \ (γ₂ '' Icc a₂ b₂),
   L89 (fun t => γ₁ t - z) 0 1 - L89 (fun t => γ₂ t - z) 0 1=C:=by
 have hi : (2*Real.pi*I : ℂ)≠0:=by simp [pi_ne_zero,I_ne_zero]
 let D : ℂ→ℂ:=fun z =>
  L92 (fun t => γ₁ t - z) 0 a₁+L92 (fun t => γ₁ t - z) b₁ 1 -
  L92 (fun t => γ₂ t - z) 0 a₂ - L92 (fun t => γ₂ t - z) b₂ 1
 have h3 : ∀ (γ : ℝ→ℂ) (a b : ℝ),0 ≤ a→a ≤ b→b ≤ 1 →
   ContinuousOn γ (Icc 0 1)→(∀ t∈Icc a b,γ t ∉ ball c₀ r₀) →
   ContinuousOn (fun z => L92 (fun t => γ t - z) a b) (ball c₀ r₀):=by
  intro γ a b ha hab hb hγ hmiss z₀ hz₀
  let v0 : ℝ→ℝ:=fun t => max a (min b t)
  have h7 : ∀ t,v0 t∈Icc a b:=fun t => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have ho : ∀ t∈Icc a b,v0 t=t:=fun t ⟨h1,h2⟩ => by
   simp [v0,min_eq_right h2,max_eq_right h1]
  have hw : Icc a b⊆Icc 0 1:=Icc_subset_Icc ha hb
  let H : ℂ × ℝ→ℂ:=fun p => γ (v0 p.2) - p.1
  have hf : Continuous H :=
   ((hγ.mono hw).comp_continuous
    ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_snd)
    fun p => h7 p.2).sub continuous_fst
  have hlc:=L25 hab (s₀:=z₀) (H:=H)
   (fun t _ => hf.continuousAt)
   (fun t ht h0 => by
    dsimp [H] at h0;rw [ho t ht] at h0
    exact hmiss t ht ((sub_eq_zero.mp h0).symm ▸ hz₀))
   (Filter.Eventually.of_forall fun z => (hf.comp (continuous_const.prodMk continuous_id)).continuousOn)
  have hev : (fun z => L92 (fun t => H (z,t)) a b) =ᶠ[𝓝 z₀]
    (fun z => L92 (fun t => γ t - z) a b):=by
   filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
   have hc1 : ContinuousOn (fun t => γ t - z) (Icc a b):=(hγ.mono hw).sub continuousOn_const
   have hne1 : ∀ t∈Icc a b,γ t - z≠0:=fun t ht h0 => hmiss t ht ((sub_eq_zero.mp h0).symm ▸ hz)
   have hcH : ContinuousOn (fun t => H (z,t)) (Icc a b) :=
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
   obtain ⟨L,hL,hexp⟩:=L68 hab hc1 hne1
   rw [L42 hab hc1 hne1 hL hexp,
    L42 hab hcH (fun t ht => by dsimp [H];rw [ho t ht];exact hne1 t ht)
     hL (fun t ht => by dsimp [H];rw [ho t ht];exact hexp t ht)]
  exact (hlc.congr hev).continuousWithinAt
 have hd : ContinuousOn D (ball c₀ r₀) :=
  (((h3 γ₁ 0 a₁ le_rfl ha1 (le_trans hab1 hb1) hγ1 (fun t ht => hout1 t (Or.inl ht))).add
   (h3 γ₁ b₁ 1 (le_trans ha1 hab1) hb1 le_rfl hγ1 (fun t ht => hout1 t (Or.inr ht)))).sub
   (h3 γ₂ 0 a₂ le_rfl ha2 (le_trans hab2 hb2) hγ2 (fun t ht => hout2 t (Or.inl ht)))).sub
   (h3 γ₂ b₂ 1 (le_trans ha2 hab2) hb2 le_rfl hγ2 (fun t ht => hout2 t (Or.inr ht)))
 have hj : ∀ z∈ball c₀ r₀,exp (D z)=1:=by
  intro z hz
  have hx : ∀ t∈Icc 0 a₁,γ₁ t - z≠0:=fun t ht h0 => hout1 t (Or.inl ht) ((sub_eq_zero.mp h0).symm ▸ hz)
  have hD : ∀ t∈Icc b₁ 1,γ₁ t - z≠0:=fun t ht h0 => hout1 t (Or.inr ht) ((sub_eq_zero.mp h0).symm ▸ hz)
  have hB : ∀ t∈Icc 0 a₂,γ₂ t - z≠0:=fun t ht h0 => hout2 t (Or.inl ht) ((sub_eq_zero.mp h0).symm ▸ hz)
  have hy : ∀ t∈Icc b₂ 1,γ₂ t - z≠0:=fun t ht h0 => hout2 t (Or.inr ht) ((sub_eq_zero.mp h0).symm ▸ hz)
  have hH : ContinuousOn (fun t => γ₁ t - z) (Icc 0 a₁) :=
   (hγ1.mono (Icc_subset_Icc_right (le_trans hab1 hb1))).sub continuousOn_const
  have hC : ContinuousOn (fun t => γ₁ t - z) (Icc b₁ 1) :=
   (hγ1.mono (Icc_subset_Icc_left (le_trans ha1 hab1))).sub continuousOn_const
  have hE : ContinuousOn (fun t => γ₂ t - z) (Icc 0 a₂) :=
   (hγ2.mono (Icc_subset_Icc_right (le_trans hab2 hb2))).sub continuousOn_const
  have hI : ContinuousOn (fun t => γ₂ t - z) (Icc b₂ 1) :=
   (hγ2.mono (Icc_subset_Icc_left (le_trans ha2 hab2))).sub continuousOn_const
  dsimp [D]
  rw [exp_sub,exp_sub,exp_add,
   L84 ha1 hH hx,L84 hb1 hC hD,
   L84 ha2 hE hB,L84 hb2 hI hy]
  have hr : γ₁ a₁=γ₂ a₂:=by rw [← hφa,hφ_eq a₂ (left_mem_Icc.mpr hab2)]
  have hv : γ₁ b₁=γ₂ b₂:=by rw [← hφb,hφ_eq b₂ (right_mem_Icc.mpr hab2)]
  have hh : γ₁ 0 - z≠0:=hx 0 (left_mem_Icc.mpr ha1)
  have hp : γ₂ 0 - z≠0:=hB 0 (left_mem_Icc.mpr ha2)
  have hq : γ₂ b₂ - z≠0:=hy b₂ (left_mem_Icc.mpr hb2)
  have hg : γ₂ a₂ - z≠0:=hB a₂ (right_mem_Icc.mpr ha2)
  rw [hloop1] at hh ⊢
  rw [hloop2] at hp ⊢
  rw [hr,hv]
  field_simp [hh,hp,hg,hq]
 by_cases hr0 : r₀ ≤ 0
 ·
  refine ⟨0,fun z ⟨hzB,_⟩ => ?_⟩
  rw [mem_ball] at hzB;linarith [dist_nonneg (x:=z) (y:=c₀)]
 push Not at hr0
 have hm : ∀ z∈ball c₀ r₀,∃ k : ℤ,D z=(k : ℂ)*(2*Real.pi*I):=by
  intro z hz
  have h:=(Complex.exp_eq_exp_iff_exists_int).mp ((hj z hz).trans Complex.exp_zero.symm)
  simpa using h
 obtain ⟨C,hC0⟩:=hm c₀ (mem_ball_self hr0)
 have h5 : ∀ z∈ball c₀ r₀,D z=(C : ℂ)*(2*Real.pi*I):=by
  intro z hz
  let seg : ℝ→ℂ:=fun s => c₀+(s : ℂ)*(z - c₀)
  have h4 : MapsTo seg (Icc (0 : ℝ) 1) (ball c₀ r₀):=by
   intro s ⟨hs0,hs1⟩
   rw [mem_ball,dist_eq_norm]
   dsimp [seg]
   rw [add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs,abs_of_nonneg hs0]
   have hlt : ‖z - c₀‖ < r₀:=by simpa [mem_ball,dist_eq_norm] using hz
   nlinarith [norm_nonneg (z - c₀)]
  have h8 : ContinuousOn (D ∘ seg) (Icc 0 1):=hd.comp (by fun_prop) h4
  obtain ⟨k,hk⟩:=L50 zero_le_one h8 continuousOn_const
   (fun s hs => by rw [Function.comp_apply,hj _ (h4 hs),Complex.exp_zero])
  have h0:=hk 0 (left_mem_Icc.mpr zero_le_one)
  have h1:=hk 1 (right_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply,seg,ofReal_zero,zero_mul,add_zero,
   ofReal_one,one_mul,add_sub_cancel,sub_zero] at h0 h1
  rw [h1,← h0,hC0]
 refine ⟨C,fun z ⟨hzB,hz2⟩ => ?_⟩
 have hne1 : ∀ t∈Icc (0 : ℝ) 1,γ₁ t - z≠0:=by
  intro t ht h0
  by_cases hmid : t∈Icc a₁ b₁
  ·
   obtain ⟨s,hs,hφs⟩:=intermediate_value_Icc hab2 hφ_cont ⟨hφa.symm ▸ hmid.1,hφb.symm ▸ hmid.2⟩
   apply hz2
   exact ⟨s,hs,by rw [← hφ_eq s hs,hφs,sub_eq_zero.mp h0]⟩
  ·
   simp only [mem_Icc,not_and_or,not_le] at hmid
   rcases hmid with hlt | hgt
   · exact hout1 t (Or.inl ⟨ht.1,hlt.le⟩) ((sub_eq_zero.mp h0).symm ▸ hzB)
   · exact hout1 t (Or.inr ⟨hgt.le,ht.2⟩) ((sub_eq_zero.mp h0).symm ▸ hzB)
 have hG : ∀ t∈Icc (0 : ℝ) 1,γ₂ t - z≠0:=by
  intro t ht h0
  by_cases hmid : t∈Icc a₂ b₂
  · exact hz2 ⟨t,hmid,sub_eq_zero.mp h0⟩
  ·
   simp only [mem_Icc,not_and_or,not_le] at hmid
   rcases hmid with hlt | hgt
   · exact hout2 t (Or.inl ⟨ht.1,hlt.le⟩) ((sub_eq_zero.mp h0).symm ▸ hzB)
   · exact hout2 t (Or.inr ⟨hgt.le,ht.2⟩) ((sub_eq_zero.mp h0).symm ▸ hzB)
 have hF : ContinuousOn (fun t => γ₁ t - z) (Icc 0 1):=hγ1.sub continuousOn_const
 have hJ : ContinuousOn (fun t => γ₂ t - z) (Icc 0 1):=hγ2.sub continuousOn_const
 have h9 : L92 (fun t => γ₁ t - z) a₁ b₁=L92 (fun t => γ₂ t - z) a₂ b₂:=by
  have hA:=L71 hab1 hab2 (hF.mono (Icc_subset_Icc ha1 hb1))
   (fun t ht => hne1 t (Icc_subset_Icc ha1 hb1 ht)) hφ_cont hφ_maps hφa hφb
  rw [← hA]
  change L92 (fun t => (fun u => γ₁ u - z) (φ t)) a₂ b₂=L92 (fun t => γ₂ t - z) a₂ b₂
  have hl : ContinuousOn (fun t => (fun u => γ₁ u - z) (φ t)) (Icc a₂ b₂) :=
   (hF.mono (Icc_subset_Icc ha1 hb1)).comp hφ_cont hφ_maps
  have hn : ∀ t∈Icc a₂ b₂,γ₁ (φ t) - z≠0 :=
   fun t ht => hne1 (φ t) (Icc_subset_Icc ha1 hb1 (hφ_maps ht))
  obtain ⟨L,hL,hexp⟩:=L68 hab2 hl hn
  rw [L42 hab2 hl hn hL hexp,
   L42 hab2 (hJ.mono (Icc_subset_Icc ha2 hb2))
    (fun t ht => hG t (Icc_subset_Icc ha2 hb2 ht)) hL
    (fun t ht => by rw [← hφ_eq t ht];exact hexp t ht)]
 have h6 : L92 (fun t => γ₁ t - z) 0 1 =
   L92 (fun t => γ₁ t - z) 0 a₁+L92 (fun t => γ₁ t - z) a₁ b₁ +
   L92 (fun t => γ₁ t - z) b₁ 1:=by
  rw [L63 (le_trans ha1 hab1) hb1 hF hne1,
   L63 ha1 hab1 (hF.mono (Icc_subset_Icc_right hb1))
    (fun t ht => hne1 t (Icc_subset_Icc_right hb1 ht))]
 have hc : L92 (fun t => γ₂ t - z) 0 1 =
   L92 (fun t => γ₂ t - z) 0 a₂+L92 (fun t => γ₂ t - z) a₂ b₂ +
   L92 (fun t => γ₂ t - z) b₂ 1:=by
  rw [L63 (le_trans ha2 hab2) hb2 hJ hG,
   L63 ha2 hab2 (hJ.mono (Icc_subset_Icc_right hb2))
    (fun t ht => hG t (Icc_subset_Icc_right hb2 ht))]
 have he : L92 (fun t => γ₁ t - z) 0 1 - L92 (fun t => γ₂ t - z) 0 1=D z:=by
  dsimp [D];rw [h6,hc,h9];ring
 rw [L76 zero_le_one hF hne1 (by simp [hloop1]),
  L76 zero_le_one hJ hG (by simp [hloop2]),h5 z hzB] at he
 have hu : ((L89 (fun t => γ₁ t - z) 0 1 - L89 (fun t => γ₂ t - z) 0 1 : ℤ) : ℂ) *
   (2*Real.pi*I)=(C : ℂ)*(2*Real.pi*I):=by
  push_cast;linear_combination he
 exact Int.cast_injective (mul_right_cancel₀ hi hu)
end
section
open scoped Manifold Topology
open Set Metric MeasureTheory Filter
structure HoloChart (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
 e : OpenPartialHomeomorph X ℂ
 target_eq : e.target=ball (0 : ℂ) 1
 mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source
 mdiff_symm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm (ball (0 : ℂ) 1)
namespace HoloChart
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
def source (φ : HoloChart X) : Set X:=φ.e.source
def halfSource (φ : HoloChart X) : Set X :=
 φ.source∩φ.e ⁻¹' ball (0 : ℂ) (1 / 2)
def quarterSource (φ : HoloChart X) : Set X :=
 φ.source∩φ.e ⁻¹' ball (0 : ℂ) (1 / 4)
lemma isOpen_source (φ : HoloChart X) : IsOpen φ.source :=
 φ.e.open_source
lemma isOpen_halfSource (φ : HoloChart X) : IsOpen φ.halfSource :=
 φ.e.continuousOn_toFun.isOpen_inter_preimage
  φ.isOpen_source isOpen_ball
lemma isOpen_quarterSource (φ : HoloChart X) : IsOpen φ.quarterSource :=
 φ.e.continuousOn_toFun.isOpen_inter_preimage
  φ.isOpen_source isOpen_ball
lemma quarterSource_subset_halfSource (φ : HoloChart X) : φ.quarterSource⊆φ.halfSource:=by
 intro x ⟨hx,hball⟩
 refine ⟨hx,?_⟩
 rw [mem_preimage,mem_ball,dist_zero_right] at hball ⊢
 linarith
lemma halfSource_subset_source (φ : HoloChart X) : φ.halfSource⊆φ.source :=
 inter_subset_left
lemma mem_ball_of_mem_source (φ : HoloChart X) {x : X} (hx : x∈φ.source) :
  φ.e x∈ball (0 : ℂ) 1:=by
 rw [← φ.target_eq]
 exact φ.e.map_source hx
lemma symm_mem_source (φ : HoloChart X) {w : ℂ} (hw : w∈ball (0 : ℂ) 1) :
  φ.e.symm w∈φ.source :=
 φ.e.map_target (by rw [φ.target_eq];exact hw)
lemma symm_mem_halfSource (φ : HoloChart X) {w : ℂ} (hw : w∈ball (0 : ℂ) (1 / 2)) :
  φ.e.symm w∈φ.halfSource:=by
 have hw1 : w∈ball (0 : ℂ) 1:=by
  rw [mem_ball,dist_zero_right] at hw ⊢;linarith
 refine ⟨φ.symm_mem_source hw1,?_⟩
 rw [mem_preimage,φ.e.right_inv (by rw [φ.target_eq];exact hw1)]
 exact hw
lemma left_inv (φ : HoloChart X) {x : X} (hx : x∈φ.source) :
  φ.e.symm (φ.e x)=x :=
 φ.e.left_inv hx
lemma right_inv (φ : HoloChart X) {w : ℂ} (hw : w∈ball (0 : ℂ) 1) :
  φ.e (φ.e.symm w)=w :=
 φ.e.right_inv (by rw [φ.target_eq];exact hw)
end HoloChart
lemma L59 {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X] (x₀ : X) :
  ∃ φ : HoloChart X,x₀∈φ.quarterSource∧φ.e x₀=0:=by
 let e : OpenPartialHomeomorph X ℂ:=chartAt ℂ x₀
 have h8 : x₀∈e.source:=mem_chart_source ℂ x₀
 have h7 : e x₀∈e.target:=e.map_source h8
 obtain ⟨r,hr_pos,hr_sub⟩:=Metric.isOpen_iff.mp e.open_target (e x₀) h7
 have hr0 : (r : ℂ)≠0:=ofReal_ne_zero.mpr hr_pos.ne'
 let s : Set X:=e.source∩e ⁻¹' ball (e x₀) r
 have h5 : IsOpen s :=
  e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
 have h2 : ∀ z∈ball (0 : ℂ) 1,e x₀+(r : ℂ)*z∈ball (e x₀) r:=by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,
   norm_eq_abs,abs_of_pos hr_pos]
  nlinarith
 let e2 : OpenPartialHomeomorph X ℂ :=
  {
   toFun:=fun x => (e x - e x₀) / (r : ℂ)
   invFun:=fun z => e.symm (e x₀+(r : ℂ)*z)
   source:=s
   target:=ball (0 : ℂ) 1
   map_source':=fun x ⟨_,hxB⟩ => by
    rw [mem_preimage,mem_ball,dist_eq_norm] at hxB
    rw [mem_ball,dist_zero_right,norm_div,norm_real,norm_eq_abs,
     abs_of_pos hr_pos]
    exact (div_lt_one hr_pos).mpr hxB
   map_target':=fun z hz => by
    have hb:=h2 z hz
    have ht:=hr_sub hb
    refine ⟨e.map_target ht,?_⟩
    rw [mem_preimage,e.right_inv ht]
    exact hb
   left_inv':=fun x ⟨hxS,_⟩ => by
    have h1 : e x₀+(r : ℂ)*((e x - e x₀) / (r : ℂ))=e x:=by
     field_simp [hr0];ring
    rw [h1,e.left_inv hxS]
   right_inv':=fun z hz => by
    have ht:=hr_sub (h2 z hz)
    rw [e.right_inv ht]
    field_simp [hr0];ring
   open_source:=h5
   open_target:=isOpen_ball
   continuousOn_toFun :=
    ((e.continuousOn_toFun.mono inter_subset_left).sub continuousOn_const).div_const _
   continuousOn_invFun :=
    e.continuousOn_invFun.comp (by fun_prop : ContinuousOn (fun z : ℂ => e x₀+(r : ℂ)*z) _)
     fun z hz => hr_sub (h2 z hz) }
 have h9 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source:=by
  have h:=@mdifferentiableOn_extChartAt ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) X _ _ _ x₀
  simpa [e,extChartAt] using h
 have h3 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target:=by
  have h:=@mdifferentiableOn_extChartAt_symm ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) X _ _ _ x₀
  simpa [e,extChartAt] using h
 have h6 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => (w - e x₀) / (r : ℂ)) univ:=by
  rw [mdifferentiableOn_iff]
  refine ⟨by fun_prop,fun _ _ => ?_⟩
  simp only [extChartAt_model_space_eq_id]
  have hd : Differentiable ℂ (fun w : ℂ => (w - e x₀) / (r : ℂ)) :=
   (differentiable_id.sub (differentiable_const _)).div_const _
  exact hd.differentiableOn
 have h0 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => e x₀+(r : ℂ)*z) univ:=by
  rw [mdifferentiableOn_iff]
  refine ⟨by fun_prop,fun _ _ => ?_⟩
  simp only [extChartAt_model_space_eq_id]
  have hd : Differentiable ℂ (fun z : ℂ => e x₀+(r : ℂ)*z) :=
   (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  exact hd.differentiableOn
 have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e2 e2.source :=
  h6.comp (h9.mono inter_subset_left) (subset_univ _)
 have h4 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e2.symm (ball (0 : ℂ) 1) :=
  h3.comp (h0.mono (subset_univ _)) fun z hz => hr_sub (h2 z hz)
 refine ⟨⟨e2,rfl,hmd,h4⟩,?_,?_⟩
 ·
  refine ⟨⟨h8,by rw [mem_preimage,mem_ball,dist_self];exact hr_pos⟩,?_⟩
  rw [mem_preimage,mem_ball,dist_zero_right]
  change ‖(e x₀ - e x₀) / (r : ℂ)‖ < 1 / 4
  norm_num
 ·
  change (e x₀ - e x₀) / (r : ℂ)=0
  simp
lemma L45 {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] :
  ∃ (m : ℕ) (Φ : Fin m→HoloChart X),(⋃ i,(Φ i).quarterSource)=univ:=by
 choose φ hφ _ using fun x : X => L59 x
 have h0 : (univ : Set X)⊆⋃ x : X,(φ x).quarterSource:=by
  intro x _;exact mem_iUnion.mpr ⟨x,hφ x⟩
 obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover (fun x => (φ x).quarterSource)
  (fun x => (φ x).isOpen_quarterSource) h0
 let v0 : Fin t.card ≃ t:=(Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
 refine ⟨t.card,fun i => φ (v0 i).1,?_⟩
 ext x;simp only [mem_iUnion,mem_univ,iff_true]
 have hx:=ht (mem_univ x)
 simp only [mem_iUnion] at hx
 obtain ⟨y,hy,hxy⟩:=hx
 exact ⟨v0.symm ⟨y,hy⟩,by simpa using hxy⟩
lemma L3 {h : ℂ→ℂ} {U : Set ℂ}
  (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h U) : DifferentiableOn ℂ h U:=by
 rw [mdifferentiableOn_iff] at hh
 have h0:=hh.2 0 0
 rw [extChartAt_model_space_eq_id] at h0
 simpa using h0
lemma L34 {g h : ℂ→ℂ} {U V : Set ℂ}
  (hU : IsOpen U) (hV : IsOpen V)
  (hg : DifferentiableOn ℂ g U) (hh : DifferentiableOn ℂ h V)
  (hmap : MapsTo g U V) (hinv : ∀ z∈U,h (g z)=z) :
  ContinuousOn (deriv g) U∧∀ z∈U,HasStrictDerivAt g (deriv g z) z∧deriv g z≠0:=by
 refine ⟨(hg.deriv hU).continuousOn,fun z hz => ?_⟩
 have hsd : HasStrictDerivAt g (deriv g z) z :=
  ((hg.contDiffOn (n:=2) hU).contDiffAt (hU.mem_nhds hz)).hasStrictDerivAt (by norm_num)
 have hdg : HasDerivAt g (deriv g z) z:=hsd.hasDerivAt
 have hdh : HasDerivAt h (deriv h (g z)) (g z) :=
  (hh.differentiableAt (hV.mem_nhds (hmap hz))).hasDerivAt
 have h1 : HasDerivAt (h ∘ g) (deriv h (g z)*deriv g z) z:=hdh.comp z hdg
 have hid : HasDerivAt (h ∘ g) 1 z:=by
  refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  exact hinv w hw
 have h2 : deriv h (g z)*deriv g z=1:=h1.unique hid
 refine ⟨hsd,fun h0 => ?_⟩
 rw [h0,mul_zero] at h2
 exact zero_ne_one h2
lemma HoloChart.transition_holo {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X] (φ₁ φ₂ : HoloChart X) :
  let U:=ball (0 : ℂ) 1∩φ₁.e.symm ⁻¹' φ₂.source
  IsOpen U ∧
   DifferentiableOn ℂ (φ₂.e ∘ φ₁.e.symm) U ∧
   ∀ w∈U,
    HasStrictDerivAt (φ₂.e ∘ φ₁.e.symm)
     (deriv (φ₂.e ∘ φ₁.e.symm) w) w ∧
    deriv (φ₂.e ∘ φ₁.e.symm) w≠0:=by
 intro U
 let V:=ball (0 : ℂ) 1∩φ₂.e.symm ⁻¹' φ₁.source
 have hU : IsOpen U :=
  (φ₁.e.continuousOn_invFun.mono (by rw [φ₁.target_eq])).isOpen_inter_preimage
   isOpen_ball φ₂.isOpen_source
 have hV : IsOpen V :=
  (φ₂.e.continuousOn_invFun.mono (by rw [φ₂.target_eq])).isOpen_inter_preimage
   isOpen_ball φ₁.isOpen_source
 have hg : DifferentiableOn ℂ (φ₂.e ∘ φ₁.e.symm) U:=by
  apply L3
  exact φ₂.mdiff.comp (φ₁.mdiff_symm.mono inter_subset_left) inter_subset_right
 have hh : DifferentiableOn ℂ (φ₁.e ∘ φ₂.e.symm) V:=by
  apply L3
  exact φ₁.mdiff.comp (φ₂.mdiff_symm.mono inter_subset_left) inter_subset_right
 have h1 : MapsTo (φ₂.e ∘ φ₁.e.symm) U V:=by
  intro w ⟨hwB,hw2⟩
  refine ⟨φ₂.mem_ball_of_mem_source hw2,?_⟩
  rw [mem_preimage,Function.comp_apply,φ₂.left_inv hw2]
  exact φ₁.symm_mem_source hwB
 have h0 : ∀ w∈U,
   (φ₁.e ∘ φ₂.e.symm)
    ((φ₂.e ∘ φ₁.e.symm) w)=w:=by
  intro w ⟨hwB,hw2⟩
  simp only [Function.comp_apply,φ₂.left_inv hw2,φ₁.right_inv hwB]
 exact ⟨hU,hg,(L34 hU hV hg hh h1 h0).2⟩
lemma HoloChart.comp_biholo {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X] {G : Set X} (hG : IsOpen G)
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target) (φ : HoloChart X) :
  let U:=ball (0 : ℂ) 1∩f ⁻¹' φ.source
  IsOpen U ∧
   DifferentiableOn ℂ (φ.e ∘ f) U ∧
   ContinuousOn (deriv (φ.e ∘ f)) U ∧
   InjOn (φ.e ∘ f) U ∧
   ∀ z∈U,
    HasStrictDerivAt (φ.e ∘ f)
     (deriv (φ.e ∘ f) z) z ∧
    deriv (φ.e ∘ f) z≠0:=by
 intro U
 let V:=ball (0 : ℂ) 1∩φ.e.symm ⁻¹' G
 have hU : IsOpen U :=
  (f.continuousOn_toFun.mono (by rw [hs])).isOpen_inter_preimage isOpen_ball φ.isOpen_source
 have hV : IsOpen V :=
  (φ.e.continuousOn_invFun.mono (by rw [φ.target_eq])).isOpen_inter_preimage
   isOpen_ball hG
 have hg : DifferentiableOn ℂ (φ.e ∘ f) U:=by
  apply L3
  exact φ.mdiff.comp (hf.mono (by rw [hs];exact inter_subset_left)) inter_subset_right
 have hh : DifferentiableOn ℂ (f.symm ∘ φ.e.symm) V:=by
  apply L3
  exact hi.comp (φ.mdiff_symm.mono inter_subset_left) (by rw [ht];exact inter_subset_right)
 have h1 : MapsTo (φ.e ∘ f) U V:=by
  intro z ⟨hzB,hzφ⟩
  refine ⟨φ.mem_ball_of_mem_source hzφ,?_⟩
  rw [mem_preimage,Function.comp_apply,φ.left_inv hzφ,← ht]
  exact f.map_source (by rw [hs];exact hzB)
 have h0 : ∀ z∈U,(f.symm ∘ φ.e.symm)
   ((φ.e ∘ f) z)=z:=by
  intro z ⟨hzB,hzφ⟩
  simp only [Function.comp_apply,φ.left_inv hzφ]
  exact f.left_inv (by rw [hs];exact hzB)
 have h2 : InjOn (φ.e ∘ f) U:=by
  intro z₁ hz₁ z₂ hz₂ heq
  have:=congrArg (f.symm ∘ φ.e.symm) heq
  rwa [h0 z₁ hz₁,h0 z₂ hz₂] at this
 have hsd:=L34 hU hV hg hh h1 h0
 exact ⟨hU,hg,hsd.1,h2,hsd.2⟩
lemma L8 (c : ℂ) :
  ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det=‖c‖ ^ 2:=by
 change LinearMap.det (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap)=_
 rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
 have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
   ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap 0 0=c.re:=by
  simp [LinearMap.toMatrix_apply,Complex.basisOneI]
 have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
   ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap 1 0=c.im:=by
  simp [LinearMap.toMatrix_apply,Complex.basisOneI]
 have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
   ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap 0 1=-c.im:=by
  simp [LinearMap.toMatrix_apply,Complex.basisOneI]
 have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
   ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap 1 1=c.re:=by
  simp [LinearMap.toMatrix_apply,Complex.basisOneI]
 rw [h00,h10,h01,h11,← normSq_eq_norm_sq,normSq_apply]
 ring
noncomputable def μℂ : Measure ℂ :=
 Measure.map (Complex.equivRealProdCLM.symm) (volume.prod volume)
instance instIsAddHaarMeasure_μℂ : μℂ.IsAddHaarMeasure:=by
 unfold μℂ
 let e : ℝ × ℝ ≃ₜ ℂ:=Complex.equivRealProdCLM.symm.toHomeomorph
 have h0 : Tendsto e (cocompact (ℝ × ℝ)) (cocompact ℂ):=by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cocompact] at hs ⊢
  obtain ⟨K,hK,hKs⟩:=hs
  refine ⟨e ⁻¹' K,?_,fun x hx => hKs hx⟩
  have heq : e ⁻¹' K=e.symm '' K:=by
   ext p;simp only [mem_preimage,mem_image]
   exact ⟨fun h => ⟨e p,h,e.symm_apply_apply p⟩,fun ⟨z,hz,hp⟩ => by rwa [← hp,e.apply_symm_apply]⟩
  rw [heq]
  exact hK.image e.symm.continuous
 exact Measure.isAddHaarMeasure_map (volume.prod volume)
  Complex.equivRealProdCLM.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom
  e.continuous e.surjective h0
lemma L87 {h : ℂ→ENNReal} (hh : Measurable h) :
  ∫⁻ w,h w ∂μℂ=∫⁻ r : ℝ,∫⁻ θ : ℝ,h (⟨r,θ⟩ : ℂ) ∂volume ∂volume:=by
 unfold μℂ
 rw [lintegral_map hh Complex.equivRealProdCLM.symm.continuous.measurable]
 rw [lintegral_prod (fun p : ℝ × ℝ => h (Complex.equivRealProdCLM.symm p))
  (hh.comp Complex.equivRealProdCLM.symm.continuous.measurable).aemeasurable]
 simp_rw [show ∀ r θ : ℝ,Complex.equivRealProdCLM.symm (r,θ)=(⟨r,θ⟩ : ℂ) from fun r θ => by
  rw [Complex.equivRealProdCLM_symm_apply];apply Complex.ext <;> simp]
lemma L0 {α : Type*} [TopologicalSpace α]
  [MeasurableSpace α] [OpensMeasurableSpace α] {U : Set α} (hU : IsOpen U)
  {f : α→ℝ} (hf : ContinuousOn f U) : Measurable (U.indicator f):=by
 classical
 refine measurable_of_isOpen fun V hV => ?_
 have heq : (U.indicator f) ⁻¹' V=(U∩f ⁻¹' V)∪(if (0 : ℝ)∈V then Uᶜ else ∅):=by
  ext x
  by_cases hx : x∈U
  · simp [hx]
  · by_cases h0 : (0 : ℝ)∈V <;> simp [hx,h0]
 rw [heq]
 refine (hf.isOpen_inter_preimage hU hV).measurableSet.union ?_
 split_ifs
 · exact hU.measurableSet.compl
 · exact MeasurableSet.empty
noncomputable def L85 (r : ℝ) : ℝ:=Real.arccos (r / 2)
noncomputable def L88 (ζ : ℂ) (r θ : ℝ) : ℂ :=
 ζ*(1 - (r : ℂ)*exp ((θ : ℂ)*I))
noncomputable def L93 (ζ : ℂ) (w : ℂ) : ℂ :=
 ζ*(1 - (w.re : ℂ)*exp ((w.im : ℂ)*I))
lemma L57 {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
  0 < L85 r∧L85 r < Real.pi / 2:=by
 refine ⟨Real.arccos_pos.mpr (by linarith),Real.arccos_lt_pi_div_two.mpr (by linarith)⟩
lemma L56 {ζ : ℂ} (hζ : ‖ζ‖=1) {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
  ‖L88 ζ r θ - ζ‖=r:=by
 have h : L88 ζ r θ - ζ=-(ζ*((r : ℂ)*exp ((θ : ℂ)*I))):=by
  simp only [L88];ring
 rw [h,norm_neg,norm_mul,norm_mul,hζ,one_mul,norm_real,norm_eq_abs,
  abs_of_nonneg hr0,norm_exp_ofReal_mul_I,mul_one]
lemma L61 {ζ : ℂ} (hζ : ‖ζ‖=1) (r θ : ℝ) :
  ‖L88 ζ r θ‖ ^ 2=1 - 2*r*cos θ+r ^ 2:=by
 rw [L88,norm_mul,hζ,one_mul,← normSq_eq_norm_sq,normSq_apply]
 have hre : (1 - (r : ℂ)*exp ((θ : ℂ)*I)).re=1 - r*cos θ:=by
  simp [exp_ofReal_mul_I_re]
 have him : (1 - (r : ℂ)*exp ((θ : ℂ)*I)).im=-r*sin θ:=by
  simp [exp_ofReal_mul_I_im]
 rw [hre,him]
 have hsc:=sin_sq_add_cos_sq θ
 nlinarith
lemma L41 {ζ : ℂ} (hζ : ‖ζ‖=1) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2)
  {θ : ℝ} (hθ : θ∈Icc (-Real.pi) Real.pi) :
  L88 ζ r θ∈ball (0 : ℂ) 1↔θ∈Ioo (-L85 r) (L85 r):=by
 have hα:=L57 hr0 hr2
 have h5 : cos (L85 r)=r / 2 :=
  Real.cos_arccos (by linarith) (by linarith)
 rw [mem_ball,dist_zero_right]
 have hsq : ‖L88 ζ r θ‖ < 1↔‖L88 ζ r θ‖ ^ 2 < 1:=by
  constructor <;> intro h <;> nlinarith [norm_nonneg (L88 ζ r θ)]
 rw [hsq,L61 hζ]
 have h0 : 1 - 2*r*cos θ+r ^ 2 < 1↔cos (L85 r) < cos θ:=by
  rw [h5];constructor <;> intro h <;> nlinarith
 rw [h0]
 have h3 : |θ|∈Icc 0 Real.pi:=⟨abs_nonneg θ,abs_le.mpr hθ⟩
 have h4 : L85 r∈Icc 0 Real.pi:=⟨hα.1.le,by linarith [hα.2,pi_pos]⟩
 rw [← cos_abs θ]
 constructor
 ·
  intro hlt
  have h6 : |θ| < L85 r:=by
   by_contra hge
   have hle : L85 r ≤ |θ|:=le_of_not_gt hge
   rcases eq_or_lt_of_le hle with heq | hgt
   · rw [heq] at hlt;exact lt_irrefl _ hlt
   · exact (strictAntiOn_cos h4 h3 hgt).not_gt hlt
  exact abs_lt.mp h6
 ·
  intro ⟨h1,h2⟩
  exact strictAntiOn_cos h3 h4 (abs_lt.mpr ⟨h1,h2⟩)
lemma L15 {ζ : ℂ} (hζ : ‖ζ‖=1) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
  L88 ζ r (-L85 r)∈sphere (0 : ℂ) 1 ∧
   L88 ζ r (L85 r)∈sphere (0 : ℂ) 1:=by
 have h0 : cos (L85 r)=r / 2:=Real.cos_arccos (by linarith) (by linarith)
 constructor
 ·
  rw [mem_sphere,dist_zero_right]
  have hsq:=L61 hζ r (-L85 r)
  rw [cos_neg,h0] at hsq
  nlinarith [norm_nonneg (L88 ζ r (-L85 r))]
 ·
  rw [mem_sphere,dist_zero_right]
  have hsq:=L61 hζ r (L85 r)
  rw [h0] at hsq
  nlinarith [norm_nonneg (L88 ζ r (L85 r))]
lemma L55 {ζ : ℂ} (hζ : ‖ζ‖=1) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
  L88 ζ r '' Ioo (-L85 r) (L85 r)=ball (0 : ℂ) 1∩sphere ζ r:=by
 have hα:=L57 hr0 hr2
 ext z
 simp only [mem_image,mem_inter_iff,mem_sphere,dist_eq_norm]
 constructor
 ·
  rintro ⟨θ,hθ,rfl⟩
  have hθ_pi : θ∈Icc (-Real.pi) Real.pi :=
   ⟨by linarith [hθ.1,hα.2,pi_pos],by linarith [hθ.2,hα.2,pi_pos]⟩
  exact ⟨(L41 hζ hr0 hr2 hθ_pi).mpr hθ,L56 hζ hr0.le θ⟩
 ·
  rintro ⟨hzB,hzr⟩
  have h2 : ζ≠0:=by intro h;rw [h,norm_zero] at hζ;norm_num at hζ
  let u : ℂ:=(ζ - z) / (ζ*(r : ℂ))
  have h0 : ‖u‖=1:=by
   rw [norm_div,norm_mul,hζ,one_mul,norm_real,norm_eq_abs,abs_of_pos hr0,
    norm_sub_rev,hzr,div_self hr0.ne']
  let θ:=Complex.arg u
  have hθ_pi : θ∈Icc (-Real.pi) Real.pi :=
   ⟨(Complex.neg_pi_lt_arg u).le,Complex.arg_le_pi u⟩
  have h1 : L88 ζ r θ=z:=by
   have h4 : exp ((θ : ℂ)*I)=u:=by
    have h:=Complex.norm_mul_exp_arg_mul_I u
    rw [h0,ofReal_one,one_mul] at h
    exact h
   rw [L88,h4]
   have h3 : (r : ℂ)≠0:=ofReal_ne_zero.mpr hr0.ne'
   dsimp [u]
   field_simp [h2,h3]
   ring
  refine ⟨θ,?_,h1⟩
  rw [← L41 hζ hr0 hr2 hθ_pi,h1]
  exact hzB
lemma L17 {a b : ℝ}
  (h : exp ((a : ℂ)*I)=exp ((b : ℂ)*I))
  (hlt : |a - b| < 2*Real.pi) : a=b:=by
 rw [Complex.exp_eq_exp_iff_exists_int] at h
 obtain ⟨k,hk⟩:=h
 have h1 : a - b=(k : ℝ)*(2*Real.pi):=by
  have him:=congrArg Complex.im hk
  simp only [mul_im,add_im,ofReal_re,ofReal_im,
   I_re,I_im,Complex.intCast_re,Complex.intCast_im,
   Complex.re_ofNat,Complex.im_ofNat,mul_re] at him
  linarith
 rw [h1,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hlt
 have hk0 : |(k : ℝ)| < 1:=by nlinarith [pi_pos]
 have h0 : k=0:=Int.abs_lt_one_iff.mp (by exact_mod_cast hk0)
 rw [h0,Int.cast_zero,zero_mul] at h1
 linarith
lemma L70 {ζ : ℂ} (hζ : ‖ζ‖=1) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
  InjOn (L88 ζ r) (Icc (-L85 r) (L85 r)):=by
 have hα:=L57 hr0 hr2
 have h0 : ζ≠0:=by intro h;rw [h,norm_zero] at hζ;norm_num at hζ
 have h3 : (r : ℂ)≠0:=ofReal_ne_zero.mpr hr0.ne'
 intro θ₁ hθ₁ θ₂ hθ₂ heq
 simp only [L88] at heq
 have h1 : exp ((θ₁ : ℂ)*I)=exp ((θ₂ : ℂ)*I):=by
  have h2:=mul_left_cancel₀ h0 heq
  have h4 : (r : ℂ)*exp ((θ₁ : ℂ)*I) =
    (r : ℂ)*exp ((θ₂ : ℂ)*I):=by
   linear_combination -h2
  exact mul_left_cancel₀ h3 h4
 exact L17 h1 (abs_lt.mpr
  ⟨by linarith [hθ₁.1,hθ₂.2,hα.2,pi_pos],by linarith [hθ₁.2,hθ₂.1,hα.2,pi_pos]⟩)
lemma L31 (ζ : ℂ) (r θ : ℝ) :
  HasStrictDerivAt (L88 ζ r)
   (-ζ*(r : ℂ)*I*exp ((θ : ℂ)*I)) θ:=by
 have hc : HasStrictDerivAt (fun z : ℂ => ζ*(1 - (r : ℂ)*exp (z*I)))
   (-ζ*(r : ℂ)*I*exp ((θ : ℂ)*I)) (θ : ℂ):=by
  have h1 : HasStrictDerivAt (fun z : ℂ => z*I) I (θ : ℂ):=by
   simpa using (hasStrictDerivAt_id (θ : ℂ)).mul_const I
  have h2 : HasStrictDerivAt (fun z : ℂ => exp (z*I))
    (exp ((θ : ℂ)*I)*I) (θ : ℂ) :=
   (Complex.hasStrictDerivAt_exp _).comp (θ : ℂ) h1
  have h3:=((hasStrictDerivAt_const (θ : ℂ) (1 : ℂ)).sub (h2.const_mul (r : ℂ))).const_mul ζ
  have heq : ζ*(0 - (r : ℂ)*(exp ((θ : ℂ)*I)*I)) =
    -ζ*(r : ℂ)*I*exp ((θ : ℂ)*I):=by ring
  rwa [heq] at h3
 have h4:=(hc.hasStrictFDerivAt.restrictScalars ℝ).comp θ Complex.ofRealCLM.hasStrictFDerivAt
 have h0 : ((ContinuousLinearMap.toSpanSingleton ℂ
   (-ζ*(r : ℂ)*I*exp ((θ : ℂ)*I))).restrictScalars ℝ).comp
   Complex.ofRealCLM =
   ContinuousLinearMap.toSpanSingleton ℝ
    (-ζ*(r : ℂ)*I*exp ((θ : ℂ)*I)):=by
  ext
  simp
 rw [h0] at h4
 exact h4
lemma L40 {ζ : ℂ} (hζ : ‖ζ‖=1) (w : ℂ) :
  ∃ L : ℂ →L[ℝ] ℂ,HasFDerivAt (L93 ζ) L w∧L.det=w.re:=by
 let u : ℂ:=-ζ*exp ((w.im : ℂ)*I)
 let L : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight Complex.reCLM u) +
  (ContinuousLinearMap.smulRight Complex.imCLM ((w.re : ℂ)*I*u))
 have hre : HasFDerivAt (fun z : ℂ => (z.re : ℂ))
   (Complex.ofRealCLM.comp Complex.reCLM) w :=
  Complex.ofRealCLM.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt
 have him : HasFDerivAt (fun z : ℂ => (z.im : ℂ)*I)
   (((ContinuousLinearMap.mul ℂ ℂ).flip I).restrictScalars ℝ |>.comp
    (Complex.ofRealCLM.comp Complex.imCLM)) w:=by
  have h1:=Complex.ofRealCLM.hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
  exact (((ContinuousLinearMap.mul ℂ ℂ).flip I).restrictScalars ℝ).hasFDerivAt.comp w h1
 have h2 : HasFDerivAt exp
   ((ContinuousLinearMap.toSpanSingleton ℂ (exp ((w.im : ℂ)*I))).restrictScalars ℝ)
   ((w.im : ℂ)*I) :=
  (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
 have h9 : HasFDerivAt (fun z : ℂ => exp ((z.im : ℂ)*I))
   (((ContinuousLinearMap.toSpanSingleton ℂ (exp ((w.im : ℂ)*I))).restrictScalars ℝ).comp
    (((ContinuousLinearMap.mul ℂ ℂ).flip I).restrictScalars ℝ |>.comp
     (Complex.ofRealCLM.comp Complex.imCLM))) w :=
  h2.comp w him
 have h5:=hre.mul h9
 have h6:=(hasFDerivAt_const (1 : ℂ) w).sub h5
 have h4:=h6.const_mul ζ
 have h3 : HasFDerivAt (L93 ζ) L w:=by
  refine h4.congr_fderiv ?_
  ext z
  simp only [L,u,add_apply,ContinuousLinearMap.smulRight_apply,
   smul_apply,sub_apply,zero_apply,ContinuousLinearMap.comp_apply,
   ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.flip_apply,
   ContinuousLinearMap.mul_apply',ContinuousLinearMap.toSpanSingleton_apply,
   Complex.reCLM_apply,Complex.imCLM_apply,Complex.ofRealCLM_apply,
   real_smul,smul_eq_mul]
  ring
 have h8 : L.det=w.re:=by
  change LinearMap.det L.toLinearMap=w.re
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  have h0 : u.re*u.re+u.im*u.im=1:=by
   have hn : ‖u‖=1:=by
    simp only [u,norm_mul,norm_neg,hζ,norm_exp_ofReal_mul_I,mul_one]
   have hsq:=normSq_eq_norm_sq u
   rw [hn,one_pow,normSq_apply] at hsq
   exact hsq
  have hL1 : L 1=u:=by simp [L]
  have hLI : L I=(w.re : ℂ)*I*u:=by simp [L]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 0 0=u.re:=by
   simp [LinearMap.toMatrix_apply,Complex.basisOneI,hL1]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 1 0=u.im:=by
   simp [LinearMap.toMatrix_apply,Complex.basisOneI,hL1]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 0 1=-w.re*u.im:=by
   simp [LinearMap.toMatrix_apply,Complex.basisOneI,hLI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 1 1=w.re*u.re:=by
   simp [LinearMap.toMatrix_apply,Complex.basisOneI,hLI]
  rw [h00,h10,h01,h11]
  have h7 : u.re*(w.re*u.re) - -w.re*u.im*u.im=w.re*(u.re*u.re+u.im*u.im):=by ring
  rw [h7,h0,mul_one]
 exact ⟨L,h3,h8⟩
lemma L82 {ζ : ℂ} (hζ : ‖ζ‖=1) :
  InjOn (L93 ζ) {w : ℂ | 0 < w.re∧w.im∈Ioo (-Real.pi / 2) (Real.pi / 2)}:=by
 have h0 : ζ≠0:=by intro h;rw [h,norm_zero] at hζ;norm_num at hζ
 intro w₁ hw₁ w₂ hw₂ heq
 simp only [L93] at heq
 have h1 : (w₁.re : ℂ)*exp ((w₁.im : ℂ)*I) =
   (w₂.re : ℂ)*exp ((w₂.im : ℂ)*I):=by
  have h2:=mul_left_cancel₀ h0 heq
  linear_combination -h2
 have hre : w₁.re=w₂.re:=by
  have hn:=congrArg norm h1
  simp only [norm_mul,norm_real,norm_eq_abs,abs_of_pos hw₁.1,abs_of_pos hw₂.1,
   norm_exp_ofReal_mul_I,mul_one] at hn
  exact hn
 rw [hre] at h1
 have h3 : exp ((w₁.im : ℂ)*I)=exp ((w₂.im : ℂ)*I) :=
  mul_left_cancel₀ (ofReal_ne_zero.mpr hw₂.1.ne') h1
 have him:=L17 h3 (abs_lt.mpr
  ⟨by linarith [hw₁.2.1,hw₂.2.2,pi_pos],by linarith [hw₁.2.2,hw₂.2.1,pi_pos]⟩)
 exact Complex.ext hre him
lemma L39 {m : ℕ} (a : Fin m→ℝ) :
  (∑ i : Fin m,a i) ^ 2 ≤ (m : ℝ)*∑ i : Fin m,(a i) ^ 2:=by
 have h : 0 ≤ ∑ i : Fin m,∑ j : Fin m,(a i - a j) ^ 2 :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
 have h0 : ∑ i : Fin m,∑ j : Fin m,(a i - a j) ^ 2 =
   2*((m : ℝ)*∑ i : Fin m,(a i) ^ 2 - (∑ i : Fin m,a i) ^ 2):=by
  have h1 : ∀ i j : Fin m,(a i - a j) ^ 2=a i ^ 2 - 2*(a i*a j)+a j ^ 2:=fun i j => by ring
  simp_rw [h1,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  ring
 linarith
lemma L46 {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G)
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  {m : ℕ} (Φ : Fin m→HoloChart X)
  {ζ : ℂ} (hζ : ζ∈sphere (0 : ℂ) 1)
  {ε δ_max : ℝ} (hε : 0 < ε) (hδ_max : 0 < δ_max) :
  let Ω : Fin m→Set ℂ:=fun i => ball (0 : ℂ) 1∩f ⁻¹' (Φ i).halfSource
  let g : Fin m→ℂ→ℂ:=fun i => (Φ i).e ∘ f
  let ρ : ℂ→ℝ:=fun z => ∑ i : Fin m,Set.indicator (Ω i) (fun w => ‖deriv (g i) w‖) z
  ∃ (r L : ℝ),r∈Ioo 0 (min δ_max (1 / 2))∧0 < L∧L < min ε (1 / 4) ∧
   ∫⁻ θ in Ioo (-L85 r) (L85 r),
    ENNReal.ofReal (r*ρ (L88 ζ r θ)) ∂volume ≤ ENNReal.ofReal L:=by
 intro Ω g ρ
 have hp : ‖ζ‖=1:=by simpa [mem_sphere,dist_zero_right] using hζ
 let v1 : Fin m→ℂ→ℝ:=fun i => Set.indicator (Ω i) (fun w => ‖deriv (g i) w‖)
 have hv : ∀ i,IsOpen (Ω i):=fun i =>
  (f.continuousOn_toFun.mono (by rw [hs])).isOpen_inter_preimage isOpen_ball (Φ i).isOpen_halfSource
 have hn : ∀ i,Ω i⊆ball (0 : ℂ) 1∩f ⁻¹' (Φ i).source:=fun i z ⟨hz1,hz2⟩ =>
  ⟨hz1,(Φ i).halfSource_subset_source hz2⟩
 have he : ∀ i,
   DifferentiableOn ℂ (g i) (ball 0 1∩f ⁻¹' (Φ i).source) ∧
   ContinuousOn (deriv (g i)) (ball 0 1∩f ⁻¹' (Φ i).source) ∧
   InjOn (g i) (ball 0 1∩f ⁻¹' (Φ i).source) ∧
   ∀ z∈ball 0 1∩f ⁻¹' (Φ i).source,
    HasStrictDerivAt (g i) (deriv (g i) z) z∧deriv (g i) z≠0:=fun i =>
  (HoloChart.comp_biholo hG f hs ht hf hi (Φ i)).2
 have hl : ∀ i,Measurable (v1 i):=fun i =>
  L0 (hv i)
   (((he i).2.1.mono (hn i)).norm)
 have hx : Measurable ρ:=Finset.measurable_sum _ fun i _ => hl i
 have ha : ∀ z,0 ≤ ρ z:=fun z =>
  Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
 have hQ : ∀ i : Fin m,
   ∫⁻ z in Ω i,ENNReal.ofReal (‖deriv (g i) z‖ ^ 2) ∂μℂ ≤ μℂ (ball (0 : ℂ) (1 / 2)):=by
  intro i
  have hfd : ∀ z∈Ω i,HasFDerivWithinAt (g i)
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (g i) z)).restrictScalars ℝ) (Ω i) z:=by
   intro z hz
   exact (((he i).2.2.2 z (hn i hz)).1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h20:=lintegral_image_eq_lintegral_abs_det_fderiv_mul μℂ (hv i).measurableSet
   hfd ((he i).2.2.1.mono (hn i)) (fun _ => 1)
  simp only [mul_one,setLIntegral_const,one_mul] at h20
  have hO : ∫⁻ z in Ω i,ENNReal.ofReal (‖deriv (g i) z‖ ^ 2) ∂μℂ =
    ∫⁻ z in Ω i,ENNReal.ofReal
      |((ContinuousLinearMap.toSpanSingleton ℂ (deriv (g i) z)).restrictScalars ℝ).det| ∂μℂ:=by
   refine setLIntegral_congr_fun (hv i).measurableSet (fun z _ => ?_)
   rw [L8,abs_of_nonneg (sq_nonneg _)]
  rw [hO,← h20]
  refine measure_mono ?_
  rintro _ ⟨z,⟨_,hz2⟩,rfl⟩
  exact hz2.2
 have h0 : μℂ (ball (0 : ℂ) (1 / 2)) < ⊤:=measure_ball_lt_top
 let M : ℝ:=((m : ℝ)*(m : ℝ)*(μℂ (ball (0 : ℂ) (1 / 2))).toReal)+1
 have hV : 0 < M:=by positivity
 have h8 : ∫⁻ z in ball (0 : ℂ) 1,ENNReal.ofReal (ρ z ^ 2) ∂μℂ ≤ ENNReal.ofReal M:=by
  have hpw : ∀ z,ENNReal.ofReal (ρ z ^ 2) ≤
    ENNReal.ofReal (m : ℝ)*∑ i : Fin m,ENNReal.ofReal (v1 i z ^ 2):=by
   intro z
   calc
       ENNReal.ofReal (ρ z ^ 2)
      ≤ ENNReal.ofReal ((m : ℝ)*∑ i : Fin m,v1 i z ^ 2) :=
        ENNReal.ofReal_le_ofReal (L39 (fun i => v1 i z))
    _=ENNReal.ofReal (m : ℝ)*ENNReal.ofReal (∑ i : Fin m,v1 i z ^ 2) :=
        ENNReal.ofReal_mul (Nat.cast_nonneg m)
    _=ENNReal.ofReal (m : ℝ)*∑ i : Fin m,ENNReal.ofReal (v1 i z ^ 2):=by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  have hS : ∫⁻ z in ball (0 : ℂ) 1,∑ i : Fin m,ENNReal.ofReal (v1 i z ^ 2) ∂μℂ =
    ∑ i : Fin m,∫⁻ z in ball (0 : ℂ) 1,ENNReal.ofReal (v1 i z ^ 2) ∂μℂ :=
   lintegral_finsetSum Finset.univ fun i _ =>
    ENNReal.measurable_ofReal.comp ((hl i).pow_const 2)
  calc
     ∫⁻ z in ball (0 : ℂ) 1,ENNReal.ofReal (ρ z ^ 2) ∂μℂ
    ≤ ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (m : ℝ)*∑ i : Fin m,ENNReal.ofReal (v1 i z ^ 2) ∂μℂ :=
      lintegral_mono hpw
   _=ENNReal.ofReal (m : ℝ) *
        ∫⁻ z in ball (0 : ℂ) 1,∑ i : Fin m,ENNReal.ofReal (v1 i z ^ 2) ∂μℂ :=
      lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
        ENNReal.measurable_ofReal.comp ((hl i).pow_const 2))
   _=ENNReal.ofReal (m : ℝ) *
        ∑ i : Fin m,∫⁻ z in ball (0 : ℂ) 1,ENNReal.ofReal (v1 i z ^ 2) ∂μℂ:=by
      rw [hS]
   _ ≤ ENNReal.ofReal (m : ℝ)*∑ _i : Fin m,μℂ (ball (0 : ℂ) (1 / 2)):=by
      gcongr with i
      have h17 : ∫⁻ z in ball (0 : ℂ) 1,ENNReal.ofReal (v1 i z ^ 2) ∂μℂ =
         ∫⁻ z in Ω i,ENNReal.ofReal (‖deriv (g i) z‖ ^ 2) ∂μℂ:=by
        rw [← lintegral_indicator measurableSet_ball,← lintegral_indicator (hv i).measurableSet]
        congr 1;ext z
        by_cases hz : z∈Ω i
        · simp [Set.indicator,hz,hz.1,v1]
        · by_cases hzb : z∈ball (0 : ℂ) 1 <;> simp [Set.indicator,hz,hzb,v1]
      rw [h17]
      exact hQ i
   _=ENNReal.ofReal ((m : ℝ)*(m : ℝ)*(μℂ (ball (0 : ℂ) (1 / 2))).toReal):=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg m),
        ENNReal.ofReal_toReal h0.ne,ENNReal.ofReal_natCast,mul_assoc]
   _ ≤ ENNReal.ofReal M:=ENNReal.ofReal_le_ofReal (by dsimp [M];linarith)
 let η : ℝ:=min ε (1 / 4)
 have hη : 0 < η:=lt_min hε (by norm_num)
 let δ₀ : ℝ:=min ((min δ_max (1 / 2)) ^ 2 / 4) (Real.exp (-(16*Real.pi*M / η ^ 2) - 1))
 have hB : 0 < δ₀:=lt_min (by positivity) (Real.exp_pos _)
 have hb : δ₀ ≤ (min δ_max (1 / 2)) ^ 2 / 4:=min_le_left _ _
 have h6 : δ₀ ≤ Real.exp (-(16*Real.pi*M / η ^ 2) - 1):=min_le_right _ _
 have hh : δ₀ < 1:=by
  have h1 : (min δ_max (1 / 2)) ^ 2 / 4 ≤ (1 / 2 : ℝ) ^ 2 / 4:=by
   gcongr;exact min_le_right _ _
  linarith
 have h4 : δ₀ < Real.sqrt δ₀:=by
  have hsq : Real.sqrt δ₀ ^ 2=δ₀:=Real.sq_sqrt hB.le
  nlinarith [Real.sqrt_pos.mpr hB]
 have hI : Real.sqrt δ₀ < min δ_max (1 / 2):=by
  have hD : 0 < min δ_max (1 / 2):=lt_min hδ_max (by norm_num)
  have hsq : Real.sqrt δ₀ ^ 2 < (min δ_max (1 / 2)) ^ 2:=by
   rw [Real.sq_sqrt hB.le];nlinarith
  nlinarith [Real.sqrt_nonneg δ₀]
 have hN : 16*Real.pi*M / η ^ 2+1 ≤ Real.log (1 / δ₀):=by
  rw [one_div,Real.log_inv]
  have hle : Real.log δ₀ ≤ -(16*Real.pi*M / η ^ 2) - 1:=by
   calc
       Real.log δ₀ ≤ Real.log (Real.exp (-(16*Real.pi*M / η ^ 2) - 1)) :=
        Real.log_le_log hB h6
    _=-(16*Real.pi*M / η ^ 2) - 1:=Real.log_exp _
  linarith
 have hy : 0 < Real.log (1 / δ₀):=by
  have : 0 < 16*Real.pi*M / η ^ 2:=by positivity
  linarith
 let v0 : Set ℂ :=
  {w : ℂ | w.re∈Ioo δ₀ (Real.sqrt δ₀)∧w.im∈Ioo (-Real.pi / 2) (Real.pi / 2) ∧
   L93 ζ w∈ball (0 : ℂ) 1}
 have h7 : IsOpen v0:=by
  have h1 : IsOpen {w : ℂ | w.re∈Ioo δ₀ (Real.sqrt δ₀)} :=
   isOpen_Ioo.preimage Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.im∈Ioo (-Real.pi / 2) (Real.pi / 2)} :=
   isOpen_Ioo.preimage Complex.continuous_im
  have h3 : IsOpen {w : ℂ | L93 ζ w∈ball (0 : ℂ) 1} :=
   isOpen_ball.preimage (by unfold L93;fun_prop)
  exact h1.inter (h2.inter h3)
 have hk :
   ∫⁻ r in Ioo δ₀ (Real.sqrt δ₀),
    ∫⁻ θ in Ioo (-L85 r) (L85 r),
      ENNReal.ofReal (r*ρ (L88 ζ r θ) ^ 2) ∂volume ∂volume ≤ ENNReal.ofReal M:=by
  have h14 :
    ∫⁻ r in Ioo δ₀ (Real.sqrt δ₀),
      ∫⁻ θ in Ioo (-L85 r) (L85 r),
        ENNReal.ofReal (r*ρ (L88 ζ r θ) ^ 2) ∂volume ∂volume =
    ∫⁻ w in v0,ENNReal.ofReal (w.re*ρ (L93 ζ w) ^ 2) ∂μℂ:=by
   rw [← lintegral_indicator h7.measurableSet]
   have hj : Measurable (v0.indicator (fun w : ℂ => ENNReal.ofReal (w.re*ρ (L93 ζ w) ^ 2))):=by
    apply Measurable.indicator _ h7.measurableSet
    refine ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.mul ?_)
    exact (hx.comp (by unfold L93;fun_prop : Continuous (L93 ζ)).measurable).pow_const 2
   rw [L87 hj,← lintegral_indicator measurableSet_Ioo]
   congr 1;ext r
   by_cases hr : r∈Ioo δ₀ (Real.sqrt δ₀)
   ·
    rw [Set.indicator_of_mem hr,← lintegral_indicator measurableSet_Ioo]
    have hr0 : 0 < r:=lt_trans hB hr.1
    have hr2 : r < 2:=by
      have : min δ_max (1 / 2) ≤ 1 / 2:=min_le_right _ _
      linarith [hr.2,hI]
    have hα:=L57 hr0 hr2
    congr 1;ext θ
    have hH : (⟨r,θ⟩ : ℂ)∈v0↔θ∈Ioo (-L85 r) (L85 r):=by
      simp only [v0,mem_ofPred_eq,hr,true_and]
      constructor
      ·
        rintro ⟨hθ_half,hball⟩
        have hθ_pi : θ∈Icc (-Real.pi) Real.pi :=
         ⟨by linarith [hθ_half.1,pi_pos],by linarith [hθ_half.2,pi_pos]⟩
        exact (L41 hp hr0 hr2 hθ_pi).mp hball
      ·
        intro hθ_α
        have hθ_half : θ∈Ioo (-Real.pi / 2) (Real.pi / 2) :=
         ⟨by linarith [hθ_α.1,hα.2],by linarith [hθ_α.2,hα.2]⟩
        have hθ_pi : θ∈Icc (-Real.pi) Real.pi :=
         ⟨by linarith [hθ_half.1,pi_pos],by linarith [hθ_half.2,pi_pos]⟩
        exact ⟨hθ_half,(L41 hp hr0 hr2 hθ_pi).mpr hθ_α⟩
    by_cases hθ : θ∈Ioo (-L85 r) (L85 r)
    ·
      rw [Set.indicator_of_mem hθ,Set.indicator_of_mem (hH.mpr hθ)]
      rfl
    · rw [Set.indicator_of_notMem hθ,Set.indicator_of_notMem (mt hH.mp hθ)]
   ·
    rw [Set.indicator_of_notMem hr]
    symm
    have hL : Continuous (fun θ : ℝ => (⟨r,θ⟩ : ℂ)):=by
      have heq : (fun θ : ℝ => (⟨r,θ⟩ : ℂ))=fun θ => Complex.equivRealProdCLM.symm (r,θ):=by
        funext θ;apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
      rw [heq]
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    refine (lintegral_eq_zero_iff (hj.comp hL.measurable)).mpr
      (Filter.Eventually.of_forall fun θ => ?_)
    have h19 : (⟨r,θ⟩ : ℂ) ∉ v0:=fun h => hr h.1
    simp [Set.indicator_of_notMem h19]
  rw [h14]
  choose L hL_fd hL_det using fun w : ℂ => L40 hp w
  have h9 : v0⊆{w : ℂ | 0 < w.re∧w.im∈Ioo (-Real.pi / 2) (Real.pi / 2)} :=
   fun w hw => ⟨lt_trans hB hw.1.1,hw.2.1⟩
  have hJ : InjOn (L93 ζ) v0:=(L82 hp).mono h9
  have hch:=lintegral_image_eq_lintegral_abs_det_fderiv_mul μℂ h7.measurableSet
   (fun w _ => (hL_fd w).hasFDerivWithinAt) hJ (fun z => ENNReal.ofReal (ρ z ^ 2))
  have hP : ∫⁻ w in v0,ENNReal.ofReal (w.re*ρ (L93 ζ w) ^ 2) ∂μℂ =
    ∫⁻ w in v0,ENNReal.ofReal |(L w).det| * ENNReal.ofReal (ρ (L93 ζ w) ^ 2) ∂μℂ:=by
   refine setLIntegral_congr_fun h7.measurableSet (fun w hw => ?_)
   have hwr : 0 < w.re:=lt_trans hB hw.1.1
   rw [hL_det w,abs_of_pos hwr,ENNReal.ofReal_mul hwr.le]
  rw [hP,← hch]
  have hA : L93 ζ '' v0⊆ball (0 : ℂ) 1:=by
   rintro _ ⟨w,hw,rfl⟩;exact hw.2.2
  exact (lintegral_mono_set hA).trans h8
 let C : ℝ:=4*M / Real.log (1 / δ₀)
 have hY : 0 < C:=by positivity
 have hg : ∃ r∈Ioo δ₀ (Real.sqrt δ₀),
   ∫⁻ θ in Ioo (-L85 r) (L85 r),
    ENNReal.ofReal (r*ρ (L88 ζ r θ) ^ 2) ∂volume < ENNReal.ofReal (C / r):=by
  by_contra hall
  push Not at hall
  have hge : ∫⁻ r in Ioo δ₀ (Real.sqrt δ₀),ENNReal.ofReal (C / r) ∂volume ≤
    ∫⁻ r in Ioo δ₀ (Real.sqrt δ₀),
      ∫⁻ θ in Ioo (-L85 r) (L85 r),
        ENNReal.ofReal (r*ρ (L88 ζ r θ) ^ 2) ∂volume ∂volume :=
   setLIntegral_mono' measurableSet_Ioo hall
  have hE : ∫⁻ r in Ioo δ₀ (Real.sqrt δ₀),ENNReal.ofReal (C / r) ∂volume =
    ENNReal.ofReal (2*M):=by
   have ho : ContinuousOn (fun r : ℝ => C / r) (Icc δ₀ (Real.sqrt δ₀)) :=
    continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le hB hr.1).ne')
   have hK : IntegrableOn (fun r : ℝ => C / r) (Ioc δ₀ (Real.sqrt δ₀)) volume :=
    ho.integrableOn_Icc.mono_set Ioc_subset_Icc_self
   have hR : 0 ≤ᵐ[volume.restrict (Ioc δ₀ (Real.sqrt δ₀))] (fun r : ℝ => C / r):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact div_nonneg hY.le (lt_trans hB hr.1).le
   have hU : volume.restrict (Ioo δ₀ (Real.sqrt δ₀))=volume.restrict (Ioc δ₀ (Real.sqrt δ₀)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
   rw [hU,← ofReal_integral_eq_lintegral_ofReal hK hR,
   ←intervalIntegral.integral_of_le h4.le]
   have h15 : ∫ r in δ₀..Real.sqrt δ₀,C / r=2*M:=by
    have h1 : ∫ r in δ₀..Real.sqrt δ₀,C / r=C*∫ r in δ₀..Real.sqrt δ₀,r⁻¹:=by
      simp_rw [div_eq_mul_inv]
      exact intervalIntegral.integral_const_mul C _
    rw [h1,integral_inv_of_pos hB (Real.sqrt_pos.mpr hB)]
    have hZ : Real.sqrt δ₀ / δ₀=(1 / δ₀) ^ ((1 : ℝ) / 2):=by
      rw [one_div,Real.inv_rpow hB.le,← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt δ₀*Real.sqrt δ₀=δ₀:=Real.mul_self_sqrt hB.le
      field_simp [hB.ne',(Real.sqrt_pos.mpr hB).ne']
      linarith
    rw [hZ,Real.log_rpow (by positivity)]
    dsimp [C]
    field_simp [hy.ne']
    ring
   rw [h15]
  have hT : ENNReal.ofReal (2*M) ≤ ENNReal.ofReal M :=
   hE ▸ hge.trans hk
  have h2M : 2*M ≤ M:=(ENNReal.ofReal_le_ofReal_iff hV.le).mp hT
  linarith
 obtain ⟨r,hr_Ioo,hr_bound⟩:=hg
 have hr0 : 0 < r:=lt_trans hB hr_Ioo.1
 have hc : r < min δ_max (1 / 2):=lt_trans hr_Ioo.2 hI
 have hr2 : r < 2:=by
  have : min δ_max (1 / 2) ≤ 1 / 2:=min_le_right _ _
  linarith
 have hα:=L57 hr0 hr2
 let L : ℝ:=Real.sqrt (Real.pi*C)
 have hX : 0 < L:=Real.sqrt_pos.mpr (mul_pos pi_pos hY)
 have hF : L < η:=by
  have hsq : Real.pi*C < η ^ 2:=by
   dsimp [C]
   have h1 : 4*Real.pi*M < η ^ 2*Real.log (1 / δ₀):=by
    have h2 : 16*Real.pi*M / η ^ 2 < Real.log (1 / δ₀):=by linarith
    have h3:=(div_lt_iff₀ (sq_pos_of_pos hη)).mp h2
    nlinarith [pi_pos,hV]
   rw [show Real.pi*(4*M / Real.log (1 / δ₀))=(4*Real.pi*M) / Real.log (1 / δ₀) by ring]
   exact (div_lt_iff₀ hy).mpr (by linarith)
  have h21 : L ^ 2=Real.pi*C:=Real.sq_sqrt (mul_pos pi_pos hY).le
  nlinarith
 have hd : Continuous (L88 ζ r):=by unfold L88;fun_prop
 have hM : Measurable (fun θ : ℝ => ENNReal.ofReal (r*ρ (L88 ζ r θ) ^ 2)) :=
  ENNReal.measurable_ofReal.comp
   (measurable_const.mul ((hx.comp hd.measurable).pow_const 2))
 have hC : Measurable (fun θ : ℝ => ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2)) :=
  ENNReal.measurable_ofReal.comp
   ((measurable_const.mul (hx.comp hd.measurable)).pow_const 2)
 have hm :
   ∫⁻ θ in Ioo (-L85 r) (L85 r),
    ENNReal.ofReal (r*ρ (L88 ζ r θ)) ∂volume ≤ ENNReal.ofReal L:=by
  let t : ℝ:=Real.sqrt (C / Real.pi)
  have hW : 0 < t:=Real.sqrt_pos.mpr (div_pos hY pi_pos)
  have h5 :
    ∫⁻ θ in Ioo (-L85 r) (L85 r),
      ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2) ∂volume ≤ ENNReal.ofReal C:=by
   have h18 : ENNReal.ofReal r *
      ∫⁻ θ in Ioo (-L85 r) (L85 r),
        ENNReal.ofReal (r*ρ (L88 ζ r θ) ^ 2) ∂volume =
      ∫⁻ θ in Ioo (-L85 r) (L85 r),
        ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2) ∂volume:=by
    rw [← lintegral_const_mul (ENNReal.ofReal r) hM]
    congr 1;ext θ
    rw [← ENNReal.ofReal_mul hr0.le];congr 1;ring
   rw [← h18]
   calc
       ENNReal.ofReal r *
         ∫⁻ θ in Ioo (-L85 r) (L85 r),
          ENNReal.ofReal (r*ρ (L88 ζ r θ) ^ 2) ∂volume
      ≤ ENNReal.ofReal r*ENNReal.ofReal (C / r) :=
        mul_le_mul_of_nonneg_left hr_bound.le (by positivity)
    _=ENNReal.ofReal (r*(C / r)):=(ENNReal.ofReal_mul hr0.le).symm
    _=ENNReal.ofReal C:=by rw [mul_div_cancel₀ _ hr0.ne']
  have h10 : ∀ θ,ENNReal.ofReal (r*ρ (L88 ζ r θ)) ≤
    ENNReal.ofReal (t / 2) +
      ENNReal.ofReal (1 / (2*t))*ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2):=by
   intro θ
   have hu : 0 ≤ r*ρ (L88 ζ r θ):=mul_nonneg hr0.le (ha _)
   have h13 : r*ρ (L88 ζ r θ) ≤
      t / 2+(1 / (2*t))*(r*ρ (L88 ζ r θ)) ^ 2:=by
    have hsq : 0 ≤ (r*ρ (L88 ζ r θ) - t) ^ 2:=sq_nonneg _
    have h2t : 0 < 2*t:=by positivity
    field_simp [hW.ne']
    nlinarith
   calc
       ENNReal.ofReal (r*ρ (L88 ζ r θ))
      ≤ ENNReal.ofReal (t / 2+(1 / (2*t))*(r*ρ (L88 ζ r θ)) ^ 2) :=
        ENNReal.ofReal_le_ofReal h13
    _=ENNReal.ofReal (t / 2) +
         ENNReal.ofReal ((1 / (2*t))*(r*ρ (L88 ζ r θ)) ^ 2) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _=ENNReal.ofReal (t / 2) +
         ENNReal.ofReal (1 / (2*t))*ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2):=by
        rw [ENNReal.ofReal_mul (by positivity)]
  have hq : volume (Ioo (-L85 r) (L85 r)) ≤ ENNReal.ofReal Real.pi:=by
   rw [Real.volume_Ioo]
   exact ENNReal.ofReal_le_ofReal (by linarith [hα.2])
  calc
     ∫⁻ θ in Ioo (-L85 r) (L85 r),
        ENNReal.ofReal (r*ρ (L88 ζ r θ)) ∂volume
    ≤ ∫⁻ θ in Ioo (-L85 r) (L85 r),
        (ENNReal.ofReal (t / 2) +
         ENNReal.ofReal (1 / (2*t))*ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2)) ∂volume :=
      lintegral_mono h10
   _=∫⁻ _ in Ioo (-L85 r) (L85 r),ENNReal.ofReal (t / 2) ∂volume +
        ∫⁻ θ in Ioo (-L85 r) (L85 r),
         ENNReal.ofReal (1 / (2*t))*ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2) ∂volume :=
      lintegral_add_left measurable_const _
   _=ENNReal.ofReal (t / 2)*volume (Ioo (-L85 r) (L85 r)) +
        ENNReal.ofReal (1 / (2*t)) *
         ∫⁻ θ in Ioo (-L85 r) (L85 r),
          ENNReal.ofReal ((r*ρ (L88 ζ r θ)) ^ 2) ∂volume:=by
      rw [setLIntegral_const,lintegral_const_mul _ hC]
   _ ≤ ENNReal.ofReal (t / 2)*ENNReal.ofReal Real.pi +
        ENNReal.ofReal (1 / (2*t))*ENNReal.ofReal C:=by gcongr
   _=ENNReal.ofReal (t / 2*Real.pi+(1 / (2*t))*C):=by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
       ←ENNReal.ofReal_add (by positivity) (by positivity)]
   _=ENNReal.ofReal L:=by
      congr 1
      have h16 : t*t=C / Real.pi:=Real.mul_self_sqrt (div_nonneg hY.le pi_pos.le)
      have h12 : t*Real.pi=L:=by
        have h1 : (t*Real.pi) ^ 2=L ^ 2:=by
         rw [Real.sq_sqrt (mul_pos pi_pos hY).le]
         calc
           (t*Real.pi) ^ 2=(t*t)*Real.pi ^ 2:=by ring
          _=(C / Real.pi)*Real.pi ^ 2:=by rw [h16]
          _=Real.pi*C:=by field_simp [pi_pos.ne']
        nlinarith [mul_pos hW pi_pos,hX]
      have h2 : (1 / (2*t))*C=t*Real.pi / 2:=by
        have h11 : C=t*Real.pi*t:=by
         calc
           C=(C / Real.pi)*Real.pi:=by field_simp [pi_pos.ne']
          _=(t*t)*Real.pi:=by rw [h16]
          _=t*Real.pi*t:=by ring
        rw [h11];field_simp [hW.ne']
      linarith
 exact ⟨r,L,⟨hr0,hc⟩,hX,hF,hm⟩
theorem L51 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G)
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  {m : ℕ} (Φ : Fin m→HoloChart X) (hcov : (⋃ i,(Φ i).quarterSource)=univ)
  {ζ : ℂ} (hζ : ζ∈sphere (0 : ℂ) 1)
  {ε δ_max : ℝ} (hε : 0 < ε) (hδ_max : 0 < δ_max) :
  ∃ (r : ℝ) (_ : r∈Ioo 0 (min δ_max (1 / 2))) (i : Fin m)
   (β : ℝ→ℂ) (a_r b_r : X),
   a_r∈frontier G∩(Φ i).halfSource ∧
   b_r∈frontier G∩(Φ i).halfSource ∧
   (∀ θ∈Ioo (-L85 r) (L85 r),
     f (L88 ζ r θ)∈(Φ i).halfSource ∧
     β θ=(Φ i).e (f (L88 ζ r θ))) ∧
   β (-L85 r)=(Φ i).e a_r ∧
   β (L85 r)=(Φ i).e b_r ∧
   ContinuousOn β (Icc (-L85 r) (L85 r)) ∧
   InjOn β (Ioo (-L85 r) (L85 r)) ∧
   (∀ θ∈Ioo (-L85 r) (L85 r),
     β θ∈ball (0 : ℂ) (1 / 2)∧(Φ i).e.symm (β θ)∈G) ∧
   (∀ θ∈Icc (-L85 r) (L85 r),
     ‖β θ - (Φ i).e a_r‖ < min ε (1 / 4)∧‖β θ‖ < 1 / 2) ∧
   (∃ v : ℂ,v≠0∧HasStrictDerivAt β v 0):=by
 have hζ_norm : ‖ζ‖=1:=by simpa [mem_sphere,dist_zero_right] using hζ
 obtain ⟨r,L,hr_mem,hL_pos,hL_lt_η,hL1_bound⟩ :=
  L46 hG f hs ht hf hi Φ hζ hε hδ_max
 have hr0 : 0 < r:=hr_mem.1
 have hr2 : r < 2:=lt_of_lt_of_le hr_mem.2 (le_trans (min_le_right _ _) (by norm_num))
 have hα:=L57 hr0 hr2
 let Ω : Fin m→Set ℂ:=fun j => ball (0 : ℂ) 1∩f ⁻¹' (Φ j).halfSource
 let g : Fin m→ℂ→ℂ:=fun j => (Φ j).e ∘ f
 let v0 : Fin m→ℂ→ℝ:=fun j => Set.indicator (Ω j) (fun w => ‖deriv (g j) w‖)
 let ρ : ℂ→ℝ:=fun z => ∑ j : Fin m,v0 j z
 let α:=L85 r
 let γ : ℝ→ℂ:=L88 ζ r
 have hd : (0 : ℝ)∈Ioo (-α) α:=⟨neg_lt_zero.mpr hα.1,hα.1⟩
 have hA : ∀ θ∈Ioo (-α) α,γ θ∈ball (0 : ℂ) 1:=fun θ hθ =>
  (L41 hζ_norm hr0 hr2
   ⟨by linarith [hθ.1,hα.2,pi_pos],by linarith [hθ.2,hα.2,pi_pos]⟩).mpr hθ
 have hx : Continuous γ:=by unfold γ L88;fun_prop
 have h15 : f (γ 0)∈⋃ j,(Φ j).quarterSource:=by rw [hcov];trivial
 obtain ⟨i,hi_q⟩:=mem_iUnion.mp h15
 have hgi:=HoloChart.comp_biholo hG f hs ht hf hi (Φ i)
 let spd : ℝ→ℝ:=fun θ =>
  ‖deriv (g i) (γ θ)*(-ζ*(r : ℂ)*I*exp ((θ : ℂ)*I))‖
 have h42 : ∀ a b : ℝ,-α < a→a ≤ b→b < α →
   (∀ θ∈Icc a b,f (γ θ)∈(Φ i).halfSource) →
   ‖g i (γ b) - g i (γ a)‖ ≤ ∫ θ in a..b,spd θ∧∫ θ in a..b,spd θ ≤ L:=by
  intro a b ha hab hb hsub
  have hl : ∀ θ∈uIcc a b,
     HasDerivAt (fun t => g i (γ t))
       (deriv (g i) (γ θ)*(-ζ*(r : ℂ)*I*exp ((θ : ℂ)*I))) θ:=by
   intro θ hθ
   rw [uIcc_of_le hab] at hθ
   have hθ_Ioo : θ∈Ioo (-α) α:=⟨lt_of_lt_of_le ha hθ.1,lt_of_le_of_lt hθ.2 hb⟩
   have hmemU : γ θ∈ball 0 1∩f ⁻¹' (Φ i).source :=
     ⟨hA θ hθ_Ioo,(Φ i).halfSource_subset_source (hsub θ hθ)⟩
   exact ((hgi.2.2.2.2 (γ θ) hmemU).1.hasDerivAt).comp θ (L31 ζ r θ).hasDerivAt
  have hR : ContinuousOn
     (fun θ => deriv (g i) (γ θ)*(-ζ*(r : ℂ)*I*exp ((θ : ℂ)*I)))
     (Icc a b):=by
   have h1 : ContinuousOn (fun θ => deriv (g i) (γ θ)) (Icc a b) :=
     hgi.2.2.1.comp hx.continuousOn fun θ hθ =>
       ⟨hA θ ⟨lt_of_lt_of_le ha hθ.1,lt_of_le_of_lt hθ.2 hb⟩,
         (Φ i).halfSource_subset_source (hsub θ hθ)⟩
   exact h1.mul (by fun_prop)
  have hT:=intervalIntegral.integral_eq_sub_of_hasDerivAt hl
   (hR.intervalIntegrable_of_Icc hab)
  have hH : ‖g i (γ b) - g i (γ a)‖ ≤ ∫ θ in a..b,spd θ:=by
   rw [← hT];exact intervalIntegral.norm_integral_le_integral_norm hab
  refine ⟨hH,?_⟩
  have h14 : ∀ θ∈Ioc a b,spd θ ≤ r*ρ (γ θ):=by
   intro θ hθ
   have hC : spd θ=r*‖deriv (g i) (γ θ)‖:=by
     dsimp [spd]
     rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,hζ_norm,one_mul,
       norm_real,norm_eq_abs,abs_of_pos hr0,Complex.norm_I,mul_one,
       norm_exp_ofReal_mul_I,mul_one,mul_comm]
   rw [hC]
   have hθ_Ioo : θ∈Ioo (-α) α:=⟨lt_trans ha hθ.1,lt_of_le_of_lt hθ.2 hb⟩
   have h17 : γ θ∈Ω i:=⟨hA θ hθ_Ioo,hsub θ ⟨hθ.1.le,hθ.2⟩⟩
   have h32 : ‖deriv (g i) (γ θ)‖ ≤ ρ (γ θ):=by
     have h1 : ‖deriv (g i) (γ θ)‖=v0 i (γ θ):=by simp [v0,h17]
     rw [h1]
     exact Finset.single_le_sum (f:=fun j => v0 j (γ θ))
       (fun j _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) (Finset.mem_univ i)
   exact mul_le_mul_of_nonneg_left h32 hr0.le
  have hS : ENNReal.ofReal (∫ θ in a..b,spd θ) ≤ ENNReal.ofReal L:=by
   rw [intervalIntegral.integral_of_le hab,
     ofReal_integral_eq_lintegral_ofReal (hR.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
       (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
   calc
        ∫⁻ θ in Ioc a b,ENNReal.ofReal (spd θ) ∂volume
       ≤ ∫⁻ θ in Ioc a b,ENNReal.ofReal (r*ρ (γ θ)) ∂volume :=
         setLIntegral_mono' measurableSet_Ioc fun θ hθ => ENNReal.ofReal_le_ofReal (h14 θ hθ)
     _ ≤ ∫⁻ θ in Ioo (-α) α,ENNReal.ofReal (r*ρ (γ θ)) ∂volume :=
         lintegral_mono_set fun θ hθ => ⟨lt_trans ha hθ.1,lt_of_le_of_lt hθ.2 hb⟩
     _ ≤ ENNReal.ofReal L:=hL1_bound
  exact (ENNReal.ofReal_le_ofReal_iff hL_pos.le).mp hS
 let w₀ : ℂ:=g i (γ 0)
 have hO : ‖w₀‖ < 1 / 4:=by
  have:=hi_q.2;rwa [mem_preimage,mem_ball,dist_zero_right] at this
 have hcb_sub : closedBall w₀ L⊆ball (0 : ℂ) (1 / 2):=by
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  rw [mem_ball,dist_zero_right]
  have h41 : L < 1 / 4:=lt_of_lt_of_le hL_lt_η (min_le_right _ _)
  calc
      ‖w‖=‖(w - w₀)+w₀‖:=by ring_nf
   _ ≤ ‖w - w₀‖+‖w₀‖:=norm_add_le _ _
   _ < 1 / 2:=by linarith
 let K_i : Set X:=(Φ i).e.symm '' closedBall w₀ L
 have hP : K_i⊆(Φ i).halfSource:=by
  rintro _ ⟨w,hw,rfl⟩;exact (Φ i).symm_mem_halfSource (hcb_sub hw)
 have hk : IsClosed K_i:=by
  have hK : ContinuousOn (Φ i).e.symm (closedBall w₀ L) :=
   (Φ i).e.continuousOn_invFun.mono fun w hw => by
     rw [(Φ i).target_eq]
     have:=hcb_sub hw
     rw [mem_ball,dist_zero_right] at this ⊢;linarith
  exact ((isCompact_closedBall w₀ L).image_of_continuousOn hK).isClosed
 let J₀ : Set ℝ :=
  {θ : ℝ | θ∈Ioo (-α) α∧∀ t∈Icc (min 0 θ) (max 0 θ),f (γ t)∈(Φ i).halfSource}
 have h7 : ∀ θ∈J₀,f (γ θ)∈K_i:=by
  intro θ hθ
  have h23 : -α < min 0 θ:=lt_min (neg_lt_zero.mpr hα.1) hθ.1.1
  have h33 : max 0 θ < α:=max_lt hα.1 hθ.1.2
  have hle:=h42 (min 0 θ) (max 0 θ) h23 min_le_max h33 hθ.2
  have hdist : ‖g i (γ θ) - w₀‖ ≤ L:=by
   rcases le_total 0 θ with h0θ | hθ0
   · rw [min_eq_left h0θ,max_eq_right h0θ] at hle;exact hle.1.trans hle.2
   · rw [min_eq_right hθ0,max_eq_left hθ0] at hle;rw [norm_sub_rev];exact hle.1.trans hle.2
  refine ⟨g i (γ θ),by rwa [mem_closedBall,dist_eq_norm],?_⟩
  exact (Φ i).left_inv ((Φ i).halfSource_subset_source (hθ.2 θ ⟨min_le_right _ _,le_max_right _ _⟩))
 have hj : IsOpen J₀:=by
  rw [Metric.isOpen_iff]
  intro θ hθ
  have ho : ContinuousOn (fun t => f (γ t)) (Ioo (-α) α) :=
   (f.continuousOn_toFun.mono (by rw [hs])).comp hx.continuousOn fun t ht => hA t ht
  have hp : IsOpen ((Ioo (-α) α)∩(fun t => f (γ t)) ⁻¹' (Φ i).halfSource) :=
   ho.isOpen_inter_preimage isOpen_Ioo (Φ i).isOpen_halfSource
  obtain ⟨δ',hδ',hδ'_sub⟩:=Metric.isOpen_iff.mp hp θ
   ⟨hθ.1,hθ.2 θ ⟨min_le_right _ _,le_max_right _ _⟩⟩
  refine ⟨δ',hδ',fun θ' hθ' => ?_⟩
  have hz:=hδ'_sub hθ'
  refine ⟨hz.1,fun t ht => ?_⟩
  by_cases htin : t∈Icc (min 0 θ) (max 0 θ)
  · exact hθ.2 t htin
  ·
   have hY : dist t θ < δ':=by
     rw [dist_eq,abs_lt]
     rw [Metric.mem_ball,dist_eq,abs_lt] at hθ'
     simp only [mem_Icc,not_and_or,not_le] at htin
     rcases htin with hlt | hgt
     ·
       have h1:=lt_min_iff.mp hlt
       have h25 : θ' ≤ t:=by
         have:=ht.1;rcases min_choice (0 : ℝ) θ' with hm | hm <;> rw [hm] at this <;> linarith
       exact ⟨by linarith,by linarith⟩
     ·
       have h1:=max_lt_iff.mp hgt
       have h20 : t ≤ θ':=by
         have:=ht.2;rcases max_choice (0 : ℝ) θ' with hm | hm <;> rw [hm] at this <;> linarith
       exact ⟨by linarith,by linarith⟩
   exact (hδ'_sub (Metric.mem_ball.mpr hY)).2
 have h0 : closure J₀∩Ioo (-α) α⊆J₀:=by
  intro θ ⟨hθ_cl,hθ_Ioo⟩
  have hN : ∀ t,min 0 θ < t→t < max 0 θ→t∈J₀:=by
   intro t ht1 ht2
   by_cases h0θ : 0 ≤ θ
   ·
     rw [min_eq_left h0θ] at ht1;rw [max_eq_right h0θ] at ht2
     obtain ⟨θ',hθ'J,hθ'_gt⟩:=Metric.mem_closure_iff.mp hθ_cl (θ - t) (sub_pos.mpr ht2)
     have h34 : t < θ':=by
       rw [dist_eq] at hθ'_gt;linarith [(abs_lt.mp hθ'_gt).2]
     refine ⟨⟨by linarith [hα.1],lt_trans ht2 hθ_Ioo.2⟩,fun s hs => ?_⟩
     rw [min_eq_left ht1.le,max_eq_right ht1.le] at hs
     have hθ'0 : 0 ≤ θ':=by linarith
     exact hθ'J.2 s ⟨by rw [min_eq_left hθ'0];exact hs.1,by rw [max_eq_right hθ'0];linarith [hs.2]⟩
   ·
     push Not at h0θ
     rw [min_eq_right h0θ.le] at ht1;rw [max_eq_left h0θ.le] at ht2
     obtain ⟨θ',hθ'J,hθ'_lt⟩:=Metric.mem_closure_iff.mp hθ_cl (t - θ) (sub_pos.mpr ht1)
     have h29 : θ' < t:=by
       rw [dist_eq] at hθ'_lt;linarith [(abs_lt.mp hθ'_lt).1]
     refine ⟨⟨lt_trans hθ_Ioo.1 ht1,by linarith [hα.1]⟩,fun s hs => ?_⟩
     rw [min_eq_right ht2.le,max_eq_left ht2.le] at hs
     have hθ'0 : θ' ≤ 0:=by linarith
     exact hθ'J.2 s ⟨by rw [min_eq_right hθ'0];linarith [hs.1],by rw [max_eq_left hθ'0];exact hs.2⟩
  have hr : f (γ θ)∈K_i:=by
   have h5 : ContinuousAt (fun t => f (γ t)) θ :=
     ((f.continuousOn_toFun.mono (by rw [hs])).comp hx.continuousOn
       fun t ht => hA t ht).continuousAt (isOpen_Ioo.mem_nhds hθ_Ioo)
   have hL : f (γ θ)∈closure K_i:=by
     rw [_root_.mem_closure_iff]
     intro U hU hmemU
     obtain ⟨δ',hδ',hδ'_sub⟩:=Metric.mem_nhds_iff.mp (h5.preimage_mem_nhds (hU.mem_nhds hmemU))
     obtain ⟨θ',hθ'J,hdist⟩:=Metric.mem_closure_iff.mp hθ_cl δ' hδ'
     exact ⟨f (γ θ'),hδ'_sub (by rw [Metric.mem_ball,dist_comm];exact hdist),h7 θ' hθ'J⟩
   rwa [hk.closure_eq] at hL
  refine ⟨hθ_Ioo,fun t ht => ?_⟩
  by_cases ht0 : t=0
  · rw [ht0];exact (Φ i).quarterSource_subset_halfSource hi_q
  ·
   by_cases htθ : t=θ
   · rw [htθ];exact hP hr
   ·
     have h37 : min 0 θ < t:=lt_of_le_of_ne ht.1 (by
       intro heq;rcases min_choice 0 θ with hm | hm <;> rw [hm] at heq
       · exact ht0 heq.symm
       · exact htθ heq.symm)
     have h36 : t < max 0 θ:=lt_of_le_of_ne ht.2 (by
       intro heq;rcases max_choice 0 θ with hm | hm <;> rw [hm] at heq
       · exact ht0 heq
       · exact htθ heq)
     exact (hN t h37 h36).2 t ⟨min_le_right _ _,le_max_right _ _⟩
 have hq : ∀ θ∈Ioo (-α) α,f (γ θ)∈(Φ i).halfSource:=by
  have hh : (0 : ℝ)∈J₀:=⟨hd,fun t ht => by
   have ht0 : t=0:=by simp at ht;linarith
   rw [ht0];exact (Φ i).quarterSource_subset_halfSource hi_q⟩
  have hy : J₀=Ioo (-α) α:=by
   have h26:=isPreconnected_Ioo (a:=-α) (b:=α)
   have hF : Ioo (-α) α⊆J₀:=by
     by_contra hnot
     obtain ⟨θ,hθ_Ioo,hθ_notJ⟩:=not_subset.mp hnot
     have h8 : IsOpen (Ioo (-α) α \ J₀):=by
       have heq : Ioo (-α) α \ J₀=Ioo (-α) α∩(closure J₀)ᶜ:=by
         ext t;simp only [Set.mem_sdiff,mem_inter_iff,mem_compl_iff]
         constructor
         · rintro ⟨ht1,ht2⟩;exact ⟨ht1,fun hcl => ht2 (h0 ⟨hcl,ht1⟩)⟩
         · rintro ⟨ht1,ht2⟩;exact ⟨ht1,fun hJ => ht2 (subset_closure hJ)⟩
       rw [heq];exact isOpen_Ioo.inter isClosed_closure.isOpen_compl
     obtain ⟨t,_,ht1,_,ht2⟩:=h26 J₀ (Ioo (-α) α \ J₀) hj h8
       (fun t ht => by by_cases h : t∈J₀ <;> [exact Or.inl h;exact Or.inr ⟨ht,h⟩])
       ⟨0,hd,hh⟩ ⟨θ,hθ_Ioo,hθ_Ioo,hθ_notJ⟩
     exact ht2 ht1
   exact Subset.antisymm (fun _ h => h.1) hF
  intro θ hθ
  exact (hy.symm ▸ hθ : θ∈J₀).2 θ ⟨min_le_right _ _,le_max_right _ _⟩
 have hftc_all : ∀ a b : ℝ,-α < a→a ≤ b→b < α →
   ‖g i (γ b) - g i (γ a)‖ ≤ ∫ θ in a..b,spd θ∧∫ θ in a..b,spd θ ≤ L :=
  fun a b ha hab hb =>
   h42 a b ha hab hb fun θ hθ => hq θ ⟨lt_of_lt_of_le ha hθ.1,lt_of_le_of_lt hθ.2 hb⟩
 have h9 : ∀ a b : ℝ,-α < a→a ≤ b→b < α→IntervalIntegrable spd volume a b:=by
  intro a b ha hab hb
  have h30 : ContinuousOn spd (Icc a b):=by
   have h1 : ContinuousOn (fun θ => deriv (g i) (γ θ)) (Icc a b) :=
     hgi.2.2.1.comp hx.continuousOn fun θ hθ =>
       ⟨hA θ ⟨lt_of_lt_of_le ha hθ.1,lt_of_le_of_lt hθ.2 hb⟩,
         (Φ i).halfSource_subset_source (hq θ ⟨lt_of_lt_of_le ha hθ.1,lt_of_le_of_lt hθ.2 hb⟩)⟩
   exact (h1.mul (by fun_prop)).norm
  exact h30.intervalIntegrable_of_Icc hab
 have he : ∃ w_R : ℂ,Tendsto (fun θ => g i (γ θ)) (𝓝[<] α) (𝓝 w_R):=by
  let FR : ℝ→ℝ:=fun s => ∫ θ in (0 : ℝ)..s,spd θ
  have hI : ∀ s₁ s₂,0 ≤ s₁→s₁ ≤ s₂→s₂ < α →
     ‖g i (γ s₂) - g i (γ s₁)‖ ≤ FR s₂ - FR s₁∧0 ≤ FR s₂ - FR s₁:=by
   intro s₁ s₂ hs1 h12 hs2
   have hsplit:=intervalIntegral.integral_add_adjacent_intervals
     (h9 0 s₁ (neg_lt_zero.mpr hα.1) hs1 (lt_of_le_of_lt h12 hs2))
     (h9 s₁ s₂ (by linarith [hα.1]) h12 hs2)
   have hdiff : FR s₂ - FR s₁=∫ θ in s₁..s₂,spd θ:=by dsimp [FR];linarith
   rw [hdiff]
   exact ⟨(hftc_all s₁ s₂ (by linarith [hα.1]) h12 hs2).1,
     intervalIntegral.integral_nonneg h12 fun _ _ => norm_nonneg _⟩
  have hQ : BddAbove (FR '' Ico 0 α) :=
   ⟨L,by rintro _ ⟨s,⟨hs0,hsα⟩,rfl⟩;exact (hftc_all 0 s (neg_lt_zero.mpr hα.1) hs0 hsα).2⟩
  have h10 : (FR '' Ico 0 α).Nonempty:=⟨FR 0,0,⟨le_rfl,hα.1⟩,rfl⟩
  let SR : ℝ:=sSup (FR '' Ico 0 α)
  have hcauchy : Cauchy (Filter.map (fun θ => g i (γ θ)) (𝓝[<] α)):=by
   rw [Metric.cauchy_iff]
   refine ⟨(nhdsLT_neBot α).map _,fun δ' hδ' => ?_⟩
   obtain ⟨_,⟨s₀,⟨hs0_0,hs0_α⟩,rfl⟩,hlt_S⟩:=exists_lt_of_lt_csSup h10 (by linarith : SR - δ' < SR)
   refine ⟨(fun θ => g i (γ θ)) '' Ioo s₀ α,Filter.image_mem_map (Ioo_mem_nhdsLT hs0_α),?_⟩
   rintro _ ⟨t₁,ht₁,rfl⟩ _ ⟨t₂,ht₂,rfl⟩
   rw [dist_eq_norm]
   have hbound : ∀ u v,s₀ < u→u ≤ v→v < α→‖g i (γ v) - g i (γ u)‖ < δ':=by
     intro u v hu huv hv
     have h1:=(hI u v (by linarith) huv hv).1
     have h2:=(hI s₀ u hs0_0 hu.le (lt_of_le_of_lt huv hv)).2
     have h3 : FR v ≤ SR:=le_csSup hQ ⟨v,⟨by linarith,hv⟩,rfl⟩
     linarith
   rcases le_total t₁ t₂ with hle | hle
   · rw [norm_sub_rev];exact hbound t₁ t₂ ht₁.1 hle ht₂.2
   · exact hbound t₂ t₁ ht₂.1 hle ht₁.2
  exact CompleteSpace.complete hcauchy
 have hg : ∃ w_L : ℂ,Tendsto (fun θ => g i (γ θ)) (𝓝[>] (-α)) (𝓝 w_L):=by
  let FL : ℝ→ℝ:=fun s => ∫ θ in s..(0 : ℝ),spd θ
  have hB : ∀ s₁ s₂,-α < s₁→s₁ ≤ s₂→s₂ ≤ 0 →
     ‖g i (γ s₂) - g i (γ s₁)‖ ≤ FL s₁ - FL s₂∧0 ≤ FL s₁ - FL s₂:=by
   intro s₁ s₂ hs1 h12 hs2
   have hsplit:=intervalIntegral.integral_add_adjacent_intervals
     (h9 s₁ s₂ hs1 h12 (lt_of_le_of_lt hs2 hα.1))
     (h9 s₂ 0 (lt_of_lt_of_le hs1 h12) hs2 hα.1)
   have hdiff : FL s₁ - FL s₂=∫ θ in s₁..s₂,spd θ:=by dsimp [FL];linarith
   rw [hdiff]
   exact ⟨(hftc_all s₁ s₂ hs1 h12 (lt_of_le_of_lt hs2 hα.1)).1,
     intervalIntegral.integral_nonneg h12 fun _ _ => norm_nonneg _⟩
  have hW : BddAbove (FL '' Ioc (-α) 0) :=
   ⟨L,by rintro _ ⟨s,⟨hsα,hs0⟩,rfl⟩;exact (hftc_all s 0 hsα hs0 hα.1).2⟩
  have hZ : (FL '' Ioc (-α) 0).Nonempty:=⟨FL 0,0,⟨neg_lt_zero.mpr hα.1,le_rfl⟩,rfl⟩
  let SL : ℝ:=sSup (FL '' Ioc (-α) 0)
  have hcauchy : Cauchy (Filter.map (fun θ => g i (γ θ)) (𝓝[>] (-α))):=by
   rw [Metric.cauchy_iff]
   refine ⟨(nhdsGT_neBot (-α)).map _,fun δ' hδ' => ?_⟩
   obtain ⟨_,⟨s₀,⟨hs0_α,hs0_0⟩,rfl⟩,hlt_S⟩:=exists_lt_of_lt_csSup hZ (by linarith : SL - δ' < SL)
   refine ⟨(fun θ => g i (γ θ)) '' Ioo (-α) s₀,Filter.image_mem_map (Ioo_mem_nhdsGT hs0_α),?_⟩
   rintro _ ⟨t₁,ht₁,rfl⟩ _ ⟨t₂,ht₂,rfl⟩
   rw [dist_eq_norm]
   have hbound : ∀ u v,-α < u→u ≤ v→v < s₀→‖g i (γ v) - g i (γ u)‖ < δ':=by
     intro u v hu huv hv
     have h1:=(hB u v hu huv (by linarith)).1
     have h2:=(hB v s₀ (lt_of_lt_of_le hu huv) hv.le hs0_0).2
     have h3 : FL u ≤ SL:=le_csSup hW ⟨u,⟨hu,by linarith⟩,rfl⟩
     linarith
   rcases le_total t₁ t₂ with hle | hle
   · rw [norm_sub_rev];exact hbound t₁ t₂ ht₁.1 hle ht₂.2
   · exact hbound t₂ t₁ ht₂.1 hle ht₁.2
  exact CompleteSpace.complete hcauchy
 obtain ⟨w_R,hwR⟩:=he
 obtain ⟨w_L,hwL⟩:=hg
 have hall_cb : ∀ θ∈Ioo (-α) α,g i (γ θ)∈closedBall w₀ L:=by
  intro θ hθ
  rw [mem_closedBall,dist_eq_norm]
  rcases le_total 0 θ with h0θ | hθ0
  ·
   exact (hftc_all 0 θ (neg_lt_zero.mpr hα.1) h0θ hθ.2).1.trans
     (hftc_all 0 θ (neg_lt_zero.mpr hα.1) h0θ hθ.2).2
  ·
   rw [norm_sub_rev]
   exact (hftc_all θ 0 hθ.1 hθ0 hα.1).1.trans (hftc_all θ 0 hθ.1 hθ0 hα.1).2
 have h13 : w_R∈closedBall w₀ L :=
  isClosed_closedBall.mem_of_tendsto hwR (by
   filter_upwards [Ioo_mem_nhdsLT (by linarith [hα.1] : -α < α)] with θ hθ;exact hall_cb θ hθ)
 have h11 : w_L∈closedBall w₀ L :=
  isClosed_closedBall.mem_of_tendsto hwL (by
   filter_upwards [Ioo_mem_nhdsGT (by linarith [hα.1] : -α < α)] with θ hθ;exact hall_cb θ hθ)
 let a_r : X:=(Φ i).e.symm w_L
 let b_r : X:=(Φ i).e.symm w_R
 have hV : a_r∈(Φ i).halfSource:=(Φ i).symm_mem_halfSource (hcb_sub h11)
 have hX : b_r∈(Φ i).halfSource:=(Φ i).symm_mem_halfSource (hcb_sub h13)
 have h40 : (Φ i).e a_r=w_L :=
  (Φ i).right_inv (by have:=hcb_sub h11;rw [mem_ball,dist_zero_right] at this ⊢;linarith)
 have h35 : (Φ i).e b_r=w_R :=
  (Φ i).right_inv (by have:=hcb_sub h13;rw [mem_ball,dist_zero_right] at this ⊢;linarith)
 have h4 : ∀ w∈ball (0 : ℂ) (1 / 2),
   ContinuousAt (Φ i).e.symm w:=fun w hw => by
  have hc : ContinuousOn (Φ i).e.symm (ball (0 : ℂ) 1):=by
   rw [← (Φ i).target_eq];exact (Φ i).e.continuousOn_invFun
  exact hc.continuousAt (isOpen_ball.mem_nhds (by
   rw [mem_ball,dist_zero_right] at hw ⊢;linarith))
 have h18 : Tendsto (fun θ => f (γ θ)) (𝓝[>] (-α)) (𝓝 a_r):=by
  refine ((h4 w_L (hcb_sub h11)).tendsto.comp hwL).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith [hα.1] : -α < α)] with θ hθ
  exact (Φ i).left_inv ((Φ i).halfSource_subset_source (hq θ hθ))
 have h16 : Tendsto (fun θ => f (γ θ)) (𝓝[<] α) (𝓝 b_r):=by
  refine ((h4 w_R (hcb_sub h13)).tendsto.comp hwR).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [hα.1] : -α < α)] with θ hθ
  exact (Φ i).left_inv ((Φ i).halfSource_subset_source (hq θ hθ))
 have hn : ContinuousOn f.symm G:=by rw [← ht];exact f.continuousOn_invFun
 have h28 : a_r∈frontier G:=by
  rw [hG.frontier_eq]
  refine ⟨mem_closure_of_tendsto h18 ?_,fun haG => ?_⟩
  ·
   filter_upwards [Ioo_mem_nhdsGT (by linarith [hα.1] : -α < α)] with θ hθ
   rw [← ht];exact f.map_source (by rw [hs];exact hA θ hθ)
  ·
   have hfs_cont : ContinuousAt f.symm a_r:=hn.continuousAt (hG.mem_nhds haG)
   have hlim1 : Tendsto γ (𝓝[>] (-α)) (𝓝 (f.symm a_r)):=by
     refine (hfs_cont.tendsto.comp h18).congr' ?_
     filter_upwards [Ioo_mem_nhdsGT (by linarith [hα.1] : -α < α)] with θ hθ
     exact f.left_inv (by rw [hs];exact hA θ hθ)
   have heq : f.symm a_r=γ (-α) :=
     tendsto_nhds_unique hlim1 (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
   have hmemB : γ (-α)∈ball (0 : ℂ) 1:=by
     rw [← heq,← hs];exact f.map_target (by rw [ht];exact haG)
   have hmemS:=(L15 hζ_norm hr0 hr2).1
   rw [mem_ball,dist_zero_right] at hmemB;rw [mem_sphere,dist_zero_right] at hmemS;linarith
 have h19 : b_r∈frontier G:=by
  rw [hG.frontier_eq]
  refine ⟨mem_closure_of_tendsto h16 ?_,fun hbG => ?_⟩
  ·
   filter_upwards [Ioo_mem_nhdsLT (by linarith [hα.1] : -α < α)] with θ hθ
   rw [← ht];exact f.map_source (by rw [hs];exact hA θ hθ)
  ·
   have hfs_cont : ContinuousAt f.symm b_r:=hn.continuousAt (hG.mem_nhds hbG)
   have hlim1 : Tendsto γ (𝓝[<] α) (𝓝 (f.symm b_r)):=by
     refine (hfs_cont.tendsto.comp h16).congr' ?_
     filter_upwards [Ioo_mem_nhdsLT (by linarith [hα.1] : -α < α)] with θ hθ
     exact f.left_inv (by rw [hs];exact hA θ hθ)
   have heq : f.symm b_r=γ α :=
     tendsto_nhds_unique hlim1 (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
   have hmemB : γ α∈ball (0 : ℂ) 1:=by
     rw [← heq,← hs];exact f.map_target (by rw [ht];exact hbG)
   have hmemS:=(L15 hζ_norm hr0 hr2).2
   rw [mem_ball,dist_zero_right] at hmemB;rw [mem_sphere,dist_zero_right] at hmemS;linarith
 let β : ℝ→ℂ:=fun θ =>
  if θ ≤ -α then w_L else if α ≤ θ then w_R else g i (γ θ)
 have hβ_Ioo : ∀ θ∈Ioo (-α) α,β θ=g i (γ θ):=fun θ hθ => by
  dsimp [β];rw [if_neg (not_le.mpr hθ.1),if_neg (not_le.mpr hθ.2)]
 have hE : ContinuousOn β (Icc (-α) α):=by
  intro θ hθ
  by_cases hL_eq : θ=-α
  ·
   subst hL_eq
   have hval : β (-α)=w_L:=by dsimp [β];rw [if_pos le_rfl]
   rw [ContinuousWithinAt,hval,nhdsWithin_Icc_eq_nhdsGE (by linarith [hα.1]),Metric.tendsto_nhds]
   intro δ' hδ'
   have hev:=(Metric.tendsto_nhds.mp hwL) δ' hδ'
   rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at hev
   obtain ⟨δ₁,hδ₁,hsub₁⟩:=hev
   rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff]
   refine ⟨min δ₁ (2*α),lt_min hδ₁ (by linarith [hα.1]),fun t ht htge => ?_⟩
   rcases eq_or_lt_of_le (mem_Ici.mp htge) with rfl | hgt
   · simpa [hval] using hδ'
   ·
     have h21 : t < α:=by
       rw [dist_eq] at ht;linarith [(abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))).2]
     rw [hβ_Ioo t ⟨hgt,h21⟩]
     exact hsub₁ (lt_of_lt_of_le ht (min_le_left _ _)) hgt
  ·
   by_cases hR_eq : θ=α
   ·
     subst hR_eq
     have hval : β α=w_R:=by dsimp [β];rw [if_neg (by linarith [hα.1]),if_pos le_rfl]
     rw [ContinuousWithinAt,hval,nhdsWithin_Icc_eq_nhdsLE (by linarith [hα.1]),Metric.tendsto_nhds]
     intro δ' hδ'
     have hev:=(Metric.tendsto_nhds.mp hwR) δ' hδ'
     rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at hev
     obtain ⟨δ₁,hδ₁,hsub₁⟩:=hev
     rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff]
     refine ⟨min δ₁ (2*α),lt_min hδ₁ (by linarith [hα.1]),fun t ht htle => ?_⟩
     rcases eq_or_lt_of_le (mem_Iic.mp htle) with rfl | hlt
     · simpa [hval] using hδ'
     ·
       have h22 : -α < t:=by
         rw [dist_eq] at ht;linarith [(abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))).1]
       rw [hβ_Ioo t ⟨h22,hlt⟩]
       exact hsub₁ (lt_of_lt_of_le ht (min_le_left _ _)) hlt
   ·
     have hθ_Ioo : θ∈Ioo (-α) α :=
       ⟨lt_of_le_of_ne hθ.1 (Ne.symm hL_eq),lt_of_le_of_ne hθ.2 hR_eq⟩
     have h6 : ContinuousAt (fun t => g i (γ t)) θ :=
       (hgi.2.1.continuousOn.continuousAt (hgi.1.mem_nhds
         ⟨hA θ hθ_Ioo,(Φ i).halfSource_subset_source (hq θ hθ_Ioo)⟩)).comp
         hx.continuousAt
     exact (h6.congr (by
       filter_upwards [isOpen_Ioo.mem_nhds hθ_Ioo] with t ht;exact (hβ_Ioo t ht).symm)).continuousWithinAt
 have hM : InjOn β (Ioo (-α) α):=by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  rw [hβ_Ioo θ₁ hθ₁,hβ_Ioo θ₂ hθ₂] at heq
  have h27:=hgi.2.2.2.1
   ⟨hA θ₁ hθ₁,(Φ i).halfSource_subset_source (hq θ₁ hθ₁)⟩
   ⟨hA θ₂ hθ₂,(Φ i).halfSource_subset_source (hq θ₂ hθ₂)⟩ heq
  exact L70 hζ_norm hr0 hr2 (Ioo_subset_Icc_self hθ₁) (Ioo_subset_Icc_self hθ₂) h27
 have hD : ∀ θ∈Icc (-α) α,‖β θ - w_L‖ ≤ L:=by
  intro θ hθ
  have hIoo_dist : ∀ t∈Ioo (-α) α,‖g i (γ t) - w_L‖ ≤ L:=fun t ht =>
   le_of_tendsto (tendsto_const_nhds.sub hwL).norm (by
     filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
     exact (hftc_all s t hs.1 hs.2.le ht.2).1.trans (hftc_all s t hs.1 hs.2.le ht.2).2)
  by_cases hL_eq : θ=-α
  · subst hL_eq;simp [β,hL_pos.le]
  ·
   by_cases hR_eq : θ=α
   ·
     subst hR_eq
     have hval : β α=w_R:=by dsimp [β];rw [if_neg (by linarith [hα.1]),if_pos le_rfl]
     rw [hval]
     exact le_of_tendsto (hwR.sub tendsto_const_nhds).norm (by
       filter_upwards [Ioo_mem_nhdsLT (by linarith [hα.1] : -α < α)] with t ht;exact hIoo_dist t ht)
   ·
     have hθ_Ioo : θ∈Ioo (-α) α :=
       ⟨lt_of_le_of_ne hθ.1 (Ne.symm hL_eq),lt_of_le_of_ne hθ.2 hR_eq⟩
     rw [hβ_Ioo θ hθ_Ioo];exact hIoo_dist θ hθ_Ioo
 have h38 : ∃ v : ℂ,v≠0∧HasStrictDerivAt β v 0:=by
  have h0U : γ 0∈ball 0 1∩f ⁻¹' (Φ i).source :=
   ⟨hA 0 hd,(Φ i).halfSource_subset_source ((Φ i).quarterSource_subset_halfSource hi_q)⟩
  obtain ⟨hgd,hgd_ne⟩:=hgi.2.2.2.2 (γ 0) h0U
  have h31:=hgd.comp (0 : ℝ) (L31 ζ r 0)
  have h24 : deriv (g i) (γ 0)*(-ζ*(r : ℂ)*I*exp (((0 : ℝ) : ℂ)*I))≠0:=by
   have h39 : ζ≠0:=by intro h;rw [h,norm_zero] at hζ_norm;norm_num at hζ_norm
   dsimp [g]
   simp [hgd_ne,h39,ofReal_ne_zero.mpr hr0.ne',I_ne_zero]
  refine ⟨_,h24,h31.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hd] with t ht
  exact (hβ_Ioo t ht).symm
 refine ⟨r,hr_mem,i,β,a_r,b_r,⟨h28,hV⟩,⟨h19,hX⟩,
  fun θ hθ => ⟨hq θ hθ,hβ_Ioo θ hθ⟩,
  by dsimp [β];rw [if_pos le_rfl,h40],
  by dsimp [β];rw [if_neg (by linarith [hα.1]),if_pos le_rfl,h35],
  hE,hM,?_,?_,h38⟩
 ·
  intro θ hθ
  rw [hβ_Ioo θ hθ]
  refine ⟨(hq θ hθ).2,?_⟩
  rw [show (Φ i).e.symm (g i (γ θ))=f (γ θ) from
   (Φ i).left_inv ((Φ i).halfSource_subset_source (hq θ hθ)),← ht]
  exact f.map_source (by rw [hs];exact hA θ hθ)
 ·
  intro θ hθ
  refine ⟨by rw [h40];exact lt_of_le_of_lt (hD θ hθ) hL_lt_η,?_⟩
  by_cases hL_eq : θ=-α
  ·
   subst hL_eq
   have hval : β (-α)=w_L:=by dsimp [β];rw [if_pos le_rfl]
   rw [hval];have:=hcb_sub h11;rwa [mem_ball,dist_zero_right] at this
  ·
   by_cases hR_eq : θ=α
   ·
     subst hR_eq
     have hval : β α=w_R:=by dsimp [β];rw [if_neg (by linarith [hα.1]),if_pos le_rfl]
     rw [hval];have:=hcb_sub h13;rwa [mem_ball,dist_zero_right] at this
   ·
     have hθ_Ioo : θ∈Ioo (-α) α :=
       ⟨lt_of_le_of_ne hθ.1 (Ne.symm hL_eq),lt_of_le_of_ne hθ.2 hR_eq⟩
     rw [hβ_Ioo θ hθ_Ioo]
     have:=(hq θ hθ_Ioo).2;rwa [mem_preimage,mem_ball,dist_zero_right] at this
end
section
open scoped Manifold Topology
open Set Metric Filter
lemma L2 {ζ : ℂ} (hζ : ζ∈sphere (0 : ℂ) 1)
  {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
  IsPathConnected (ball (0 : ℂ) 1 \ closedBall ζ r):=by
 have hζ_norm : ‖ζ‖=1:=by simpa [mem_sphere,dist_zero_right] using hζ
 have hg : ζ≠0:=by intro h;rw [h,norm_zero] at hζ_norm;norm_num at hζ_norm
 have h9 : (0 : ℂ)∈ball (0 : ℂ) 1 \ closedBall ζ r:=by
  refine ⟨by simp,?_⟩
  rw [mem_closedBall,dist_eq_norm,zero_sub,norm_neg,hζ_norm]
  linarith
 refine ⟨0,h9,fun z hz => ?_⟩
 have hzB : ‖z‖ < 1:=by simpa [mem_ball,dist_zero_right] using hz.1
 have h7 : r < ‖z - ζ‖:=by
  have:=hz.2;simp only [mem_closedBall,dist_eq_norm,not_le] at this;exact this
 suffices hjoin : JoinedIn (ball (0 : ℂ) 1 \ closedBall ζ r) z 0 from hjoin.symm
 by_cases hsmall : ‖z‖ < 1 - r
 ·
  refine ⟨{
       toFun:=fun t => ((1 - (t : ℝ) : ℝ) : ℂ)*z
       continuous_toFun:=by fun_prop
       source':=by simp
       target':=by simp },fun t => ?_⟩
  have ht0 : 0 ≤ (t : ℝ):=t.2.1
  have ht1 : (t : ℝ) ≤ 1:=t.2.2
  have h1t : 0 ≤ 1 - (t : ℝ):=sub_nonneg.mpr ht1
  have hnorm : ‖((1 - (t : ℝ) : ℝ) : ℂ)*z‖=(1 - (t : ℝ))*‖z‖:=by
   rw [norm_mul,norm_real,norm_eq_abs,abs_of_nonneg h1t]
  refine ⟨?_,?_⟩
  · dsimp only [Path.coe_mk_mk];rw [mem_ball,dist_zero_right,hnorm];nlinarith [norm_nonneg z]
  ·
   dsimp only [Path.coe_mk_mk];rw [mem_closedBall,dist_eq_norm,not_le]
   have he : ‖ζ‖ - ‖((1 - (t : ℝ) : ℝ) : ℂ)*z‖ ≤ ‖((1 - (t : ℝ) : ℝ) : ℂ)*z - ζ‖:=by
    rw [norm_sub_rev];exact norm_sub_norm_le _ _
   rw [hζ_norm,hnorm] at he
   nlinarith [norm_nonneg z]
 ·
  push Not at hsmall
  have hc : 0 < ‖z‖:=by linarith
  let u : ℂ:=z / (‖z‖*ζ)
  have h3 : ‖u‖=1:=by
   rw [norm_div,norm_mul,norm_real,norm_eq_abs,abs_of_pos hc,
    hζ_norm,mul_one,div_self hc.ne']
  let θ:=Complex.arg u
  have h4 : θ∈Ioc (-Real.pi) Real.pi:=Complex.arg_mem_Ioc u
  have hd : ((‖z‖ : ℝ) : ℂ)*ζ*exp ((θ : ℂ)*I)=z:=by
   have hf : exp ((θ : ℂ)*I)=u:=by
    have h:=Complex.norm_mul_exp_arg_mul_I u
    rw [h3,ofReal_one,one_mul] at h;exact h
   rw [hf];dsimp [u]
   field_simp [ofReal_ne_zero.mpr hc.ne',hg]
  let v0 : ℝ:=if 0 ≤ θ then Real.pi else -Real.pi
  have h2 : ((‖z‖ : ℝ) : ℂ)*ζ*exp ((v0 : ℂ)*I) =
    -((‖z‖ : ℝ) : ℂ)*ζ:=by
   dsimp [v0]
   split_ifs
   · rw [Complex.exp_pi_mul_I];ring
   · rw [ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I];ring
  have ha : JoinedIn (ball (0 : ℂ) 1 \ closedBall ζ r) z (-((‖z‖ : ℝ) : ℂ)*ζ):=by
   refine ⟨{
        toFun:=fun t => ((‖z‖ : ℝ) : ℂ)*ζ *
         exp (((θ+(t : ℝ)*(v0 - θ) : ℝ) : ℂ)*I)
        continuous_toFun:=by fun_prop
        source':=by simpa using hd
        target':=by simpa using h2 },fun t => ?_⟩
   set φ : ℝ:=θ+(t : ℝ)*(v0 - θ)
   have hnorm : ‖((‖z‖ : ℝ) : ℂ)*ζ*exp ((φ : ℂ)*I)‖=‖z‖:=by
    rw [norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos hc,
     hζ_norm,mul_one,norm_exp_ofReal_mul_I,mul_one]
   refine ⟨by dsimp only [Path.coe_mk_mk];rw [mem_ball,dist_zero_right,hnorm];exact hzB,?_⟩
   dsimp only [Path.coe_mk_mk]
   rw [mem_closedBall,dist_eq_norm,not_le]
   have hsq : ∀ α : ℝ,
     ‖((‖z‖ : ℝ) : ℂ)*ζ*exp ((α : ℂ)*I) - ζ‖ ^ 2 =
      ‖z‖ ^ 2+1 - 2*‖z‖*cos α:=by
    intro α
    have hfac : ((‖z‖ : ℝ) : ℂ)*ζ*exp ((α : ℂ)*I) - ζ =
      ζ*(((‖z‖ : ℝ) : ℂ)*exp ((α : ℂ)*I) - 1):=by ring
    rw [hfac,norm_mul,hζ_norm,one_mul,← normSq_eq_norm_sq,normSq_apply]
    have hre : (((‖z‖ : ℝ) : ℂ)*exp ((α : ℂ)*I) - 1).re =
      ‖z‖*cos α - 1:=by simp [exp_ofReal_mul_I_re]
    have him : (((‖z‖ : ℝ) : ℂ)*exp ((α : ℂ)*I) - 1).im =
      ‖z‖*sin α:=by simp [exp_ofReal_mul_I_im]
    rw [hre,him]
    have hsc:=sin_sq_add_cos_sq α
    nlinarith
   have h5 : cos φ ≤ cos θ:=by
    have ht0 : 0 ≤ (t : ℝ):=t.2.1
    have ht1 : (t : ℝ) ≤ 1:=t.2.2
    have h6 : |θ| ≤ |φ|∧|φ| ≤ Real.pi:=by
     dsimp [φ,v0]
     split_ifs with h0
     ·
      have hφ_ge : θ ≤ θ+(t : ℝ)*(Real.pi - θ):=by nlinarith [h4.2]
      have hφ_le : θ+(t : ℝ)*(Real.pi - θ) ≤ Real.pi:=by nlinarith [h4.2]
      rw [abs_of_nonneg h0,abs_of_nonneg (le_trans h0 hφ_ge)]
      exact ⟨hφ_ge,hφ_le⟩
     ·
      push Not at h0
      have hφ_le : θ+(t : ℝ)*(-Real.pi - θ) ≤ θ:=by nlinarith [h4.1]
      have hφ_ge : -Real.pi ≤ θ+(t : ℝ)*(-Real.pi - θ):=by nlinarith [h4.1]
      rw [abs_of_neg h0,abs_of_neg (lt_of_le_of_lt hφ_le h0)]
      exact ⟨by linarith,by linarith⟩
    rw [← cos_abs φ,← cos_abs θ]
    rcases eq_or_lt_of_le h6.1 with heq | hlt
    · rw [heq]
    ·
     exact (strictAntiOn_cos ⟨abs_nonneg θ,abs_le.mpr ⟨h4.1.le,h4.2⟩⟩
      ⟨abs_nonneg φ,h6.2⟩ hlt).le
   have h8 : ‖z - ζ‖ ^ 2 ≤ ‖((‖z‖ : ℝ) : ℂ)*ζ*exp ((φ : ℂ)*I) - ζ‖ ^ 2:=by
    have h1:=hsq θ;rw [hd] at h1
    rw [h1,hsq φ];nlinarith
   nlinarith [norm_nonneg (((‖z‖ : ℝ) : ℂ)*ζ*exp ((φ : ℂ)*I) - ζ)]
  have hb : JoinedIn (ball (0 : ℂ) 1 \ closedBall ζ r) (-((‖z‖ : ℝ) : ℂ)*ζ) 0:=by
   refine ⟨{
        toFun:=fun t => -(((1 - (t : ℝ))*‖z‖ : ℝ) : ℂ)*ζ
        continuous_toFun:=by fun_prop
        source':=by simp
        target':=by simp },fun t => ?_⟩
   have h1t : 0 ≤ 1 - (t : ℝ):=sub_nonneg.mpr t.2.2
   refine ⟨?_,?_⟩
   ·
    dsimp only [Path.coe_mk_mk]
    rw [mem_ball,dist_zero_right,norm_mul,norm_neg,norm_real,norm_eq_abs,
     abs_of_nonneg (mul_nonneg h1t hc.le),hζ_norm,mul_one]
    nlinarith [t.2.1]
   ·
    dsimp only [Path.coe_mk_mk]
    rw [mem_closedBall,dist_eq_norm,not_le]
    have hfac : -(((1 - (t : ℝ))*‖z‖ : ℝ) : ℂ)*ζ - ζ =
      -((((1 - (t : ℝ))*‖z‖+1 : ℝ) : ℂ)*ζ):=by push_cast;ring
    rw [hfac,norm_neg,norm_mul,norm_real,norm_eq_abs,
     abs_of_nonneg (by positivity),hζ_norm,mul_one]
    nlinarith [mul_nonneg h1t hc.le]
  exact ha.trans hb
lemma L24 (θ : ℝ) :
  ‖exp ((θ : ℂ)*I) - 1‖=2*|sin (θ / 2)| ∧
   ‖exp ((θ : ℂ)*I) - 1‖ ≤ |θ|:=by
 have hsq : ‖exp ((θ : ℂ)*I) - 1‖ ^ 2=(2*|sin (θ / 2)|) ^ 2:=by
  rw [← normSq_eq_norm_sq,normSq_apply]
  have hre : (exp ((θ : ℂ)*I) - 1).re=cos θ - 1:=by
   simp [exp_ofReal_mul_I_re]
  have him : (exp ((θ : ℂ)*I) - 1).im=sin θ:=by
   simp [exp_ofReal_mul_I_im]
  rw [hre,him,mul_pow,sq_abs]
  have h1 : cos θ=1 - 2*sin (θ / 2) ^ 2:=by
   have h:=cos_two_mul (θ / 2)
   rw [show 2*(θ / 2)=θ by ring] at h
   have hsc:=sin_sq_add_cos_sq (θ / 2)
   linarith
  have hsc:=sin_sq_add_cos_sq θ
  nlinarith
 have heq : ‖exp ((θ : ℂ)*I) - 1‖=2*|sin (θ / 2)|:=by
  nlinarith [norm_nonneg (exp ((θ : ℂ)*I) - 1),abs_nonneg (sin (θ / 2))]
 refine ⟨heq,?_⟩
 rw [heq]
 have h0 : |sin (θ / 2)| ≤ |θ / 2|:=Real.abs_sin_le_abs
 rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h0
 linarith
lemma L43 (u v : Circle) (hne : u≠v) :
  ∃ c : ℝ→Circle,ContinuousOn c (Icc 0 1)∧InjOn c (Icc 0 1) ∧
   c 0=v∧c 1=u ∧
   ∀ t∈Icc (0 : ℝ) 1,dist (c t) u ≤ (Real.pi / 2)*dist u v:=by
 let v1 : ℝ:=Complex.arg (v : ℂ)
 let v0 : ℝ:=Complex.arg (u : ℂ)
 have hc : ‖(v : ℂ)‖=1:=mem_sphere_zero_iff_norm.mp v.2
 have h9 : ‖(u : ℂ)‖=1:=mem_sphere_zero_iff_norm.mp u.2
 have hi : (v : ℂ)≠(u : ℂ):=fun h => hne (Subtype.ext h.symm)
 have hf : v1≠v0:=by
  have:=L62 (c:=0) (r:=1) (by simpa using hc) (by simpa using h9) hi
  simpa [v1,v0] using this
 let Δ : ℝ:=L94 v1 v0
 have hΔ:=L48 (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) hf
 have hg : Circle.exp v1=v:=by
  apply Subtype.ext;rw [Circle.coe_exp]
  have h:=Complex.norm_mul_exp_arg_mul_I (v : ℂ)
  rwa [hc,ofReal_one,one_mul] at h
 have he : Circle.exp v0=u:=by
  apply Subtype.ext;rw [Circle.coe_exp]
  have h:=Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  rwa [h9,ofReal_one,one_mul] at h
 have h3 : Circle.exp (v1+Δ)=u:=by
  apply Subtype.ext;rw [Circle.coe_exp,← he,Circle.coe_exp]
  dsimp [Δ,L94]
  split_ifs
  · congr 1;push_cast;ring
  ·
   have h1 : ((v1+(v0 - v1+2*Real.pi) : ℝ) : ℂ)*I =
     (v0 : ℂ)*I+2*Real.pi*I:=by push_cast;ring
   rw [h1,exp_add,Complex.exp_two_pi_mul_I,mul_one]
 let dir : ℝ:=if Δ ≤ Real.pi then Δ else -(2*Real.pi - Δ)
 have h8 : |dir| ≤ Real.pi:=by
  dsimp [dir];split_ifs with hle
  · rw [abs_of_pos hΔ.1];exact hle
  · push Not at hle;rw [abs_neg,abs_of_pos (by linarith [hΔ.2])];linarith
 have h6 : 0 < |dir|:=by
  dsimp [dir];split_ifs with hle
  · rw [abs_of_pos hΔ.1];exact hΔ.1
  · rw [abs_neg,abs_of_pos (by linarith [hΔ.2])];linarith [hΔ.2]
 have h4 : Circle.exp (v1+dir)=u:=by
  dsimp [dir];split_ifs with hle
  · exact h3
  ·
   rw [← h3]
   apply Subtype.ext;simp only [Circle.coe_exp]
   have h1 : ((v1+-(2*Real.pi - Δ) : ℝ) : ℂ)*I =
     ((v1+Δ : ℝ) : ℂ)*I - 2*Real.pi*I:=by push_cast;ring
   rw [h1,exp_sub,Complex.exp_two_pi_mul_I,div_one]
 have hh : (2 / Real.pi)*|dir| ≤ dist u v:=by
  have h5 : dist u v=‖exp (((|dir| : ℝ) : ℂ)*I) - 1‖:=by
   change dist (u : ℂ) (v : ℂ)=_
   rw [dist_eq_norm]
   rw [← h4,← hg,Circle.coe_exp,Circle.coe_exp]
   have h1 : exp (((v1+dir : ℝ) : ℂ)*I) - exp ((v1 : ℂ)*I) =
     exp ((v1 : ℂ)*I)*(exp ((dir : ℂ)*I) - 1):=by
    rw [ofReal_add,add_mul,exp_add];ring
   rw [h1,norm_mul,norm_exp_ofReal_mul_I,one_mul,
    (L24 dir).1,(L24 |dir|).1]
   rcases le_or_gt 0 dir with hge | hlt
   · rw [abs_of_nonneg hge]
   · rw [abs_of_neg hlt,neg_div,sin_neg,abs_neg]
  rw [h5,(L24 |dir|).1]
  have ha : 0 ≤ sin (|dir| / 2) :=
   Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  rw [abs_of_nonneg ha]
  have hm:=Real.mul_le_sin (by positivity : 0 ≤ |dir| / 2) (by linarith : |dir| / 2 ≤ Real.pi / 2)
  linarith
 let c : ℝ→Circle:=fun t => Circle.exp (v1+t*dir)
 refine ⟨c,(Circle.exp.continuous.comp (by fun_prop)).continuousOn,?_,?_,?_,?_⟩
 ·
  intro t₁ ht₁ t₂ ht₂ heq
  have hce : exp (((v1+t₁*dir : ℝ) : ℂ)*I) =
    exp (((v1+t₂*dir : ℝ) : ℂ)*I):=by
   have:=congrArg Subtype.val heq
   dsimp only [c] at this
   rwa [Circle.coe_exp,Circle.coe_exp] at this
  have hlt : |(v1+t₁*dir) - (v1+t₂*dir)| < 2*Real.pi:=by
   have hl : (v1+t₁*dir) - (v1+t₂*dir)=(t₁ - t₂)*dir:=by ring
   rw [hl,abs_mul]
   have hk : |t₁ - t₂| ≤ 1:=abs_le.mpr ⟨by linarith [ht₁.1,ht₂.2],by linarith [ht₁.2,ht₂.1]⟩
   have hj : |t₁ - t₂| * |dir| ≤ 1*Real.pi :=
    mul_le_mul hk h8 (abs_nonneg _) zero_le_one
   linarith [pi_pos]
  have hp:=L17 hce hlt
  have hd : dir≠0:=abs_pos.mp h6
  have ho : (t₁ - t₂)*dir=0:=by linarith
  rcases mul_eq_zero.mp ho with h0 | h0
  · linarith
  · exact absurd h0 hd
 · dsimp [c];rw [zero_mul,add_zero];exact hg
 · dsimp [c];rw [one_mul];exact h4
 ·
  intro t ht
  have h7 : dist (c t) u ≤ |dir|:=by
   change dist (c t : ℂ) (u : ℂ) ≤ |dir|
   rw [dist_eq_norm]
   rw [← h4];simp only [c,Circle.coe_exp]
   have hn : exp (((v1+t*dir : ℝ) : ℂ)*I) -
       exp (((v1+dir : ℝ) : ℂ)*I) =
     exp (((v1+dir : ℝ) : ℂ)*I) *
       (exp ((((t - 1)*dir : ℝ) : ℂ)*I) - 1):=by
    have h1 : (((v1+dir : ℝ) : ℂ)*I)+((((t - 1)*dir : ℝ) : ℂ)*I) =
       ((v1+t*dir : ℝ) : ℂ)*I:=by push_cast;ring
    rw [mul_sub,mul_one,← exp_add,h1]
   rw [hn,norm_mul,norm_exp_ofReal_mul_I,one_mul]
   have h1:=(L24 ((t - 1)*dir)).2
   rw [abs_mul] at h1
   have ht1 : |t - 1| ≤ 1:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
   calc
      ‖exp ((((t - 1)*dir : ℝ) : ℂ)*I) - 1‖
     ≤ |t - 1| * |dir|:=h1
    _ ≤ 1*|dir|:=mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
    _=|dir|:=one_mul _
  have hpi : |dir| ≤ (Real.pi / 2)*dist u v:=by
   have h2:=mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Real.pi / 2)
   have hb : (Real.pi / 2)*((2 / Real.pi)*|dir|)=|dir|:=by
    field_simp [pi_pos.ne']
   linarith
  exact h7.trans hpi
lemma L36 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] {G : Set X} (eJ : Circle ≃ₜ ↥(frontier G))
  {m : ℕ} (Φ : Fin m→HoloChart X) {ρ : ℝ} (hρ : 0 < ρ) :
  ∃ ε > 0,∀ (i : Fin m) (a b : X),
   a∈frontier G∩(Φ i).halfSource→b∈frontier G∩(Φ i).halfSource →
   a≠b→‖(Φ i).e a - (Φ i).e b‖ < ε →
   ∃ σ : ℝ→ℂ,ContinuousOn σ (Icc 0 1)∧InjOn σ (Icc 0 1) ∧
    σ 0=(Φ i).e b∧σ 1=(Φ i).e a ∧
    ∀ t∈Icc (0 : ℝ) 1,
     σ t∈ball ((Φ i).e a) ρ ∧
     σ t∈ball (0 : ℂ) 1 ∧
     (Φ i).e.symm (σ t)∈frontier G:=by
 let e : Circle→X:=fun u => (eJ u : X)
 have h7 : Continuous e:=continuous_subtype_val.comp eJ.continuous
 have hf : Function.Injective e:=fun u v h => eJ.injective (Subtype.ext h)
 have ho : ∀ i : Fin m,∃ ε_i > 0,∀ a b : X,
   a∈frontier G∩(Φ i).halfSource→b∈frontier G∩(Φ i).halfSource →
   a≠b→‖(Φ i).e a - (Φ i).e b‖ < ε_i →
   ∃ σ : ℝ→ℂ,ContinuousOn σ (Icc 0 1)∧InjOn σ (Icc 0 1) ∧
    σ 0=(Φ i).e b∧σ 1=(Φ i).e a ∧
    ∀ t∈Icc (0 : ℝ) 1,
     σ t∈ball ((Φ i).e a) ρ ∧
     σ t∈ball (0 : ℂ) 1 ∧
     (Φ i).e.symm (σ t)∈frontier G:=by
  intro i
  let K_i : Set X:=(Φ i).e.symm '' closedBall (0 : ℂ) (1 / 2)
  have hd : K_i⊆(Φ i).source:=by
   rintro _ ⟨w,hw,rfl⟩
   apply (Φ i).symm_mem_source
   rw [mem_closedBall,dist_zero_right] at hw
   rw [mem_ball,dist_zero_right];linarith
  have h4 : IsClosed K_i:=by
   have h8 : ContinuousOn (Φ i).e.symm (closedBall (0 : ℂ) (1 / 2)) :=
    (Φ i).e.continuousOn_invFun.mono fun w hw => by
     rw [(Φ i).target_eq]
     rw [mem_closedBall,dist_zero_right] at hw
     rw [mem_ball,dist_zero_right];linarith
   exact ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn h8).isClosed
  let S_i : Set Circle:=e ⁻¹' K_i
  have h5 : IsCompact S_i:=(h4.preimage h7).isCompact
  let V : S_i→Set Circle:=fun u =>
   e ⁻¹' ((Φ i).source∩(Φ i).e ⁻¹'
    ball ((Φ i).e (e u.1)) (ρ / 2))
  have hc : ∀ u : S_i,IsOpen (V u):=fun u =>
   ((Φ i).e.continuousOn_toFun.isOpen_inter_preimage
    (Φ i).isOpen_source isOpen_ball).preimage h7
  have hg : S_i⊆⋃ u : S_i,V u:=by
   intro u hu
   refine mem_iUnion.mpr ⟨⟨u,hu⟩,hd hu,?_⟩
   rw [mem_preimage,mem_ball,dist_self];positivity
  obtain ⟨δ_i,hδi_pos,hleb⟩:=lebesgue_number_lemma_of_metric h5 hc hg
  let v1 : Set (Circle × Circle) :=
   (S_i ×ˢ S_i)∩{p : Circle × Circle | δ_i ≤ (Real.pi / 2)*dist p.1 p.2}
  have h3 : IsCompact v1 :=
   (h5.prod h5).inter_right
    (isClosed_le continuous_const (continuous_const.mul (continuous_fst.dist continuous_snd)))
  let v0 : Circle × Circle→ℝ:=fun p =>
   ‖(Φ i).e (e p.1) - (Φ i).e (e p.2)‖
  have h6 : ContinuousOn v0 v1:=by
   have h1 : ContinuousOn (fun p : Circle × Circle => (Φ i).e (e p.1)) v1 :=
    (Φ i).e.continuousOn_toFun.comp (h7.comp continuous_fst).continuousOn
     fun p hp => hd hp.1.1
   have h2 : ContinuousOn (fun p : Circle × Circle => (Φ i).e (e p.2)) v1 :=
    (Φ i).e.continuousOn_toFun.comp (h7.comp continuous_snd).continuousOn
     fun p hp => hd hp.1.2
   exact (h1.sub h2).norm
  have hj : ∀ p∈v1,0 < v0 p:=by
   intro p hp
   rw [norm_pos_iff,sub_ne_zero]
   intro heq
   have hpe : e p.1=e p.2:=by
    have:=congrArg (Φ i).e.symm heq
    rwa [(Φ i).left_inv (hd hp.1.1),(Φ i).left_inv (hd hp.1.2)] at this
   have hn : p.1=p.2:=hf hpe
   have hge:=hp.2
   rw [mem_ofPred_eq,hn,dist_self,mul_zero] at hge
   linarith
  have h0 : ∃ ε_i > 0,∀ p∈v1,ε_i ≤ v0 p:=by
   by_cases hne : v1.Nonempty
   ·
    obtain ⟨p₀,hp₀,hmin⟩:=h3.exists_isMinOn hne h6
    exact ⟨v0 p₀,hj p₀ hp₀,fun p hp => hmin hp⟩
   ·
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1,zero_lt_one,fun p hp => by rw [hne] at hp;exact False.elim hp⟩
  obtain ⟨ε_i,hεi_pos,hεi_min⟩:=h0
  refine ⟨ε_i,hεi_pos,fun a b ha hb hne_ab hdist_ab => ?_⟩
  let u : Circle:=eJ.symm ⟨a,ha.1⟩
  let v : Circle:=eJ.symm ⟨b,hb.1⟩
  have heu : e u=a:=by simp [e,u]
  have hev : e v=b:=by simp [e,v]
  have hk : u∈S_i:=by
   refine ⟨(Φ i).e a,?_,?_⟩
   · have:=ha.2.2;rw [mem_preimage] at this;exact ball_subset_closedBall this
   · rw [(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2),heu]
  have hl : v∈S_i:=by
   refine ⟨(Φ i).e b,?_,?_⟩
   · have:=hb.2.2;rw [mem_preimage] at this;exact ball_subset_closedBall this
   · rw [(Φ i).left_inv ((Φ i).halfSource_subset_source hb.2),hev]
  have he : u≠v:=fun h => hne_ab (by rw [← heu,← hev,h])
  have hh : (Real.pi / 2)*dist u v < δ_i:=by
   by_contra hge
   push Not at hge
   have hle:=hεi_min (u,v) ⟨⟨hk,hl⟩,hge⟩
   dsimp [v0] at hle;rw [heu,hev] at hle;linarith
  obtain ⟨u₀,hu₀_sub⟩:=hleb u hk
  obtain ⟨c,hc_cont,hc_inj,hc0,hc1,hc_dist⟩:=L43 u v he
  have h9 : ∀ t∈Icc (0 : ℝ) 1,c t∈V u₀:=fun t ht =>
   hu₀_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (hc_dist t ht) hh))
  let σ : ℝ→ℂ:=fun t => (Φ i).e (e (c t))
  refine ⟨σ,?_,?_,?_,?_,?_⟩
  ·
   exact (Φ i).e.continuousOn_toFun.comp (h7.comp_continuousOn hc_cont)
    fun t ht => (h9 t ht).1
  ·
   intro t₁ ht₁ t₂ ht₂ heq
   have h1 : e (c t₁)=e (c t₂):=by
    have:=congrArg (Φ i).e.symm heq
    rwa [(Φ i).left_inv (h9 t₁ ht₁).1,(Φ i).left_inv (h9 t₂ ht₂).1] at this
   exact hc_inj ht₁ ht₂ (hf h1)
  · simp [σ,hc0,hev]
  · simp [σ,hc1,heu]
  ·
   intro t ht
   have htV:=h9 t ht
   have huV : u∈V u₀:=hu₀_sub (Metric.mem_ball_self hδi_pos)
   have h1 : ‖σ t - (Φ i).e (e u₀.1)‖ < ρ / 2:=by
    have:=htV.2;rwa [mem_preimage,mem_ball,dist_eq_norm] at this
   have h2 : ‖(Φ i).e a - (Φ i).e (e u₀.1)‖ < ρ / 2:=by
    have:=huV.2;rw [mem_preimage,mem_ball,dist_eq_norm,heu] at this;exact this
   refine ⟨?_,(Φ i).mem_ball_of_mem_source htV.1,?_⟩
   ·
    rw [mem_ball,dist_eq_norm]
    calc
       ‖σ t - (Φ i).e a‖
     =‖(σ t - (Φ i).e (e u₀.1)) -
        ((Φ i).e a - (Φ i).e (e u₀.1))‖:=by ring_nf
     _ ≤ ‖σ t - (Φ i).e (e u₀.1)‖ +
        ‖(Φ i).e a - (Φ i).e (e u₀.1)‖:=norm_sub_le _ _
     _ < ρ:=by linarith
   ·
    rw [show (Φ i).e.symm (σ t)=e (c t) from (Φ i).left_inv htV.1]
    exact (eJ (c t)).2
 choose ε_fn hε_pos hε_spec using ho
 by_cases hm : m=0
 · refine ⟨1,zero_lt_one,fun i => Fin.elim0 (hm ▸ i)⟩
 ·
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
   ⟨⟨0,Nat.pos_of_ne_zero hm⟩,Finset.mem_univ _⟩
  let ε:=Finset.univ.inf' hne ε_fn
  have hi : 0 < ε:=(Finset.lt_inf'_iff hne).mpr fun i _ => hε_pos i
  refine ⟨ε,hi,fun i a b ha hb hne_ab hlt =>
   hε_spec i a b ha hb hne_ab (lt_of_lt_of_le hlt (Finset.inf'_le ε_fn (Finset.mem_univ i)))⟩
lemma L64 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G)
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  (φ : HoloChart X) {ζ : ℂ} (hζ : ζ∈sphere (0 : ℂ) 1)
  {r ρ k t₀ : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4)
  (hk : 0 < k) (ht₀ : t₀∈Ioo (0 : ℝ) 1)
  {a_r : X} (ha_half : a_r∈φ.halfSource)
  {Γ : ℝ→ℂ} (hΓ_cont : ContinuousOn Γ (Icc 0 1)) (hΓ_loop : Γ 0=Γ 1)
  (hΓ_inj : InjOn Γ (Ico 0 1))
  (hΓ_ball : Γ '' Icc 0 1⊆ball (φ.e a_r) ρ)
  (hΓ_src : φ.e.symm '' (Γ '' Icc 0 1) ⊆
   f '' (ball (0 : ℂ) 1∩sphere ζ r)∪frontier G)
  (h0_half : f (L88 ζ r 0)∈φ.halfSource)
  (hΓ_t0 : Γ t₀=φ.e (f (L88 ζ r 0)))
  (hΓ_sd : HasStrictDerivAt Γ
   (deriv (φ.e ∘ f) (L88 ζ r 0)*(-ζ*(r : ℂ)*I)*(k : ℂ)) t₀)
  (hf0_out : f 0 ∉ φ.e.symm '' ball (φ.e a_r) ρ) :
  f '' (ball (0 : ℂ) 1∩ball ζ r) ⊆
   φ.e.symm '' ball (φ.e a_r) ρ:=by
 have hζ_norm : ‖ζ‖=1:=by simpa [mem_sphere,dist_zero_right] using hζ
 have h30 : ζ≠0:=by intro h;rw [h,norm_zero] at hζ_norm;norm_num at hζ_norm
 let z₀ : ℂ:=L88 ζ r 0
 have hq : z₀=ζ*(1 - (r : ℂ)):=by simp [z₀,L88]
 have hh : z₀∈ball (0 : ℂ) 1:=by
  rw [mem_ball,dist_zero_right,hq,norm_mul,hζ_norm,one_mul,
   show (1 : ℂ) - (r : ℂ)=((1 - r : ℝ) : ℂ) by push_cast;ring,
   norm_real,norm_eq_abs,abs_of_pos (by linarith)]
  linarith
 have h26:=HoloChart.comp_biholo hG f hs ht hf hi φ
 let c : ℂ:=deriv (φ.e ∘ f) z₀
 have h21 : c≠0 :=
  (h26.2.2.2.2 z₀ ⟨hh,φ.halfSource_subset_source h0_half⟩).2
 let v : ℂ:=c*(-ζ*(r : ℂ)*I)*(k : ℂ)
 have h23 : v≠0:=by
  dsimp [v]
  simp [h21,h30,ofReal_ne_zero.mpr hr0.ne',I_ne_zero,
   ofReal_ne_zero.mpr hk.ne']
 have hY : ‖φ.e a_r‖ < 1 / 2:=by
  have:=ha_half.2;rwa [mem_preimage,mem_ball,dist_zero_right] at this
 have h9 : ball (φ.e a_r) ρ⊆ball (0 : ℂ) 1:=by
  intro w hw
  rw [mem_ball,dist_eq_norm] at hw
  rw [mem_ball,dist_zero_right]
  calc
     ‖w‖=‖(w - φ.e a_r)+φ.e a_r‖:=by ring_nf
   _ ≤ ‖w - φ.e a_r‖+‖φ.e a_r‖:=norm_add_le _ _
   _ < 1:=by linarith
 obtain ⟨t_max,ht_max,hmax⟩:=isCompact_Icc.exists_isMaxOn
  ⟨0,left_mem_Icc.mpr zero_le_one⟩ (hΓ_cont.sub continuousOn_const).norm
 have hO : ‖Γ t_max - φ.e a_r‖ < ρ:=by
  have:=hΓ_ball ⟨t_max,ht_max,rfl⟩;rwa [mem_ball,dist_eq_norm] at this
 let ρ' : ℝ:=(‖Γ t_max - φ.e a_r‖+ρ) / 2
 have hS : ρ' < ρ:=by dsimp [ρ'];linarith
 have h12 : Γ '' Icc 0 1⊆closedBall (φ.e a_r) ρ':=by
  rintro _ ⟨t,ht,rfl⟩
  rw [mem_closedBall,dist_eq_norm]
  have hle : ‖Γ t - φ.e a_r‖ ≤ ‖Γ t_max - φ.e a_r‖ :=
   hmax ht
  dsimp [ρ'];linarith
 have h5 : closedBall (φ.e a_r) ρ'⊆ball (φ.e a_r) ρ :=
  closedBall_subset_ball hS
 obtain ⟨ε₀,hε₀,hw_vals,hUin_open,_,_,hUout_open,_,_,_⟩ :=
  L5 hΓ_cont hΓ_loop hΓ_inj ht₀ hΓ_sd h23
 let KΓ : Set ℂ:=Γ '' Icc 0 1
 let v3 : Set ℂ:={w∈KΓᶜ | L89 (fun t => Γ t - w) 0 1=ε₀}
 let v1 : Set ℂ:={w∈KΓᶜ | L89 (fun t => Γ t - w) 0 1=0}
 have hb : v3⊆closedBall (φ.e a_r) ρ':=by
  intro w hw
  by_contra hnot
  have hw0:=L10 hΓ_cont hΓ_loop h12 hnot
  have hwe:=hw.2
  rw [hw0] at hwe
  rcases hε₀ with rfl | rfl <;> omega
 have h4 : v3⊆ball (φ.e a_r) ρ :=
  hb.trans h5
 let v2 : Set X:=φ.e.symm '' v3
 let v4 : Set X:=φ.e.symm '' KΓ
 let v0 : Set X:=v4ᶜ \ v2
 have hA : v2=φ.source∩φ.e ⁻¹' v3:=by
  ext x;simp only [v2,mem_image,mem_inter_iff,mem_preimage]
  constructor
  ·
   rintro ⟨w,hw,rfl⟩
   have hw1:=h9 (h4 hw)
   exact ⟨φ.symm_mem_source hw1,by rwa [φ.right_inv hw1]⟩
  ·
   rintro ⟨hxS,hxw⟩
   exact ⟨φ.e x,hxw,φ.left_inv hxS⟩
 have hd : IsOpen v2:=by
  rw [hA]
  exact φ.e.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source hUin_open
 have h8 : IsOpen v0:=by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hcb : x∈φ.e.symm '' closedBall (φ.e a_r) ρ'
  ·
   obtain ⟨w,hw_cb,rfl⟩:=hcb
   have hw1:=h9 (h5 hw_cb)
   have h22 : w ∉ KΓ:=fun h => hx.1 ⟨w,h,rfl⟩
   have h17 : w ∉ v3:=fun h => hx.2 ⟨w,h,rfl⟩
   have h15 : w∈v1:=by
    rcases hw_vals w h22 with h0 | he
    · exact ⟨h22,h0⟩
    · exact absurd ⟨h22,he⟩ h17
   refine ⟨φ.source∩φ.e ⁻¹' v1,?_,
    φ.e.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source hUout_open,
    ⟨φ.symm_mem_source hw1,by rwa [mem_preimage,φ.right_inv hw1]⟩⟩
   intro y ⟨hyS,hyU⟩
   refine ⟨?_,?_⟩
   ·
    rintro ⟨u,huK,rfl⟩
    have hu1:=h9 (hΓ_ball huK)
    rw [mem_preimage,φ.right_inv hu1] at hyU
    exact hyU.1 huK
   ·
    rintro ⟨u,huIn,rfl⟩
    have hu1:=h9 (h4 huIn)
    rw [mem_preimage,φ.right_inv hu1] at hyU
    have h1:=hyU.2;have h2:=huIn.2
    rw [h1] at h2;rcases hε₀ with rfl | rfl <;> omega
  ·
   have hc : IsClosed (φ.e.symm ''
      closedBall (φ.e a_r) ρ'):=by
    have h24 : ContinuousOn φ.e.symm
        (closedBall (φ.e a_r) ρ') :=
      φ.e.continuousOn_invFun.mono fun w hw => by
        rw [φ.target_eq];exact h9 (h5 hw)
    exact ((isCompact_closedBall _ _).image_of_continuousOn h24).isClosed
   refine ⟨(φ.e.symm '' closedBall (φ.e a_r) ρ')ᶜ,
    ?_,hc.isOpen_compl,hcb⟩
   intro y hy
   exact ⟨fun ⟨w,hwK,hwy⟩ => hy ⟨w,h12 hwK,hwy⟩,
         fun ⟨w,hwIn,hwy⟩ => hy ⟨w,hb hwIn,hwy⟩⟩
 let D_r : Set ℂ:=ball (0 : ℂ) 1∩ball ζ r
 let E_r : Set ℂ:=ball (0 : ℂ) 1 \ closedBall ζ r
 have h7 : ContinuousOn f (ball (0 : ℂ) 1):=by rw [← hs];exact f.continuousOn_toFun
 have hj : IsPreconnected (f '' D_r) :=
  ((convex_ball (0 : ℂ) 1).inter (convex_ball ζ r)).isPreconnected.image f
   (h7.mono inter_subset_left)
 have hl : IsPreconnected (f '' E_r) :=
  (L2 hζ hr0 hr).isConnected.isPreconnected.image f
   (h7.mono Set.sdiff_subset)
 have hg : ∀ S : Set ℂ,S⊆ball (0 : ℂ) 1→Disjoint S (sphere ζ r)→f '' S⊆v4ᶜ:=by
  rintro S hS_ball hS_disj _ ⟨z,hzS,rfl⟩ hmemB
  rcases hΓ_src hmemB with ⟨w,⟨hwB,hwS⟩,hw_eq⟩ | hfr
  ·
   have hzw : w=z:=f.injOn (by rw [hs];exact hwB) (by rw [hs];exact hS_ball hzS) hw_eq
   rw [hzw] at hwS
   exact Set.disjoint_left.mp hS_disj hzS hwS
  ·
   have h19 : f z∈G:=by rw [← ht];exact f.map_source (by rw [hs];exact hS_ball hzS)
   exact (hG.frontier_eq ▸ hfr).2 h19
 have hJ : f '' D_r⊆v4ᶜ:=hg D_r inter_subset_left
  (Set.disjoint_left.mpr fun z hzD hzS => by
   have h1:=hzD.2;rw [mem_ball] at h1;rw [mem_sphere] at hzS;linarith)
 have hH : f '' E_r⊆v4ᶜ:=hg E_r Set.sdiff_subset
  (Set.disjoint_left.mpr fun z hzE hzS => hzE.2 (sphere_subset_closedBall hzS))
 have hK : (0 : ℂ)∈E_r:=by
  refine ⟨by simp,?_⟩
  rw [mem_closedBall,dist_eq_norm,zero_sub,norm_neg,hζ_norm];linarith
 have h3 : Disjoint (f '' E_r) v2:=by
  rw [Set.disjoint_left]
  intro x hxEr hxIn
  have hcov : f '' E_r⊆v2∪v0:=fun y hy => by
   by_cases h : y∈v2
   · exact Or.inl h
   · exact Or.inr ⟨hH hy,h⟩
  have hC : f 0∈v0 :=
   ⟨hH ⟨0,hK,rfl⟩,fun h => hf0_out (image_mono h4 h)⟩
  obtain ⟨y,_,hy1,hy2⟩:=hl v2 v0 hd h8 hcov
   ⟨x,hxEr,hxIn⟩ ⟨f 0,⟨0,hK,rfl⟩,hC⟩
  exact hy2.2 hy1
 let h : ℂ→ℂ:=f.symm ∘ φ.e.symm
 let V_h : Set ℂ:=ball (0 : ℂ) 1∩φ.e.symm ⁻¹' G
 have hv : IsOpen V_h :=
  (φ.e.continuousOn_invFun.mono (by rw [φ.target_eq])).isOpen_inter_preimage
   isOpen_ball hG
 have hM : Γ t₀∈V_h:=by
  rw [hΓ_t0]
  refine ⟨φ.mem_ball_of_mem_source (φ.halfSource_subset_source h0_half),?_⟩
  rw [mem_preimage,φ.left_inv (φ.halfSource_subset_source h0_half),← ht]
  exact f.map_source (by rw [hs];exact hh)
 have hQ : DifferentiableOn ℂ h V_h:=by
  apply L3
  exact hi.comp (φ.mdiff_symm.mono inter_subset_left) (by rw [ht];exact inter_subset_right)
 have hp : HasDerivAt h c⁻¹ (Γ t₀):=by
  have hdh : HasDerivAt h (deriv h (Γ t₀)) (Γ t₀) :=
   (hQ.differentiableAt (hv.mem_nhds hM)).hasDerivAt
  have hdg : HasDerivAt (φ.e ∘ f) c z₀ :=
   (h26.2.2.2.2 z₀ ⟨hh,φ.halfSource_subset_source h0_half⟩).1.hasDerivAt
  have h34 : HasDerivAt h (deriv h (Γ t₀)) ((φ.e ∘ f) z₀):=by
   change HasDerivAt h (deriv h (Γ t₀)) (φ.e (f z₀))
   rwa [← hΓ_t0]
  have h25 : HasDerivAt (h ∘ (φ.e ∘ f)) (deriv h (Γ t₀)*c) z₀ :=
   h34.comp z₀ hdg
  have hid : HasDerivAt (h ∘ (φ.e ∘ f)) 1 z₀:=by
   refine (hasDerivAt_id z₀).congr_of_eventuallyEq ?_
   filter_upwards [h26.1.mem_nhds ⟨hh,φ.halfSource_subset_source h0_half⟩] with z hz
   simp only [Function.comp_apply,h,φ.left_inv hz.2]
   exact f.left_inv (by rw [hs];exact hz.1)
  have h31 : deriv h (Γ t₀)*c=1:=h25.unique hid
  have h11 : deriv h (Γ t₀)=c⁻¹:=eq_inv_of_mul_eq_one_left h31
  rwa [h11] at hdh
 have hIv : I*v=(k : ℂ)*c*(ζ*(r : ℂ)):=by
  dsimp [v]
  have hI2 : I*I=-1:=Complex.I_mul_I
  calc
     I*(c*(-ζ*(r : ℂ)*I)*(k : ℂ))
   =-(I*I)*((k : ℂ)*c*(ζ*(r : ℂ))):=by ring
   _=(k : ℂ)*c*(ζ*(r : ℂ)):=by rw [hI2];ring
 have h20:=L78 hΓ_cont hΓ_loop hΓ_inj ht₀ hΓ_sd.hasDerivAt h23
 have hR : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,
   Γ t₀+(s : ℂ)*(I*v)∈V_h ∧
   Γ t₀ - (s : ℂ)*(I*v)∈V_h ∧
   h (Γ t₀+(s : ℂ)*(I*v))∈D_r ∧
   h (Γ t₀ - (s : ℂ)*(I*v))∈E_r:=by
  have h0c : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[Ioi 0] 0) (𝓝 (0 : ℂ)):=by
   simpa using (Complex.continuous_ofReal.continuousAt (x:=(0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun s : ℝ => Γ t₀+(s : ℂ)*(I*v)) (𝓝[Ioi 0] 0) (𝓝 (Γ t₀)):=by
   simpa using tendsto_const_nhds.add (h0c.mul tendsto_const_nhds)
  have hX : Tendsto (fun s : ℝ => Γ t₀ - (s : ℂ)*(I*v)) (𝓝[Ioi 0] 0) (𝓝 (Γ t₀)):=by
   simpa using tendsto_const_nhds.sub (h0c.mul tendsto_const_nhds)
  have hE : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,Γ t₀+(s : ℂ)*(I*v)∈V_h :=
   hT.eventually (hv.mem_nhds hM)
  have hN : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,Γ t₀ - (s : ℂ)*(I*v)∈V_h :=
   hX.eventually (hv.mem_nhds hM)
  have h32 : h (Γ t₀)=z₀:=by
   rw [hΓ_t0];simp only [h,Function.comp_apply,φ.left_inv (φ.halfSource_subset_source h0_half)]
   exact f.left_inv (by rw [hs];exact hh)
  have h16 : Tendsto (fun s : ℝ => h (Γ t₀+(s : ℂ)*(I*v))) (𝓝[Ioi 0] 0) (𝓝 z₀) :=
   h32 ▸ hp.continuousAt.tendsto.comp hT
  have h13 : Tendsto (fun s : ℝ => h (Γ t₀ - (s : ℂ)*(I*v))) (𝓝[Ioi 0] 0) (𝓝 z₀) :=
   h32 ▸ hp.continuousAt.tendsto.comp hX
  have hP : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,h (Γ t₀+(s : ℂ)*(I*v))∈ball (0 : ℂ) 1 :=
   h16.eventually (isOpen_ball.mem_nhds hh)
  have hW : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,h (Γ t₀ - (s : ℂ)*(I*v))∈ball (0 : ℂ) 1 :=
   h13.eventually (isOpen_ball.mem_nhds hh)
  have hF : 0 < ‖I*v‖:=norm_pos_iff.mpr (mul_ne_zero I_ne_zero h23)
  have hV : 0 < (k*r / 2) / ‖I*v‖:=by positivity
  have ho:=hp.isLittleO.bound hV
  have h35:=hT.eventually ho
  have h33:=hX.eventually ho
  have hB : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,0 < s∧s*k < 1:=by
   filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds)) (1 / k) (by positivity)] with s hs1 hs2
   rw [mem_Ioi] at hs1
   dsimp only [id_eq] at hs2
   rw [dist_eq,sub_zero,abs_of_pos hs1] at hs2
   exact ⟨hs1,(lt_div_iff₀ hk).mp hs2⟩
  filter_upwards [hE,hN,hP,hW,h35,h33,hB] with
   s hpVh hmVh hpB hmB hop hom ⟨hs0,hsk⟩
  have hm : c⁻¹*((s : ℂ)*(I*v))=((s*k*r : ℝ) : ℂ)*ζ:=by
   rw [hIv];push_cast;field_simp [h21]
  have hsn : ‖(s : ℂ)*(I*v)‖=s*‖I*v‖:=by
   rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos hs0]
  have ha : (k*r / 2) / ‖I*v‖*(s*‖I*v‖)=(k*r / 2)*s:=by
   field_simp [hF.ne']
  have hZ : ‖h (Γ t₀+(s : ℂ)*(I*v)) - ζ‖ < r:=by
   have h27 : ‖h (Γ t₀+(s : ℂ)*(I*v)) - z₀ - ((s*k*r : ℝ) : ℂ)*ζ‖ ≤
      (k*r / 2)*s:=by
    have h1 : (Γ t₀+(s : ℂ)*(I*v)) - Γ t₀=(s : ℂ)*(I*v):=by ring
    rw [h32,h1,show ((s : ℂ)*(I*v)) • c⁻¹=c⁻¹*((s : ℂ)*(I*v)) by
      rw [smul_eq_mul,mul_comm],hm,hsn,ha] at hop
    exact hop
   have hdecomp : h (Γ t₀+(s : ℂ)*(I*v)) - ζ =
      (h (Γ t₀+(s : ℂ)*(I*v)) - z₀ - ((s*k*r : ℝ) : ℂ)*ζ) +
        (-(((1 - s*k)*r : ℝ) : ℂ)*ζ):=by
    rw [hq];push_cast;ring
   rw [hdecomp]
   calc
       ‖(h (Γ t₀+(s : ℂ)*(I*v)) - z₀ - ((s*k*r : ℝ) : ℂ)*ζ) +
          (-(((1 - s*k)*r : ℝ) : ℂ)*ζ)‖
      ≤ ‖h (Γ t₀+(s : ℂ)*(I*v)) - z₀ - ((s*k*r : ℝ) : ℂ)*ζ‖ +
          ‖-(((1 - s*k)*r : ℝ) : ℂ)*ζ‖:=norm_add_le _ _
    _ ≤ (k*r / 2)*s+(1 - s*k)*r:=by
        rw [norm_mul,norm_neg,norm_real,norm_eq_abs,
          abs_of_pos (mul_pos (sub_pos.mpr hsk) hr0),hζ_norm,mul_one]
        linarith
    _ < r:=by nlinarith [mul_pos hs0 (mul_pos hk hr0)]
  have h10 : r < ‖h (Γ t₀ - (s : ℂ)*(I*v)) - ζ‖:=by
   have h28 : ‖h (Γ t₀ - (s : ℂ)*(I*v)) - z₀+((s*k*r : ℝ) : ℂ)*ζ‖ ≤
      (k*r / 2)*s:=by
    have h1 : (Γ t₀ - (s : ℂ)*(I*v)) - Γ t₀=-((s : ℂ)*(I*v)):=by ring
    rw [h32,h1,show (-((s : ℂ)*(I*v))) • c⁻¹=-(c⁻¹*((s : ℂ)*(I*v))) by
      rw [smul_eq_mul];ring,hm,sub_neg_eq_add,norm_neg,hsn,ha] at hom
    exact hom
   have hdecomp : -((((1+s*k)*r : ℝ) : ℂ)*ζ) =
      (h (Γ t₀ - (s : ℂ)*(I*v)) - ζ) -
        (h (Γ t₀ - (s : ℂ)*(I*v)) - z₀+((s*k*r : ℝ) : ℂ)*ζ):=by
    rw [hq];push_cast;ring
   have h29 : (1+s*k)*r ≤
      ‖h (Γ t₀ - (s : ℂ)*(I*v)) - ζ‖ +
        ‖h (Γ t₀ - (s : ℂ)*(I*v)) - z₀+((s*k*r : ℝ) : ℂ)*ζ‖:=by
    have hn : ‖-((((1+s*k)*r : ℝ) : ℂ)*ζ)‖=(1+s*k)*r:=by
      rw [norm_neg,norm_mul,norm_real,norm_eq_abs,
        abs_of_pos (mul_pos (by linarith [mul_pos hs0 hk]) hr0),hζ_norm,mul_one]
    rw [← hn,hdecomp];exact norm_sub_le _ _
   nlinarith [mul_pos hs0 (mul_pos hk hr0)]
  refine ⟨hpVh,hmVh,⟨hpB,by rwa [mem_ball,dist_eq_norm]⟩,
   ⟨hmB,by rw [mem_closedBall,dist_eq_norm,not_le];exact h10⟩⟩
 have hu : (𝓝[Ioi (0 : ℝ)] 0).NeBot:=nhdsGT_neBot 0
 obtain ⟨s,⟨hwp_nK,hwm_nK,hjump_s⟩,hpVh,hmVh,hpDr,hmEr⟩ :=
  (h20.and hR).exists
 let wp : ℂ:=Γ t₀+(s : ℂ)*(I*v)
 let wm : ℂ:=Γ t₀ - (s : ℂ)*(I*v)
 have hL : φ.e.symm wm∈f '' E_r:=by
  refine ⟨h wm,hmEr,?_⟩
  exact f.right_inv (by rw [ht];exact hmVh.2)
 have hD : φ.e.symm wp∈f '' D_r:=by
  refine ⟨h wp,hpDr,?_⟩
  exact f.right_inv (by rw [ht];exact hpVh.2)
 have hU : wm ∉ v3:=fun hwIn =>
  Set.disjoint_left.mp h3 hL ⟨wm,hwIn,rfl⟩
 have hI : L89 (fun t => Γ t - wm) 0 1=0:=by
  rcases hw_vals wm hwm_nK with h0 | he
  · exact h0
  · exact absurd ⟨hwm_nK,he⟩ hU
 have h14 : wp∈v3:=by
  rcases hw_vals wp hwp_nK with h0 | he
  ·
   exfalso
   dsimp only [wp,wm] at h0 hI
   rw [h0,hI] at hjump_s
   omega
  · exact ⟨hwp_nK,he⟩
 have h6 : f '' D_r⊆v2:=by
  intro x hxDr
  by_contra hx_nIn
  have h18 : x∈v0:=⟨hJ hxDr,hx_nIn⟩
  have hcov : f '' D_r⊆v2∪v0:=fun y hy => by
   by_cases h : y∈v2
   · exact Or.inl h
   · exact Or.inr ⟨hJ hy,h⟩
  obtain ⟨y,_,hy1,hy2⟩:=hj v2 v0 hd h8 hcov
   ⟨φ.e.symm wp,hD,⟨wp,h14,rfl⟩⟩
   ⟨x,hxDr,h18⟩
  exact hy2.2 hy1
 exact h6.trans (image_mono h4)
lemma L29 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G) (eJ : Circle ≃ₜ ↥(frontier G))
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  {m : ℕ} (Φ : Fin m→HoloChart X) (hcov : (⋃ i,(Φ i).quarterSource)=univ) :
  ∃ ρ₀ > 0,∀ {ζ : ℂ},ζ∈sphere (0 : ℂ) 1→∀ {ρ : ℝ},0 < ρ→ρ < ρ₀ →
   ∃ (r : ℝ) (_ : r∈Ioo 0 (1 / 2)) (i : Fin m) (a_r : X),
    a_r∈frontier G∩(Φ i).halfSource ∧
    f '' (ball (0 : ℂ) 1∩ball ζ r) ⊆
     (Φ i).e.symm '' ball ((Φ i).e a_r) ρ:=by
 have hw : f 0∈G:=by rw [← ht];exact f.map_source (by rw [hs];simp)
 have hq : ∀ i : Fin m,∃ ρ_i > 0,ρ_i ≤ 1 / 4∧∀ a∈frontier G∩(Φ i).halfSource,
   f 0 ∉ (Φ i).e.symm '' ball ((Φ i).e a) ρ_i:=by
  intro i
  by_cases hf0_s : f 0∈(Φ i).source
  ·
   have hl : IsOpen (ball (0 : ℂ) 1∩(Φ i).e.symm ⁻¹' G) :=
    ((Φ i).e.continuousOn_invFun.mono (by rw [(Φ i).target_eq])).isOpen_inter_preimage
     isOpen_ball hG
   have hmem : (Φ i).e (f 0) ∈
     ball (0 : ℂ) 1∩(Φ i).e.symm ⁻¹' G :=
    ⟨(Φ i).mem_ball_of_mem_source hf0_s,by rw [mem_preimage,(Φ i).left_inv hf0_s];exact hw⟩
   obtain ⟨r_i,hri_pos,hri_sub⟩:=Metric.isOpen_iff.mp hl _ hmem
   refine ⟨min r_i (1 / 4),lt_min hri_pos (by norm_num),min_le_right _ _,fun a ha hmem0 => ?_⟩
   obtain ⟨w,hw_ball,hw_eq⟩:=hmem0
   have ha_half:=ha.2.2;rw [mem_preimage,mem_ball,dist_zero_right] at ha_half
   rw [mem_ball,dist_eq_norm] at hw_ball
   have hw1 : w∈ball (0 : ℂ) 1:=by
    rw [mem_ball,dist_zero_right]
    have hz : min r_i (1 / 4) ≤ 1 / 4:=min_le_right _ _
    calc
       ‖w‖=‖(w - (Φ i).e a)+(Φ i).e a‖:=by ring_nf
     _ ≤ ‖w - (Φ i).e a‖+‖(Φ i).e a‖:=norm_add_le _ _
     _ < 1:=by linarith
   have hm : w=(Φ i).e (f 0):=by
    have h1:=congrArg (Φ i).e hw_eq
    rwa [(Φ i).right_inv hw1] at h1
   have h6 : (Φ i).e a ∈
     ball ((Φ i).e (f 0)) r_i:=by
    rw [mem_ball,dist_eq_norm,norm_sub_rev,← hm]
    exact lt_of_lt_of_le hw_ball (min_le_left _ _)
   have haG : a∈G:=by
    have h:=(hri_sub h6).2
    rwa [mem_preimage,(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2)] at h
   exact (hG.frontier_eq ▸ ha.1).2 haG
  ·
   refine ⟨1 / 4,by norm_num,le_rfl,fun a ha hmem0 => ?_⟩
   obtain ⟨w,hw_ball,hw_eq⟩:=hmem0
   have ha_half:=ha.2.2;rw [mem_preimage,mem_ball,dist_zero_right] at ha_half
   rw [mem_ball,dist_eq_norm] at hw_ball
   have hw1 : w∈ball (0 : ℂ) 1:=by
    rw [mem_ball,dist_zero_right]
    calc
       ‖w‖=‖(w - (Φ i).e a)+(Φ i).e a‖:=by ring_nf
     _ ≤ ‖w - (Φ i).e a‖+‖(Φ i).e a‖:=norm_add_le _ _
     _ < 1:=by linarith
   exact hf0_s (hw_eq ▸ (Φ i).symm_mem_source hw1)
 choose ρ_fn hρfn_pos hρfn_le hρfn_sep using hq
 have hn : 0 < m:=by
  by_contra hm0
  have hx : m=0:=Nat.eq_zero_of_not_pos hm0
  have hp : f 0∈⋃ i,(Φ i).quarterSource:=by rw [hcov];trivial
  obtain ⟨i,_⟩:=mem_iUnion.mp hp
  exact Fin.elim0 (hx ▸ i)
 have hne : (Finset.univ : Finset (Fin m)).Nonempty:=⟨⟨0,hn⟩,Finset.mem_univ _⟩
 let ρ₀ : ℝ:=min (1 / 4) (Finset.univ.inf' hne ρ_fn)
 have hc : 0 < ρ₀:=lt_min (by norm_num) ((Finset.lt_inf'_iff hne).mpr fun i _ => hρfn_pos i)
 refine ⟨ρ₀,hc,fun {ζ} hζ {ρ} hρ hρ_lt => ?_⟩
 have h8 : ‖ζ‖=1:=by simpa [mem_sphere,dist_zero_right] using hζ
 have h9 : ρ < 1 / 4:=lt_of_lt_of_le hρ_lt (min_le_left _ _)
 obtain ⟨ε_arc,hεarc_pos,harc⟩:=L36 eJ Φ hρ
 obtain ⟨r,hr_mem,i,β,a_r,b_r,ha,hb,hβ_Ioo,hβ_L,hβ_R,hβ_cont,hβ_inj,
   hβ_G,hβ_small,_⟩ :=
  L51 hG f hs ht hf hi Φ hcov hζ (lt_min hρ hεarc_pos) (by norm_num : (0 : ℝ) < 1 / 2)
 have hr0 : 0 < r:=hr_mem.1
 have hj : r < 1 / 2:=lt_of_lt_of_le hr_mem.2 (min_le_right _ _)
 have hα:=L57 hr0 (by linarith)
 set α:=L85 r
 have hg : f 0 ∉ (Φ i).e.symm '' ball ((Φ i).e a_r) ρ:=by
  intro hmem
  have hr : ρ ≤ ρ_fn i :=
   le_trans hρ_lt.le (le_trans (min_le_right _ _) (Finset.inf'_le ρ_fn (Finset.mem_univ i)))
  exact hρfn_sep i a_r ha (image_mono (ball_subset_ball hr) hmem)
 have h7 : (0 : ℝ)∈Ioo (-α) α:=⟨neg_lt_zero.mpr hα.1,hα.1⟩
 have hk : HasStrictDerivAt β
   (deriv ((Φ i).e ∘ f) (L88 ζ r 0)*(-ζ*(r : ℂ)*I)) 0:=by
  have hgi:=HoloChart.comp_biholo hG f hs ht hf hi (Φ i)
  have he : L88 ζ r 0∈ball (0 : ℂ) 1:=by
   have hv : (0 : ℝ)∈Icc (-Real.pi) Real.pi:=⟨by linarith [pi_pos],pi_pos.le⟩
   exact (L41 h8 hr0 (by linarith) hv).mpr h7
  have hgd:=(hgi.2.2.2.2 (L88 ζ r 0)
   ⟨he,(Φ i).halfSource_subset_source (hβ_Ioo 0 h7).1⟩).1
  have hcomp:=hgd.comp (0 : ℝ) (L31 ζ r 0)
  have hu : deriv ((Φ i).e ∘ f) (L88 ζ r 0) *
    (-ζ*(r : ℂ)*I*exp (((0 : ℝ) : ℂ)*I)) =
    deriv ((Φ i).e ∘ f) (L88 ζ r 0)*(-ζ*(r : ℂ)*I):=by
   simp
  rw [hu] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds h7] with θ hθ
  exact (hβ_Ioo θ hθ).2.symm
 have h3 : ∀ θ∈Ioo (-α) α,
   (Φ i).e.symm (β θ)∈f '' (ball (0 : ℂ) 1∩sphere ζ r):=by
  intro θ hθ
  rw [(hβ_Ioo θ hθ).2,(Φ i).left_inv ((Φ i).halfSource_subset_source (hβ_Ioo θ hθ).1)]
  refine ⟨L88 ζ r θ,?_,rfl⟩
  rw [← L55 h8 hr0 (by linarith)]
  exact ⟨θ,hθ,rfl⟩
 have h4 : ∀ θ∈Icc (-α) α,β θ∈ball ((Φ i).e a_r) ρ:=by
  intro θ hθ
  rw [mem_ball,dist_eq_norm]
  exact lt_of_lt_of_le (hβ_small θ hθ).1 (le_trans (min_le_left _ _) (min_le_left _ _))
 refine ⟨r,⟨hr0,hj⟩,i,a_r,ha,?_⟩
 by_cases hab : a_r=b_r
 ·
  let Γ : ℝ→ℂ:=fun t => β (-α+2*α*t)
  have hΓ_cont : ContinuousOn Γ (Icc 0 1) :=
   hβ_cont.comp (by fun_prop : ContinuousOn (fun t : ℝ => -α+2*α*t) (Icc 0 1))
    fun t ht => ⟨by nlinarith [ht.1,hα.1],by nlinarith [ht.2,hα.1]⟩
  have hΓ_loop : Γ 0=Γ 1:=by
   simp only [Γ,mul_zero,add_zero,mul_one,show -α+2*α=α by ring,hβ_L,hβ_R,hab]
  have hΓ_inj : InjOn Γ (Ico 0 1):=by
   intro t₁ ht₁ t₂ ht₂ heq
   by_cases h10 : t₁=0
   ·
    by_cases h20 : t₂=0
    · rw [h10,h20]
    ·
     exfalso
     have ht2_Ioo : -α+2*α*t₂∈Ioo (-α) α :=
      ⟨by nlinarith [lt_of_le_of_ne ht₂.1 (Ne.symm h20),hα.1],by nlinarith [ht₂.2,hα.1]⟩
     have hG2:=(hβ_G _ ht2_Ioo).2
     have hA : Γ t₁=(Φ i).e a_r:=by
      simp only [Γ,h10,mul_zero,add_zero,hβ_L]
     rw [hA] at heq
     have haG : a_r∈G:=by
      have:=congrArg (Φ i).e.symm heq
      rw [(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2)] at this
      rwa [this]
     exact (hG.frontier_eq ▸ ha.1).2 haG
   ·
    by_cases h20 : t₂=0
    ·
     exfalso
     have ht1_Ioo : -α+2*α*t₁∈Ioo (-α) α :=
      ⟨by nlinarith [lt_of_le_of_ne ht₁.1 (Ne.symm h10),hα.1],by nlinarith [ht₁.2,hα.1]⟩
     have hG1:=(hβ_G _ ht1_Ioo).2
     have hB : Γ t₂=(Φ i).e a_r:=by
      simp only [Γ,h20,mul_zero,add_zero,hβ_L]
     rw [hB] at heq
     have haG : a_r∈G:=by
      have:=congrArg (Φ i).e.symm heq
      rw [(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2)] at this
      rwa [← this]
     exact (hG.frontier_eq ▸ ha.1).2 haG
    ·
     have ht1_Ioo : -α+2*α*t₁∈Ioo (-α) α :=
      ⟨by nlinarith [lt_of_le_of_ne ht₁.1 (Ne.symm h10),hα.1],by nlinarith [ht₁.2,hα.1]⟩
     have ht2_Ioo : -α+2*α*t₂∈Ioo (-α) α :=
      ⟨by nlinarith [lt_of_le_of_ne ht₂.1 (Ne.symm h20),hα.1],by nlinarith [ht₂.2,hα.1]⟩
     have:=hβ_inj ht1_Ioo ht2_Ioo heq
     have hαne : α≠0:=hα.1.ne'
     nlinarith
  have hΓ_sd : HasStrictDerivAt Γ
    (deriv ((Φ i).e ∘ f) (L88 ζ r 0) *
     (-ζ*(r : ℂ)*I)*((2*α : ℝ) : ℂ)) (1 / 2):=by
   have hlin : HasStrictDerivAt (fun t : ℝ => -α+2*α*t) (2*α) (1 / 2):=by
    simpa using ((hasStrictDerivAt_id (1 / 2 : ℝ)).const_mul (2*α)).const_add (-α)
   have hmid : -α+2*α*(1 / 2 : ℝ)=0:=by ring
   have hβ_mid : HasStrictDerivAt β
     (deriv ((Φ i).e ∘ f) (L88 ζ r 0)*(-ζ*(r : ℂ)*I))
     (-α+2*α*(1 / 2 : ℝ)):=by rwa [hmid]
   have hcomp:=hβ_mid.scomp (1 / 2 : ℝ) hlin
   have hmul_eq : (2*α) • (deriv ((Φ i).e ∘ f) (L88 ζ r 0) *
      (-ζ*(r : ℂ)*I)) =
     deriv ((Φ i).e ∘ f) (L88 ζ r 0) *
      (-ζ*(r : ℂ)*I)*((2*α : ℝ) : ℂ):=by
    rw [real_smul];ring
   rw [hmul_eq] at hcomp
   exact hcomp
  refine L64 hG f hs ht hf hi (Φ i) hζ hr0 hj hρ h9
   (by linarith [hα.1] : 0 < 2*α) (by norm_num : (1 / 2 : ℝ)∈Ioo 0 1) ha.2
   hΓ_cont hΓ_loop hΓ_inj ?_ ?_ (hβ_Ioo 0 h7).1 ?_ hΓ_sd hg
  ·
   rintro _ ⟨t,ht,rfl⟩
   exact h4 _ ⟨by nlinarith [ht.1,hα.1],by nlinarith [ht.2,hα.1]⟩
  ·
   rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
   by_cases h0 : t=0
   ·
    right;subst h0;simp only [Γ,mul_zero,add_zero,hβ_L]
    rw [(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2)];exact ha.1
   ·
    by_cases h1 : t=1
    ·
     right;subst h1
     simp only [Γ,mul_one,show -α+2*α=α by ring,hβ_R]
     rw [(Φ i).left_inv ((Φ i).halfSource_subset_source hb.2)];exact hb.1
    ·
     left
     exact h3 _ ⟨by nlinarith [lt_of_le_of_ne ht.1 (Ne.symm h0),hα.1],
      by nlinarith [lt_of_le_of_ne ht.2 h1,hα.1]⟩
  · dsimp [Γ];rw [show -α+2*α*(1 / 2 : ℝ)=0 by ring,(hβ_Ioo 0 h7).2]
 ·
  have hd : ‖(Φ i).e a_r - (Φ i).e b_r‖ < ε_arc:=by
   have h1:=(hβ_small α (right_mem_Icc.mpr (by linarith [hα.1]))).1
   rw [hβ_R,norm_sub_rev] at h1
   exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))
  obtain ⟨σ,hσ_cont,hσ_inj,hσ0,hσ1,hσ_prop⟩:=harc i a_r b_r ha hb hab hd
  let Γ : ℝ→ℂ:=fun t =>
   if t ≤ 1 / 2 then β (-α+4*α*t) else σ (2*t - 1)
  have hΓ_cont : ContinuousOn Γ (Icc 0 1):=by
   have hU : Icc (0 : ℝ) 1=Icc 0 (1 / 2)∪Icc (1 / 2) 1:=by
    ext t;simp only [mem_Icc,mem_union];constructor <;> intro h
    ·
     rcases le_total t (1 / 2) with hle | hge
     · exact Or.inl ⟨h.1,hle⟩
     · exact Or.inr ⟨hge,h.2⟩
    · rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
   rw [hU]
   have h1 : ContinuousOn Γ (Icc 0 (1 / 2)) :=
    (hβ_cont.comp (by fun_prop : ContinuousOn (fun t : ℝ => -α+4*α*t) (Icc 0 (1 / 2)))
     fun t ht => ⟨by nlinarith [ht.1,hα.1],by nlinarith [ht.2,hα.1]⟩).congr
      fun t ht => by dsimp [Γ];rw [if_pos ht.2]
   have h2 : ContinuousOn Γ (Icc (1 / 2) 1) :=
    (hσ_cont.comp (by fun_prop : ContinuousOn (fun t : ℝ => 2*t - 1) (Icc (1 / 2) 1))
     fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩).congr fun t ht => by
      dsimp [Γ]
      split_ifs with hle
      ·
        have hy : t=1 / 2:=le_antisymm hle ht.1
        subst hy
        rw [show -α+4*α*(1 / 2 : ℝ)=α by ring,hβ_R,show 2*(1 / 2 : ℝ) - 1=0 by norm_num,hσ0]
      · rfl
   exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
  have hΓ_loop : Γ 0=Γ 1:=by
   dsimp [Γ];rw [if_pos (by norm_num),if_neg (by norm_num)]
   simp only [mul_zero,add_zero,hβ_L,show (2 : ℝ)*1 - 1=1 by norm_num,hσ1]
  have hΓ_inj : InjOn Γ (Ico 0 1):=by
   have h5 : ∀ t₁∈Ioo (0 : ℝ) (1 / 2),∀ s∈Icc (0 : ℝ) 1,
     β (-α+4*α*t₁)≠σ s:=by
    intro t₁ ht₁ s hs_s heq
    have ho : -α+4*α*t₁∈Ioo (-α) α :=
     ⟨by nlinarith [ht₁.1,hα.1],by nlinarith [ht₁.2,hα.1]⟩
    have hG1:=(hβ_G _ ho).2
    have hC:=(hσ_prop s hs_s).2.2
    rw [heq] at hG1
    exact (hG.frontier_eq ▸ hC).2 hG1
   intro t₁ ht₁ t₂ ht₂ heq
   by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
   ·
    dsimp [Γ] at heq;rw [if_pos h1,if_pos h2] at heq
    by_cases h10 : t₁=0
    ·
     subst h10;simp only [mul_zero,add_zero,hβ_L] at heq
     by_cases h20 : t₂=0
     · exact h20.symm
     ·
      by_cases h2h : t₂=1 / 2
      ·
        subst h2h;rw [show -α+4*α*(1 / 2 : ℝ)=α by ring,hβ_R] at heq
        have:=congrArg (Φ i).e.symm heq
        rw [(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2),
            (Φ i).left_inv ((Φ i).halfSource_subset_source hb.2)] at this
        exact absurd this hab
      ·
        exfalso
        exact h5 t₂ ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),lt_of_le_of_ne h2 h2h⟩
          1 (right_mem_Icc.mpr zero_le_one) (by rw [hσ1];exact heq.symm)
    ·
     by_cases h1h : t₁=1 / 2
     ·
      subst h1h;rw [show -α+4*α*(1 / 2 : ℝ)=α by ring,hβ_R] at heq
      by_cases h20 : t₂=0
      ·
        subst h20;simp only [mul_zero,add_zero,hβ_L] at heq
        have:=congrArg (Φ i).e.symm heq
        rw [(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2),
            (Φ i).left_inv ((Φ i).halfSource_subset_source hb.2)] at this
        exact absurd this.symm hab
      ·
        by_cases h2h : t₂=1 / 2
        · exact h2h.symm
        ·
          exfalso
          exact h5 t₂ ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),lt_of_le_of_ne h2 h2h⟩
            0 (left_mem_Icc.mpr zero_le_one) (by rw [hσ0];exact heq.symm)
     ·
      by_cases h20 : t₂=0
      ·
        subst h20;simp only [mul_zero,add_zero,hβ_L] at heq
        exact absurd (by rw [hσ1];exact heq)
          (h5 t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),lt_of_le_of_ne h1 h1h⟩
            1 (right_mem_Icc.mpr zero_le_one))
      ·
        by_cases h2h : t₂=1 / 2
        ·
          subst h2h;rw [show -α+4*α*(1 / 2 : ℝ)=α by ring,hβ_R] at heq
          exact absurd (by rw [hσ0];exact heq)
            (h5 t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),lt_of_le_of_ne h1 h1h⟩
              0 (left_mem_Icc.mpr zero_le_one))
        ·
          have:=hβ_inj
            ⟨by nlinarith [lt_of_le_of_ne ht₁.1 (Ne.symm h10),hα.1],
             by nlinarith [lt_of_le_of_ne h1 h1h,hα.1]⟩
            ⟨by nlinarith [lt_of_le_of_ne ht₂.1 (Ne.symm h20),hα.1],
             by nlinarith [lt_of_le_of_ne h2 h2h,hα.1]⟩ heq
          have hαne : α≠0:=hα.1.ne'
          nlinarith
   ·
    dsimp [Γ] at heq;rw [if_pos h1,if_neg h2] at heq
    have hs2 : 2*t₂ - 1∈Icc (0 : ℝ) 1:=⟨by linarith [not_le.mp h2],by linarith [ht₂.2]⟩
    by_cases h10 : t₁=0
    ·
     subst h10;simp only [mul_zero,add_zero,hβ_L] at heq
     have:=hσ_inj (right_mem_Icc.mpr zero_le_one) hs2 (by rw [hσ1];exact heq)
     linarith [ht₂.2]
    ·
     by_cases h1h : t₁=1 / 2
     ·
      subst h1h;rw [show -α+4*α*(1 / 2 : ℝ)=α by ring,hβ_R] at heq
      have:=hσ_inj (left_mem_Icc.mpr zero_le_one) hs2 (by rw [hσ0];exact heq)
      linarith [not_le.mp h2]
     ·
      exact absurd heq (h5 t₁
        ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),lt_of_le_of_ne h1 h1h⟩ (2*t₂ - 1) hs2)
   ·
    dsimp [Γ] at heq;rw [if_neg h1,if_pos h2] at heq
    have hs1 : 2*t₁ - 1∈Icc (0 : ℝ) 1:=⟨by linarith [not_le.mp h1],by linarith [ht₁.2]⟩
    by_cases h20 : t₂=0
    ·
     subst h20;simp only [mul_zero,add_zero,hβ_L] at heq
     have:=hσ_inj hs1 (right_mem_Icc.mpr zero_le_one) (by rw [hσ1];exact heq)
     linarith [ht₁.2]
    ·
     by_cases h2h : t₂=1 / 2
     ·
      subst h2h;rw [show -α+4*α*(1 / 2 : ℝ)=α by ring,hβ_R] at heq
      have:=hσ_inj hs1 (left_mem_Icc.mpr zero_le_one) (by rw [hσ0];exact heq)
      linarith [not_le.mp h1]
     ·
      exact absurd heq.symm (h5 t₂
        ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),lt_of_le_of_ne h2 h2h⟩ (2*t₁ - 1) hs1)
   ·
    dsimp [Γ] at heq;rw [if_neg h1,if_neg h2] at heq
    have:=hσ_inj ⟨by linarith [not_le.mp h1],by linarith [ht₁.2]⟩
     ⟨by linarith [not_le.mp h2],by linarith [ht₂.2]⟩ heq
    linarith
  have hΓ_sd : HasStrictDerivAt Γ
    (deriv ((Φ i).e ∘ f) (L88 ζ r 0) *
     (-ζ*(r : ℂ)*I)*((4*α : ℝ) : ℂ)) (1 / 4):=by
   have hlin : HasStrictDerivAt (fun t : ℝ => -α+4*α*t) (4*α) (1 / 4):=by
    simpa using ((hasStrictDerivAt_id (1 / 4 : ℝ)).const_mul (4*α)).const_add (-α)
   have hmid : -α+4*α*(1 / 4 : ℝ)=0:=by ring
   have hβ_mid : HasStrictDerivAt β
     (deriv ((Φ i).e ∘ f) (L88 ζ r 0)*(-ζ*(r : ℂ)*I))
     (-α+4*α*(1 / 4 : ℝ)):=by rwa [hmid]
   have hcomp:=hβ_mid.scomp (1 / 4 : ℝ) hlin
   have hmul_eq : (4*α) • (deriv ((Φ i).e ∘ f) (L88 ζ r 0) *
      (-ζ*(r : ℂ)*I)) =
     deriv ((Φ i).e ∘ f) (L88 ζ r 0) *
      (-ζ*(r : ℂ)*I)*((4*α : ℝ) : ℂ):=by
    rw [real_smul];ring
   rw [hmul_eq] at hcomp
   refine hcomp.congr_of_eventuallyEq ?_
   filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with t ht
   dsimp [Γ];rw [if_pos (mem_Iio.mp ht).le]
  refine L64 hG f hs ht hf hi (Φ i) hζ hr0 hj hρ h9
   (by linarith [hα.1] : 0 < 4*α) (by norm_num : (1 / 4 : ℝ)∈Ioo 0 1) ha.2
   hΓ_cont hΓ_loop hΓ_inj ?_ ?_ (hβ_Ioo 0 h7).1 ?_ hΓ_sd hg
  ·
   rintro _ ⟨t,ht,rfl⟩
   dsimp [Γ]
   split_ifs with hle
   · exact h4 _ ⟨by nlinarith [ht.1,hα.1],by nlinarith [hle,hα.1]⟩
   · exact (hσ_prop (2*t - 1) ⟨by linarith [not_le.mp hle],by linarith [ht.2]⟩).1
  ·
   rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
   dsimp [Γ]
   split_ifs with hle
   ·
    by_cases h0 : t=0
    ·
     right;subst h0;simp only [mul_zero,add_zero,hβ_L]
     rw [(Φ i).left_inv ((Φ i).halfSource_subset_source ha.2)];exact ha.1
    ·
     by_cases hh : t=1 / 2
     ·
      right;subst hh;rw [show -α+4*α*(1 / 2 : ℝ)=α by ring,hβ_R]
      rw [(Φ i).left_inv ((Φ i).halfSource_subset_source hb.2)];exact hb.1
     ·
      left
      exact h3 _ ⟨by nlinarith [lt_of_le_of_ne ht.1 (Ne.symm h0),hα.1],
        by nlinarith [lt_of_le_of_ne hle hh,hα.1]⟩
   ·
    right
    exact (hσ_prop (2*t - 1) ⟨by linarith [not_le.mp hle],by linarith [ht.2]⟩).2.2
  · dsimp [Γ];rw [if_pos (by norm_num),show -α+4*α*(1 / 4 : ℝ)=0 by ring,(hβ_Ioo 0 h7).2]
theorem L53 {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G) (eJ : Circle ≃ₜ ↥(frontier G))
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  {ζ : ℂ} (hζ : ζ∈sphere (0 : ℂ) 1) :
  ∃ p∈frontier G,Tendsto f (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 p):=by
 obtain ⟨m,Φ,hcov⟩:=L45 (X:=X)
 obtain ⟨ρ₀,hρ0_pos,hpocket⟩:=L29 hG eJ f hs ht hf hi Φ hcov
 have h4 : ‖ζ‖=1:=by simpa [mem_sphere,dist_zero_right] using hζ
 have hne : (𝓝[ball (0 : ℂ) 1] ζ).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_ball (0 : ℂ) one_ne_zero];exact sphere_subset_closedBall hζ)
 have h9 : (Filter.map f (𝓝[ball (0 : ℂ) 1] ζ)).NeBot:=hne.map f
 obtain ⟨p,_,hp_cl⟩:=isCompact_univ.exists_clusterPt (f:=Filter.map f (𝓝[ball (0 : ℂ) 1] ζ)) (by simp)
 have hh : Tendsto f (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 p):=by
  rw [_root_.tendsto_nhds]
  intro U hU hpU
  have hu : ∀ i : Fin m,∃ ρ_i > 0,ρ_i < 1 / 4 ∧
    ∀ a∈(Φ i).halfSource,
     p∈(Φ i).e.symm '' closedBall ((Φ i).e a) ρ_i →
     (Φ i).e.symm '' ball ((Φ i).e a) ρ_i⊆U:=by
   intro i
   by_cases hp_s : p∈(Φ i).source
   ·
    have h6 : IsOpen (ball (0 : ℂ) 1∩(Φ i).e.symm ⁻¹' U) :=
     ((Φ i).e.continuousOn_invFun.mono (by rw [(Φ i).target_eq])).isOpen_inter_preimage
      isOpen_ball hU
    have hr : (Φ i).e p ∈
      ball (0 : ℂ) 1∩(Φ i).e.symm ⁻¹' U :=
     ⟨(Φ i).mem_ball_of_mem_source hp_s,by rw [mem_preimage,(Φ i).left_inv hp_s];exact hpU⟩
    obtain ⟨δ,hδ_pos,hδ_sub⟩:=Metric.isOpen_iff.mp h6 _ hr
    refine ⟨min (δ / 3) (1 / 8),lt_min (by positivity) (by norm_num),
     lt_of_le_of_lt (min_le_right _ _) (by norm_num),fun a ha hp_in => ?_⟩
    obtain ⟨w_p,hwp_cb,hwp_eq⟩:=hp_in
    have ha_half : ‖(Φ i).e a‖ < 1 / 2:=by
     have:=ha.2;rwa [mem_preimage,mem_ball,dist_zero_right] at this
    have hwp_1 : w_p∈ball (0 : ℂ) 1:=by
     rw [mem_closedBall,dist_eq_norm] at hwp_cb
     rw [mem_ball,dist_zero_right]
     have : min (δ / 3) (1 / 8) ≤ 1 / 8:=min_le_right _ _
     calc
        ‖w_p‖=‖(w_p - (Φ i).e a)+(Φ i).e a‖:=by ring_nf
      _ ≤ ‖w_p - (Φ i).e a‖+‖(Φ i).e a‖:=norm_add_le _ _
      _ < 1:=by linarith
    have h8 : w_p=(Φ i).e p:=by
     have:=congrArg (Φ i).e hwp_eq
     rwa [(Φ i).right_inv hwp_1] at this
    rw [h8,mem_closedBall,dist_eq_norm] at hwp_cb
    rintro _ ⟨w,hw_b,rfl⟩
    rw [mem_ball,dist_eq_norm] at hw_b
    have hm : w∈ball ((Φ i).e p) δ:=by
     rw [mem_ball,dist_eq_norm]
     have : min (δ / 3) (1 / 8) ≤ δ / 3:=min_le_left _ _
     calc
        ‖w - (Φ i).e p‖
      =‖(w - (Φ i).e a) -
         ((Φ i).e p - (Φ i).e a)‖:=by ring_nf
      _ ≤ ‖w - (Φ i).e a‖ +
         ‖(Φ i).e p - (Φ i).e a‖:=norm_sub_le _ _
      _ < δ:=by linarith
    exact (hδ_sub hm).2
   ·
    refine ⟨1 / 8,by norm_num,by norm_num,fun a ha hp_in => ?_⟩
    exfalso
    obtain ⟨w_p,hwp_cb,hwp_eq⟩:=hp_in
    have ha_half : ‖(Φ i).e a‖ < 1 / 2:=by
     have:=ha.2;rwa [mem_preimage,mem_ball,dist_zero_right] at this
    have hwp_1 : w_p∈ball (0 : ℂ) 1:=by
     rw [mem_closedBall,dist_eq_norm] at hwp_cb
     rw [mem_ball,dist_zero_right]
     calc
        ‖w_p‖=‖(w_p - (Φ i).e a)+(Φ i).e a‖:=by ring_nf
      _ ≤ ‖w_p - (Φ i).e a‖+‖(Φ i).e a‖:=norm_add_le _ _
      _ < 1:=by linarith
    exact hp_s (hwp_eq ▸ (Φ i).symm_mem_source hwp_1)
  choose ρ_fn hρfn_pos hρfn_lt4 hρfn_sub using hu
  have hc : 0 < m:=by
   by_contra hm0
   have ho : m=0:=Nat.eq_zero_of_not_pos hm0
   have he : p∈⋃ i,(Φ i).quarterSource:=by rw [hcov];trivial
   obtain ⟨i,_⟩:=mem_iUnion.mp he
   exact Fin.elim0 (ho ▸ i)
  have hb : (Finset.univ : Finset (Fin m)).Nonempty:=⟨⟨0,hc⟩,Finset.mem_univ _⟩
  let ρ : ℝ:=min (ρ₀ / 2) (Finset.univ.inf' hb ρ_fn)
  have h7 : 0 < ρ:=lt_min (half_pos hρ0_pos) ((Finset.lt_inf'_iff hb).mpr fun i _ => hρfn_pos i)
  have h0 : ρ < ρ₀:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ0_pos)
  obtain ⟨r,hr_mem,i,a_r,ha,hsub_pock⟩:=hpocket hζ h7 h0
  have h3 : ρ ≤ ρ_fn i:=le_trans (min_le_right _ _) (Finset.inf'_le ρ_fn (Finset.mem_univ i))
  have h1 : IsClosed ((Φ i).e.symm ''
    closedBall ((Φ i).e a_r) ρ):=by
   have ha_half : ‖(Φ i).e a_r‖ < 1 / 2:=by
    have:=ha.2.2;rwa [mem_preimage,mem_ball,dist_zero_right] at this
   have hj : ContinuousOn (Φ i).e.symm
     (closedBall ((Φ i).e a_r) ρ) :=
    (Φ i).e.continuousOn_invFun.mono fun w hw => by
     rw [(Φ i).target_eq,mem_ball,dist_zero_right]
     rw [mem_closedBall,dist_eq_norm] at hw
     have hq : ρ < 1 / 4:=lt_of_le_of_lt h3 (hρfn_lt4 i)
     calc
        ‖w‖=‖(w - (Φ i).e a_r)+(Φ i).e a_r‖:=by ring_nf
      _ ≤ ‖w - (Φ i).e a_r‖+‖(Φ i).e a_r‖:=norm_add_le _ _
      _ < 1:=by linarith
   exact ((isCompact_closedBall _ _).image_of_continuousOn hj).isClosed
  have hn : p∈(Φ i).e.symm ''
    closedBall ((Φ i).e a_r) ρ:=by
   have h5 : (Φ i).e.symm ''
     closedBall ((Φ i).e a_r) ρ∈Filter.map f (𝓝[ball (0 : ℂ) 1] ζ):=by
    rw [Filter.mem_map]
    have h2 : ball (0 : ℂ) 1∩ball ζ r∈𝓝[ball (0 : ℂ) 1] ζ :=
     inter_mem_nhdsWithin (ball (0 : ℂ) 1) (Metric.ball_mem_nhds ζ hr_mem.1)
    filter_upwards [h2] with z hz
    exact image_mono Metric.ball_subset_closedBall (hsub_pock ⟨z,hz,rfl⟩)
   have hcl : p∈closure ((Φ i).e.symm ''
     closedBall ((Φ i).e a_r) ρ) :=
    hp_cl.mem_closure_of_mem _ h5
   rwa [h1.closure_eq] at hcl
  have hd : p∈(Φ i).e.symm ''
    closedBall ((Φ i).e a_r) (ρ_fn i) :=
   image_mono (closedBall_subset_closedBall h3) hn
  have hg : (Φ i).e.symm ''
    ball ((Φ i).e a_r) ρ⊆U :=
   (image_mono (ball_subset_ball h3)).trans (hρfn_sub i a_r ha.2 hd)
  filter_upwards [inter_mem_nhdsWithin (ball (0 : ℂ) 1) (Metric.ball_mem_nhds ζ hr_mem.1)] with z hz
  exact hg (hsub_pock ⟨z,hz,rfl⟩)
 have hk : p∈frontier G:=by
  rw [hG.frontier_eq]
  refine ⟨mem_closure_of_tendsto hh ?_,fun hpG => ?_⟩
  ·
   filter_upwards [self_mem_nhdsWithin] with z hz
   rw [← ht];exact f.map_source (by rw [hs];exact hz)
  ·
   have hfG : ContinuousOn f.symm G:=by rw [← ht];exact f.continuousOn_invFun
   have hl : Tendsto id (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 (f.symm p)):=by
    refine ((hfG.continuousAt (hG.mem_nhds hpG)).tendsto.comp hh).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact f.left_inv (by rw [hs];exact hz)
   have heq : f.symm p=ζ:=tendsto_nhds_unique hl (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
   have hp : ζ∈ball (0 : ℂ) 1:=by
    rw [← heq,← hs];exact f.map_target (by rw [ht];exact hpG)
   rw [mem_ball,dist_zero_right] at hp;linarith
 exact ⟨p,hk,hh⟩
theorem L1 {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G) (eJ : Circle ≃ₜ ↥(frontier G))
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target) :
  ∃ F : ↥(closedBall (0 : ℂ) 1)→↥(closure G),
   Continuous F∧Function.Surjective F ∧
   (∀ (z : ℂ) (hz : z∈ball (0 : ℂ) 1),(F ⟨z,ball_subset_closedBall hz⟩ : X)=f z) ∧
   (∀ (ζ : ℂ) (hζ : ζ∈sphere (0 : ℂ) 1),(F ⟨ζ,sphere_subset_closedBall hζ⟩ : X)∈frontier G):=by
 classical
 have h2 : ∀ z : ↥(closedBall (0 : ℂ) 1),
   ∃ p∈closure G,Tendsto f (𝓝[ball (0 : ℂ) 1] z.1) (𝓝 p) ∧
    (z.1∈ball (0 : ℂ) 1→p=f z.1)∧(z.1∈sphere (0 : ℂ) 1→p∈frontier G):=by
  intro ⟨z,hz⟩
  by_cases hzB : z∈ball (0 : ℂ) 1
  ·
   have hfB : ContinuousOn f (ball (0 : ℂ) 1):=by rw [← hs];exact f.continuousOn_toFun
   refine ⟨f z,subset_closure (by rw [← ht];exact f.map_source (by rw [hs];exact hzB)),
    (hfB.continuousAt (isOpen_ball.mem_nhds hzB)).tendsto.mono_left nhdsWithin_le_nhds,
    fun _ => rfl,fun hzS => by
     rw [mem_ball] at hzB;rw [mem_sphere] at hzS;linarith⟩
  ·
   have hzS : z∈sphere (0 : ℂ) 1:=by
    rw [mem_closedBall] at hz;rw [mem_ball,not_lt] at hzB;rw [mem_sphere];linarith
   obtain ⟨p,hp_fr,hp_lim⟩:=L53 hG eJ f hs ht hf hi hzS
   exact ⟨p,frontier_subset_closure hp_fr,hp_lim,fun h => absurd h hzB,fun _ => hp_fr⟩
 choose F_val hF_cl hF_lim hF_ball hF_sph using h2
 let F : ↥(closedBall (0 : ℂ) 1)→↥(closure G):=fun z => ⟨F_val z,hF_cl z⟩
 have h3 : Continuous F:=by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt,_root_.tendsto_nhds]
  intro U hU hz0U
  obtain ⟨C,hC_nhds,hC_closed,hC_sub⟩:=exists_mem_nhds_isClosed_subset (hU.mem_nhds hz0U)
  have h8:=hF_lim z₀
  have hev : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] z₀.1,f w∈interior C :=
   h8.eventually (interior_mem_nhds.mpr hC_nhds)
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at hev
  obtain ⟨δ,hδ_pos,hδ_sub⟩:=hev
  have ha : {z : ↥(closedBall (0 : ℂ) 1) | dist z z₀ < δ}∈𝓝 z₀ :=
   Metric.ball_mem_nhds z₀ hδ_pos
  filter_upwards [ha] with z hz
  apply hC_sub
  have h7 : F_val z∈closure C:=by
   have hc : (𝓝[ball (0 : ℂ) 1] z.1).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_ball (0 : ℂ) one_ne_zero];exact z.2)
   refine mem_closure_of_tendsto (hF_lim z) ?_
   have h5 : dist z.1 z₀.1 < δ:=hz
   filter_upwards [inter_mem_nhdsWithin (ball (0 : ℂ) 1)
    (Metric.ball_mem_nhds z.1 (sub_pos.mpr h5))] with w ⟨hwB,hw_ball⟩
   have hd : dist w z₀.1 < δ:=by
    rw [mem_ball] at hw_ball
    linarith [dist_triangle w z.1 z₀.1]
   exact interior_subset (hδ_sub hd hwB)
  rwa [hC_closed.closure_eq] at h7
 have h4 : Function.Surjective F:=by
  intro ⟨y,hy⟩
  have h1 : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
   isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have h0 : IsClosed (Subtype.val '' (F '' univ)) :=
   ((isCompact_univ.image h3).image continuous_subtype_val).isClosed
  have h6 : G⊆Subtype.val '' (F '' univ):=by
   intro x hxG
   have h9 : f.symm x∈ball (0 : ℂ) 1:=by
    rw [← hs];exact f.map_target (by rw [ht];exact hxG)
   refine ⟨F ⟨f.symm x,ball_subset_closedBall h9⟩,
    ⟨⟨f.symm x,ball_subset_closedBall h9⟩,mem_univ _,rfl⟩,?_⟩
   change F_val ⟨f.symm x,ball_subset_closedBall h9⟩=x
   rw [hF_ball ⟨f.symm x,ball_subset_closedBall h9⟩ h9]
   exact f.right_inv (by rw [ht];exact hxG)
  have hb : y∈Subtype.val '' (F '' univ) :=
   (closure_minimal h6 h0) hy
  obtain ⟨⟨y',hy'⟩,⟨z,_,hzF⟩,rfl⟩:=hb
  exact ⟨z,hzF⟩
 exact ⟨F,h3,h4,fun z hz => hF_ball ⟨z,ball_subset_closedBall hz⟩ hz,
  fun ζ hζ => hF_sph ⟨ζ,sphere_subset_closedBall hζ⟩ hζ⟩
end
section
open scoped Manifold Topology
open Set Metric Filter
theorem L23 {ψ : ℂ→ℂ} {c₀ v : ℂ} {r₀ r₁ r₂ : ℝ}
  (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₂_le : r₂ ≤ r₁) (hv : v≠0)
  (hψ_cont : ContinuousOn ψ (closedBall c₀ r₀))
  (hψ_lip : ∀ z∈closedBall c₀ r₀,∀ w∈closedBall c₀ r₀,
   ‖(ψ z - ψ w) - v*(z - w)‖ ≤ (1 / 4 : ℝ)*‖v‖*‖z - w‖)
  (hr₁_sub : ball (ψ c₀) r₁⊆ψ '' ball c₀ r₀)
  {α₀ : ℝ→ℂ} (hα0 : ContinuousOn α₀ (Icc 0 1)) (hinj0 : InjOn α₀ (Icc 0 1))
  (h0 : ‖α₀ 0 - c₀‖=r₀) (h1 : ‖α₀ 1 - c₀‖=r₀) (hint : ∀ t∈Ioo (0 : ℝ) 1,‖α₀ t - c₀‖ < r₀)
  {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
  (h0' : ‖ψ (α₀ a) - ψ c₀‖=r₁) (h1' : ‖ψ (α₀ b) - ψ c₀‖=r₁)
  (hint' : ∀ t∈Ioo a b,‖ψ (α₀ t) - ψ c₀‖ < r₁)
  (hc₀_on : c₀∈α₀ '' Ioo a b)
  (hout₂ : ∀ t∈Icc 0 a∪Icc b 1,ψ (α₀ t) ∉ ball (ψ c₀) r₂) :
  let α₁' : ℝ→ℂ:=fun s => ψ (α₀ (a+s*(b - a)))
  ∀ z∈ball c₀ r₀ \ (α₀ '' Icc 0 1),ψ z∈ball (ψ c₀) r₂ →
   (z∈L95 c₀ r₀ α₀↔ψ z∈L95 (ψ c₀) r₁ α₁') ∧
   (z∈L91 c₀ r₀ α₀↔ψ z∈L91 (ψ c₀) r₁ α₁'):=by
 intro α₁'
 have hf : ball (ψ c₀) r₂⊆ball (ψ c₀) r₁:=ball_subset_ball hr₂_le
 have hA : ∀ s∈Icc (0 : ℝ) 1,∀ z∈closedBall c₀ r₀,∀ w∈closedBall c₀ r₀,
   z≠w →
   ((1 - (s : ℂ))*(ψ c₀+v*(z - c₀))+(s : ℂ)*ψ z) ≠
   ((1 - (s : ℂ))*(ψ c₀+v*(w - c₀))+(s : ℂ)*ψ w):=by
  intro s hs z hz w hw hzw heq
  have hB : v*(z - w)+(s : ℂ)*((ψ z - ψ w) - v*(z - w))=0:=by linear_combination heq
  have hd : ‖v*(z - w)‖=‖(s : ℂ)*((ψ z - ψ w) - v*(z - w))‖:=by
   have hU : v*(z - w)=-((s : ℂ)*((ψ z - ψ w) - v*(z - w))):=by linear_combination hB
   calc
       ‖v*(z - w)‖=‖-((s : ℂ)*((ψ z - ψ w) - v*(z - w)))‖:=congrArg norm hU
    _=‖(s : ℂ)*((ψ z - ψ w) - v*(z - w))‖:=norm_neg _
  rw [norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_nonneg hs.1] at hd
  have hT:=hψ_lip z hz w hw
  have hS : 0 < ‖v‖*‖z - w‖:=mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr (sub_ne_zero.mpr hzw))
  have hQ : s*‖(ψ z - ψ w) - v*(z - w)‖ ≤ 1*((1 / 4)*‖v‖*‖z - w‖) :=
   mul_le_mul hs.2 hT (norm_nonneg _) zero_le_one
  linarith
 have hk : InjOn ψ (closedBall c₀ r₀):=fun z hz w hw heq => by
  by_contra hzw
  exact hA 1 (right_mem_Icc.mpr zero_le_one) z hz w hw hzw (by simp [heq])
 obtain ⟨hc0,hl0,_,hcb0,_⟩:=L74 hr₀ hα0 hinj0 h0 h1 hint
 set γ₀:=L90 c₀ r₀ α₀
 have ho : ∀ z∈ball c₀ r₀ \ (α₀ '' Icc 0 1),
   L89 (fun t => ψ (γ₀ t) - ψ z) 0 1=L89 (fun t => γ₀ t - z) 0 1:=by
  intro z ⟨hzB,hzα⟩
  have hO : z∈closedBall c₀ r₀:=ball_subset_closedBall hzB
  have hy : z ∉ γ₀ '' Icc 0 1:=by
   rintro ⟨t,ht,rfl⟩
   dsimp [γ₀,L90] at hzB ⊢
   by_cases hle : t ≤ 1 / 2
   ·
    dsimp only [γ₀,L90] at hzα;rw [if_pos hle] at hzα
    exact hzα ⟨2*t,⟨by linarith [ht.1],by linarith⟩,rfl⟩
   ·
    rw [if_neg hle] at hzB
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,
      norm_eq_abs,abs_of_pos hr₀,norm_exp_ofReal_mul_I,mul_one] at hzB
    linarith
  let H : ℝ × ℝ→ℂ:=fun p =>
   ((1 - (p.1 : ℂ))*(ψ c₀+v*(γ₀ p.2 - c₀))+(p.1 : ℂ)*ψ (γ₀ p.2)) -
   ((1 - (p.1 : ℂ))*(ψ c₀+v*(z - c₀))+(p.1 : ℂ)*ψ z)
  have hl : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1):=by
   have hj : ContinuousOn (fun p : ℝ × ℝ => γ₀ p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc0.comp continuous_snd.continuousOn fun _ hp => hp.2
   have hH : ContinuousOn (fun p : ℝ × ℝ => ψ (γ₀ p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hψ_cont.comp hj fun p hp => hcb0 ⟨p.2,hp.2,rfl⟩
   have h1 : ContinuousOn (fun p : ℝ × ℝ => (1 - (p.1 : ℂ))*(ψ c₀+v*(γ₀ p.2 - c₀)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub (Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
      (continuousOn_const.add (continuousOn_const.mul (hj.sub continuousOn_const)))
   have h2 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)*ψ (γ₀ p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul hH
   have h3 : ContinuousOn (fun p : ℝ × ℝ => (1 - (p.1 : ℂ))*(ψ c₀+v*(z - c₀))+(p.1 : ℂ)*ψ z)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1):=by fun_prop
   exact (h1.add h2).sub h3
  have hM : ∀ s∈Icc (0 : ℝ) 1,∀ t∈Icc (0 : ℝ) 1,H (s,t)≠0:=fun s hs t ht h0' =>
   hA s hs (γ₀ t) (hcb0 ⟨t,ht,rfl⟩) z hO (fun h => hy ⟨t,ht,h⟩) (sub_eq_zero.mp h0')
  have hP:=L54 zero_le_one hl hM (fun s _ => by dsimp [H];rw [hl0])
  have hH0 : (fun t => H (0,t))=fun t => v*(γ₀ t - z):=by ext t;dsimp [H];ring
  have hH1 : (fun t => H (1,t))=fun t => ψ (γ₀ t) - ψ z:=by ext t;dsimp [H];ring
  rw [hH0,hH1] at hP
  rw [← hP]
  have hcz : ContinuousOn (fun t => γ₀ t - z) (Icc 0 1):=hc0.sub continuousOn_const
  have hnz : ∀ t∈Icc (0 : ℝ) 1,γ₀ t - z≠0:=fun t ht h0' => hy ⟨t,ht,sub_eq_zero.mp h0'⟩
  rw [L81 zero_le_one continuousOn_const (fun _ _ => hv) rfl hcz hnz (by simp [hl0])]
  have hv0 : L89 (fun _ => v) 0 1=0 :=
   L22 zero_le_one continuousOn_const (fun _ _ => hv)
    continuousOn_const (fun _ _ => Complex.exp_log hv) rfl
  rw [hv0,zero_add]
 have h8 : ContinuousOn α₁' (Icc 0 1) :=
  hψ_cont.comp (hα0.comp (by fun_prop) fun s ⟨hs0,hs1⟩ => ⟨by nlinarith,by nlinarith⟩)
   fun s ⟨hs0,hs1⟩ => by
    rw [mem_closedBall,dist_eq_norm]
    exact (hint (a+s*(b - a)) ⟨by nlinarith,by nlinarith⟩).le
 have hc : InjOn α₁' (Icc 0 1):=by
  intro s₁ hs1 s₂ hs2 heq
  have hm1 : α₀ (a+s₁*(b - a))∈closedBall c₀ r₀:=by
   rw [mem_closedBall,dist_eq_norm];exact (hint _ ⟨by nlinarith [hs1.1],by nlinarith [hs1.2]⟩).le
  have hm2 : α₀ (a+s₂*(b - a))∈closedBall c₀ r₀:=by
   rw [mem_closedBall,dist_eq_norm];exact (hint _ ⟨by nlinarith [hs2.1],by nlinarith [hs2.2]⟩).le
  have h1':=hk hm1 hm2 heq
  have h2':=hinj0 ⟨by nlinarith [hs1.1],by nlinarith [hs1.2]⟩ ⟨by nlinarith [hs2.1],by nlinarith [hs2.2]⟩ h1'
  nlinarith
 have hr : ‖α₁' 0 - ψ c₀‖=r₁:=by simpa [α₁'] using h0'
 have hx : ‖α₁' 1 - ψ c₀‖=r₁:=by simpa [α₁'] using h1'
 have he : ∀ s∈Ioo (0 : ℝ) 1,‖α₁' s - ψ c₀‖ < r₁ :=
  fun s ⟨hs0,hs1⟩ => hint' (a+s*(b - a)) ⟨by nlinarith,by nlinarith⟩
 obtain ⟨hc2,hl2,_,_,_⟩:=L74 hr₁ h8 hc hr hx he
 have h6 : ContinuousOn (fun t => ψ (γ₀ t)) (Icc 0 1) :=
  hψ_cont.comp hc0 fun t ht => hcb0 ⟨t,ht,rfl⟩
 have h4 : ∀ w∈closedBall c₀ r₀,‖w - c₀‖=r₀→ψ w ∉ ball (ψ c₀) r₂:=by
  intro w hw hnw hmem
  obtain ⟨u,huB,hu_eq⟩:=hr₁_sub (hf hmem)
  have hwu : w=u:=hk hw (ball_subset_closedBall huB) hu_eq.symm
  rw [hwu] at hnw;rw [mem_ball,dist_eq_norm] at huB;linarith
 obtain ⟨C,hC⟩:=L9 h6 (by simp [hl0]) hc2 hl2
  (a₁:=a / 2) (b₁:=b / 2) (a₂:=0) (b₂:=1 / 2)
  (φ:=fun s => (a+(2*s)*(b - a)) / 2) (c₀:=ψ c₀) (r₀:=r₂)
  (by linarith) (by linarith) (by linarith) le_rfl (by norm_num) (by norm_num)
  (by fun_prop) (fun s ⟨hs0,hs1⟩ => ⟨by nlinarith,by nlinarith⟩) (by ring) (by ring)
  (fun s ⟨hs0,hs1⟩ => by
   dsimp [γ₀,L90,α₁']
   rw [if_pos (by nlinarith : (a+2*s*(b - a)) / 2 ≤ 1 / 2),if_pos hs1]
   congr 2;ring)
  (fun t ht => by
   rcases ht with ⟨ht0,hta⟩ | ⟨htb,ht1⟩
   ·
    dsimp [γ₀,L90];rw [if_pos (by linarith)]
    exact hout₂ (2*t) (Or.inl ⟨by linarith,by linarith⟩)
   ·
    by_cases hle : t ≤ 1 / 2
    ·
      dsimp [γ₀,L90];rw [if_pos hle]
      exact hout₂ (2*t) (Or.inr ⟨by linarith,by linarith⟩)
    ·
      apply h4 (γ₀ t) (hcb0 ⟨t,⟨by linarith,ht1⟩,rfl⟩)
      dsimp [γ₀,L90];rw [if_neg hle,add_sub_cancel_left,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos hr₀,norm_exp_ofReal_mul_I,mul_one])
  (fun t ht => by
   rcases ht with ⟨ht0,hta⟩ | ⟨htb,ht1⟩
   ·
    have hR : t=0:=le_antisymm hta ht0
    rw [hR];dsimp [L90,α₁']
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),mul_zero,zero_mul,add_zero]
    exact hout₂ a (Or.inl ⟨ha.le,le_rfl⟩)
   ·
    intro hmem
    have hJ:=hf hmem
    have hn : ‖L90 (ψ c₀) r₁ α₁' t - ψ c₀‖=r₁:=by
      dsimp [L90]
      split_ifs with hle
      ·
        have hteq : t=1 / 2:=le_antisymm hle htb
        rw [hteq,show (2 : ℝ)*(1 / 2)=1 by norm_num,hx]
      ·
        rw [add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs,abs_of_pos hr₁,
         norm_exp_ofReal_mul_I,mul_one]
    rw [mem_ball,dist_eq_norm] at hJ;linarith)
 have hq : L90 (ψ c₀) r₁ α₁' '' Icc 0 (1 / 2)=α₁' '' Icc 0 1:=by
  ext w;simp only [mem_image,mem_Icc]
  constructor
  ·
   rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
   exact ⟨2*t,⟨by linarith,by linarith⟩,by dsimp [L90];rw [if_pos ht1]⟩
  ·
   rintro ⟨s,⟨hs0,hs1⟩,rfl⟩
   exact ⟨s / 2,⟨by linarith,by linarith⟩,by
    dsimp [L90];rw [if_pos (by linarith)];congr 1;ring⟩
 have hg : α₁' '' Icc 0 1=(ψ ∘ α₀) '' Icc a b:=by
  ext w;simp only [mem_image,mem_Icc,α₁',Function.comp_apply]
  constructor
  · rintro ⟨s,⟨hs0,hs1⟩,rfl⟩;exact ⟨a+s*(b - a),⟨by nlinarith,by nlinarith⟩,rfl⟩
  ·
   rintro ⟨t,⟨ht1,ht2⟩,rfl⟩
   have hba : 0 < b - a:=sub_pos.mpr hab
   refine ⟨(t - a) / (b - a),⟨div_nonneg (sub_nonneg.mpr ht1) hba.le,(div_le_one hba).mpr (by linarith)⟩,?_⟩
   congr 2;rw [div_mul_cancel₀ _ hba.ne'];ring
 have hh:=L67 hr₀ hα0 hinj0 h0 h1 hint
 have hi:=L67 hr₁ h8 hc hr hx he
 have h7 : ∀ w∈ball (ψ c₀) r₂ \ (α₁' '' Icc 0 1),
   L89 (fun t => ψ (γ₀ t) - w) 0 1=1 ∨
   L89 (fun t => ψ (γ₀ t) - w) 0 1=0:=by
  intro w ⟨hwB,hwα1⟩
  obtain ⟨u,huB,rfl⟩:=hr₁_sub (hf hwB)
  have hD : u ∉ α₀ '' Icc 0 1:=by
   rintro ⟨t,ht,rfl⟩
   by_cases hmid : t∈Icc a b
   · exact hwα1 (hg.symm ▸ ⟨t,hmid,rfl⟩)
   ·
    simp only [mem_Icc,not_and_or,not_le] at hmid
    rcases hmid with hlt | hgt
    · exact hout₂ t (Or.inl ⟨ht.1,hlt.le⟩) hwB
    · exact hout₂ t (Or.inr ⟨hgt.le,ht.2⟩) hwB
  rw [ho u ⟨huB,hD⟩]
  have hG : u∈L95 c₀ r₀ α₀∪L91 c₀ r₀ α₀:=by
   rw [hh.2.2.2.2.2.1];exact ⟨huB,hD⟩
  rcases hG with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2
 have h5 : ψ c₀∈α₁' '' Ioo 0 1:=by
  obtain ⟨t,ht,hteq⟩:=hc₀_on
  have hba : 0 < b - a:=sub_pos.mpr hab
  refine ⟨(t - a) / (b - a),⟨div_pos (sub_pos.mpr ht.1) hba,(div_lt_one hba).mpr (by linarith [ht.2])⟩,?_⟩
  dsimp [α₁'];rw [div_mul_cancel₀ _ hba.ne'];convert congrArg ψ hteq using 2;ring
 have hC0 : C=0:=by
  have hF : ψ c₀∈closure (L95 (ψ c₀) r₁ α₁'):=hi.2.2.2.2.2.2.1 h5
  have hE : ψ c₀∈closure (L91 (ψ c₀) r₁ α₁'):=hi.2.2.2.2.2.2.2 h5
  obtain ⟨w1,hw1_b,hw1_l⟩:=_root_.mem_closure_iff.mp hF (ball (ψ c₀) r₂) isOpen_ball (mem_ball_self hr₂)
  obtain ⟨w0,hw0_b,hw0_r⟩:=_root_.mem_closure_iff.mp hE (ball (ψ c₀) r₂) isOpen_ball (mem_ball_self hr₂)
  have h1:=hC w1 (by rw [hq];exact ⟨hw1_b,hw1_l.1.2⟩)
  have h0':=hC w0 (by rw [hq];exact ⟨hw0_b,hw0_r.1.2⟩)
  have hI : L89 (fun t => L90 (ψ c₀) r₁ α₁' t - w1) 0 1=1:=hw1_l.2
  have hK : L89 (fun t => L90 (ψ c₀) r₁ α₁' t - w0) 0 1=0:=hw0_r.2
  rcases h7 w1 ⟨hw1_b,hw1_l.1.2⟩ with h1a | h1b <;>
   rcases h7 w0 ⟨hw0_b,hw0_r.1.2⟩ with h0a | h0b <;> omega
 intro z ⟨hzB,hzα0⟩ hψzB
 have h9 : ψ z ∉ α₁' '' Icc 0 1:=by
  rw [hg]
  rintro ⟨t,ht,hteq⟩
  have hm : α₀ t∈closedBall c₀ r₀:=by
   rw [mem_closedBall,dist_eq_norm]
   exact (hint t ⟨by linarith [ht.1],by linarith [ht.2]⟩).le
  exact hzα0 ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,hk hm (ball_subset_closedBall hzB) hteq⟩
 have hu:=hC (ψ z) (by rw [hq];exact ⟨hψzB,h9⟩)
 have hL:=ho z ⟨hzB,hzα0⟩
 dsimp [γ₀] at hu hL
 have hN : L89 (fun t => L90 c₀ r₀ α₀ t - z) 0 1 =
   L89 (fun t => L90 (ψ c₀) r₁ α₁' t - ψ z) 0 1:=by omega
 simp only [L95,L91,mem_ofPred_eq,Set.mem_sdiff]
 exact ⟨⟨fun h => ⟨⟨hf hψzB,h9⟩,hN.symm.trans h.2⟩,
      fun h => ⟨⟨hzB,hzα0⟩,hN.trans h.2⟩⟩,
     ⟨fun h => ⟨⟨hf hψzB,h9⟩,hN.symm.trans h.2⟩,
      fun h => ⟨⟨hzB,hzα0⟩,hN.trans h.2⟩⟩⟩
structure LocalCollar {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {G : Set X} (eJ : Circle ≃ₜ ↥(frontier G)) where
 φ : HoloChart X
 c : ℂ
 r₁ : ℝ
 r₂ : ℝ
 a : ℝ
 b : ℝ
 hr₁ : 0 < r₁
 hr₂ : 0 < r₂
 hr₂_lt : r₂ < r₁
 hcb_sub : closedBall c r₁⊆ball (0 : ℂ) 1
 hab : a < b
 hba_lt : b - a < 2*Real.pi
 harc_src : ∀ θ∈Icc a b,(eJ (Circle.exp θ) : X)∈φ.source
 h0 : ‖φ.e (eJ (Circle.exp a) : X) - c‖=r₁
 h1 : ‖φ.e (eJ (Circle.exp b) : X) - c‖=r₁
 hint : ∀ θ∈Ioo a b,‖φ.e (eJ (Circle.exp θ) : X) - c‖ < r₁
 hc_on : ∃ θ₀∈Ioo a b,φ.e (eJ (Circle.exp θ₀) : X)=c
 hout : ∀ θ : ℝ,(∀ k : ℤ,θ+k*(2*Real.pi) ∉ Ioo a b) →
  (eJ (Circle.exp θ) : X) ∉ φ.e.symm '' ball c r₂
namespace LocalCollar
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {G : Set X} {eJ : Circle ≃ₜ ↥(frontier G)}
noncomputable def α (C : LocalCollar eJ) (s : ℝ) : ℂ :=
 C.φ.e (eJ (Circle.exp (C.a+s*(C.b - C.a))) : X)
def B (C : LocalCollar eJ) : Set X:=C.φ.e.symm '' ball C.c C.r₂
def B_half (C : LocalCollar eJ) : Set X:=C.φ.e.symm '' ball C.c (C.r₂ / 2)
def Spos (C : LocalCollar eJ) : Set X :=
 C.φ.e.symm '' (L95 C.c C.r₁ C.α∩ball C.c C.r₂)
def Sneg (C : LocalCollar eJ) : Set X :=
 C.φ.e.symm '' (L91 C.c C.r₁ C.α∩ball C.c C.r₂)
lemma ball_sub_one (C : LocalCollar eJ) : ball C.c C.r₁⊆ball (0 : ℂ) 1 :=
 ball_subset_closedBall.trans C.hcb_sub
lemma ball2_sub_ball1 (C : LocalCollar eJ) : ball C.c C.r₂⊆ball C.c C.r₁ :=
 ball_subset_ball C.hr₂_lt.le
lemma α_cont (C : LocalCollar eJ) : ContinuousOn C.α (Icc 0 1):=by
 have he : Continuous (fun s : ℝ => (eJ (Circle.exp (C.a+s*(C.b - C.a))) : X)) :=
  continuous_subtype_val.comp (eJ.continuous.comp (Circle.exp.continuous.comp (by fun_prop)))
 exact C.φ.e.continuousOn_toFun.comp he.continuousOn fun s hs =>
  C.harc_src _ ⟨by nlinarith [hs.1,C.hab],by nlinarith [hs.2,C.hab]⟩
lemma α_inj (C : LocalCollar eJ) : InjOn C.α (Icc 0 1):=by
 intro s₁ hs₁ s₂ hs₂ heq
 have h2:=C.harc_src (C.a+s₁*(C.b - C.a)) ⟨by nlinarith [hs₁.1,C.hab],by nlinarith [hs₁.2,C.hab]⟩
 have h1:=C.harc_src (C.a+s₂*(C.b - C.a)) ⟨by nlinarith [hs₂.1,C.hab],by nlinarith [hs₂.2,C.hab]⟩
 have hx : (eJ (Circle.exp (C.a+s₁*(C.b - C.a))) : X) =
   (eJ (Circle.exp (C.a+s₂*(C.b - C.a))) : X):=by
  have:=congrArg C.φ.e.symm heq
  dsimp only [α] at this
  rwa [C.φ.left_inv h2,C.φ.left_inv h1] at this
 have hce : exp (((C.a+s₁*(C.b - C.a) : ℝ) : ℂ)*I) =
   exp (((C.a+s₂*(C.b - C.a) : ℝ) : ℂ)*I):=by
  have:=congrArg Subtype.val (eJ.injective (Subtype.ext hx))
  rwa [Circle.coe_exp,Circle.coe_exp] at this
 have hlt : |(C.a+s₁*(C.b - C.a)) - (C.a+s₂*(C.b - C.a))| < 2*Real.pi:=by
  have h3 : (C.a+s₁*(C.b - C.a)) - (C.a+s₂*(C.b - C.a))=(s₁ - s₂)*(C.b - C.a):=by ring
  rw [h3,abs_mul,abs_of_pos (sub_pos.mpr C.hab)]
  have h0 : |s₁ - s₂| ≤ 1:=abs_le.mpr ⟨by linarith [hs₁.1,hs₂.2],by linarith [hs₁.2,hs₂.1]⟩
  calc
    |s₁ - s₂| * (C.b - C.a) ≤ 1*(C.b - C.a):=mul_le_mul_of_nonneg_right h0 (sub_pos.mpr C.hab).le
   _ < 2*Real.pi:=by linarith [C.hba_lt]
 have h4:=L17 hce hlt
 have h6 : C.b - C.a≠0:=(sub_pos.mpr C.hab).ne'
 have h5 : (s₁ - s₂)*(C.b - C.a)=0:=by linarith
 rcases mul_eq_zero.mp h5 with h | h
 · linarith
 · exact absurd h h6
lemma α_0 (C : LocalCollar eJ) : ‖C.α 0 - C.c‖=C.r₁:=by simpa [α] using C.h0
lemma α_1 (C : LocalCollar eJ) : ‖C.α 1 - C.c‖=C.r₁:=by simpa [α] using C.h1
lemma α_int (C : LocalCollar eJ) : ∀ s∈Ioo (0 : ℝ) 1,‖C.α s - C.c‖ < C.r₁ :=
 fun s hs => C.hint _ ⟨by nlinarith [hs.1,C.hab],by nlinarith [hs.2,C.hab]⟩
lemma isOpen_symm_image (C : LocalCollar eJ) {U : Set ℂ} (hU : IsOpen U) (hsub : U⊆ball (0 : ℂ) 1) :
  IsOpen (C.φ.e.symm '' U):=by
 have heq : C.φ.e.symm '' U=C.φ.source∩C.φ.e ⁻¹' U:=by
  ext x;simp only [mem_image,mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨w,hw,rfl⟩;exact ⟨C.φ.symm_mem_source (hsub hw),by rwa [C.φ.right_inv (hsub hw)]⟩
  · rintro ⟨hx,hxw⟩;exact ⟨C.φ.e x,hxw,C.φ.left_inv hx⟩
 rw [heq]
 exact C.φ.e.continuousOn_toFun.isOpen_inter_preimage C.φ.isOpen_source hU
lemma isOpen_B_half (C : LocalCollar eJ) : IsOpen C.B_half :=
 C.isOpen_symm_image isOpen_ball
  ((ball_subset_ball (by linarith [C.hr₂])).trans (C.ball2_sub_ball1.trans C.ball_sub_one))
lemma closure_B_half_sub_B [T2Space X] (C : LocalCollar eJ) : closure C.B_half⊆C.B:=by
 have h0 : closedBall C.c (C.r₂ / 2)⊆ball C.c C.r₂ :=
  Metric.closedBall_subset_ball (by linarith [C.hr₂])
 have h1 : IsClosed (C.φ.e.symm '' closedBall C.c (C.r₂ / 2)):=by
  have h2 : ContinuousOn C.φ.e.symm (closedBall C.c (C.r₂ / 2)) :=
   C.φ.e.continuousOn_invFun.mono fun w hw => by
    rw [C.φ.target_eq];exact C.ball_sub_one (C.ball2_sub_ball1 (h0 hw))
  exact ((isCompact_closedBall _ _).image_of_continuousOn h2).isClosed
 exact (closure_minimal (image_mono Metric.ball_subset_closedBall) h1).trans (image_mono h0)
lemma isOpen_Spos (C : LocalCollar eJ) : IsOpen C.Spos:=by
 have hs:=L67 C.hr₁ C.α_cont C.α_inj C.α_0 C.α_1 C.α_int
 exact C.isOpen_symm_image (hs.1.inter isOpen_ball) (inter_subset_right.trans (C.ball2_sub_ball1.trans C.ball_sub_one))
lemma isOpen_Sneg (C : LocalCollar eJ) : IsOpen C.Sneg:=by
 have hs:=L67 C.hr₁ C.α_cont C.α_inj C.α_0 C.α_1 C.α_int
 exact C.isOpen_symm_image (hs.2.2.1.inter isOpen_ball) (inter_subset_right.trans (C.ball2_sub_ball1.trans C.ball_sub_one))
lemma frontier_inter_B (C : LocalCollar eJ) :
  frontier G∩C.B=C.φ.e.symm '' (C.α '' Ioo 0 1∩ball C.c C.r₂):=by
 ext x;simp only [mem_inter_iff,mem_image,B]
 constructor
 ·
  rintro ⟨hxfr,w,hw2,rfl⟩
  let u : Circle:=eJ.symm ⟨C.φ.e.symm w,hxfr⟩
  let θ:=Complex.arg (u : ℂ)
  have h3 : Circle.exp θ=u:=by
   apply Subtype.ext;rw [Circle.coe_exp]
   have h:=Complex.norm_mul_exp_arg_mul_I (u : ℂ)
   rwa [mem_sphere_zero_iff_norm.mp u.2,ofReal_one,one_mul] at h
  have h5 : ∃ k : ℤ,θ+k*(2*Real.pi)∈Ioo C.a C.b:=by
   by_contra hnot;push Not at hnot
   have h7:=C.hout θ hnot
   apply h7
   rw [h3];simp only [u,Homeomorph.apply_symm_apply]
   exact ⟨w,hw2,rfl⟩
  obtain ⟨k,hk⟩:=h5
  have h0 : Circle.exp (θ+k*(2*Real.pi))=u:=by
   rw [← h3];apply Subtype.ext;simp only [Circle.coe_exp]
   have h1 : ((θ+k*(2*Real.pi) : ℝ) : ℂ)*I =
    (θ : ℂ)*I+k*(2*Real.pi*I):=by push_cast;ring
   rw [h1,exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hba : 0 < C.b - C.a:=sub_pos.mpr C.hab
  let s : ℝ:=(θ+k*(2*Real.pi) - C.a) / (C.b - C.a)
  have h4 : s∈Ioo (0 : ℝ) 1 :=
   ⟨div_pos (sub_pos.mpr hk.1) hba,(div_lt_one hba).mpr (by linarith [hk.2])⟩
  have h2 : C.α s=w:=by
   dsimp [α,s]
   rw [div_mul_cancel₀ _ hba.ne',add_sub_cancel,h0]
   simp only [u,Homeomorph.apply_symm_apply]
   exact C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2))
  exact ⟨w,⟨⟨s,h4,h2⟩,hw2⟩,rfl⟩
 ·
  rintro ⟨w,⟨⟨s,hs,rfl⟩,hw2⟩,rfl⟩
  have h6:=C.harc_src (C.a+s*(C.b - C.a)) ⟨by nlinarith [hs.1,C.hab],by nlinarith [hs.2,C.hab]⟩
  refine ⟨?_,C.α s,hw2,rfl⟩
  dsimp [α];rw [C.φ.left_inv h6]
  exact (eJ _).2
lemma Spos_union_Sneg (C : LocalCollar eJ) : C.Spos∪C.Sneg=C.B \ frontier G:=by
 have hs:=L67 C.hr₁ C.α_cont C.α_inj C.α_0 C.α_1 C.α_int
 have h3:=hs.2.2.2.2.2.1
 ext x;simp only [mem_union,Set.mem_sdiff,Spos,Sneg,B,mem_image,mem_inter_iff]
 constructor
 ·
  rintro (⟨w,⟨hwL,hw2⟩,rfl⟩ | ⟨w,⟨hwR,hw2⟩,rfl⟩)
  ·
   refine ⟨⟨w,hw2,rfl⟩,fun hfr => ?_⟩
   have hmem : C.φ.e.symm w∈frontier G∩C.B:=⟨hfr,w,hw2,rfl⟩
   rw [C.frontier_inter_B] at hmem
   obtain ⟨w',⟨⟨s,hs',rfl⟩,hw2'⟩,heq⟩:=hmem
   have hww' : C.α s=w:=by
    have:=congrArg C.φ.e heq
    rwa [C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2')),
       C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2))] at this
   exact hwL.1.2 ⟨s,Ioo_subset_Icc_self hs',hww'⟩
  ·
   refine ⟨⟨w,hw2,rfl⟩,fun hfr => ?_⟩
   have hmem : C.φ.e.symm w∈frontier G∩C.B:=⟨hfr,w,hw2,rfl⟩
   rw [C.frontier_inter_B] at hmem
   obtain ⟨w',⟨⟨s,hs',rfl⟩,hw2'⟩,heq⟩:=hmem
   have hww' : C.α s=w:=by
    have:=congrArg C.φ.e heq
    rwa [C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2')),
       C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2))] at this
   exact hwR.1.2 ⟨s,Ioo_subset_Icc_self hs',hww'⟩
 ·
  rintro ⟨⟨w,hw2,rfl⟩,hnfr⟩
  have h1 : w ∉ C.α '' Icc 0 1:=by
   rintro ⟨s,hs',rfl⟩
   by_cases hs0 : s=0
   · subst hs0;have:=C.α_0;rw [mem_ball,dist_eq_norm] at hw2;linarith [C.hr₂_lt]
   ·
    by_cases hs1 : s=1
    · subst hs1;have:=C.α_1;rw [mem_ball,dist_eq_norm] at hw2;linarith [C.hr₂_lt]
    ·
     have h2 : s∈Ioo (0 : ℝ) 1:=⟨lt_of_le_of_ne hs'.1 (Ne.symm hs0),lt_of_le_of_ne hs'.2 hs1⟩
     have hmem : C.φ.e.symm (C.α s)∈frontier G∩C.B:=by
      rw [C.frontier_inter_B];exact ⟨C.α s,⟨⟨s,h2,rfl⟩,hw2⟩,rfl⟩
     exact hnfr hmem.1
  have h0 : w∈L95 C.c C.r₁ C.α∪L91 C.c C.r₁ C.α:=by
   rw [h3];exact ⟨C.ball2_sub_ball1 hw2,h1⟩
  rcases h0 with hL | hR
  · exact Or.inl ⟨w,⟨hL,hw2⟩,rfl⟩
  · exact Or.inr ⟨w,⟨hR,hw2⟩,rfl⟩
lemma disjoint_Spos_Sneg (C : LocalCollar eJ) : Disjoint C.Spos C.Sneg:=by
 have hs:=L67 C.hr₁ C.α_cont C.α_inj C.α_0 C.α_1 C.α_int
 rw [Set.disjoint_left]
 rintro _ ⟨w₁,⟨hw1L,hw12⟩,rfl⟩ ⟨w₂,⟨hw2R,hw22⟩,heq⟩
 have hww : w₁=w₂:=by
  have:=congrArg C.φ.e heq.symm
  rwa [C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw12)),
   C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw22))] at this
 exact Set.disjoint_left.mp hs.2.2.2.2.1 hw1L (hww ▸ hw2R)
end LocalCollar
lemma L52 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] {G : Set X} (eJ : Circle ≃ₜ ↥(frontier G))
  (φ : HoloChart X) {x₀ : X} (hx₀ : x₀∈frontier G) (hx₀_s : x₀∈φ.source)
  {R : ℝ} (hR : 0 < R) (hR_sub : closedBall (φ.e x₀) R⊆ball (0 : ℂ) 1) :
  ∃ C : LocalCollar eJ,C.φ=φ∧C.c=φ.e x₀∧C.r₁ ≤ R∧x₀∈C.B_half:=by
 let u₀ : Circle:=eJ.symm ⟨x₀,hx₀⟩
 let θ₀ : ℝ:=Complex.arg (u₀ : ℂ)
 have hp : Circle.exp θ₀=u₀:=by
  apply Subtype.ext;rw [Circle.coe_exp]
  have h:=Complex.norm_mul_exp_arg_mul_I (u₀ : ℂ)
  rwa [mem_sphere_zero_iff_norm.mp u₀.2,ofReal_one,one_mul] at h
 let v0 : ℝ→X:=fun θ => (eJ (Circle.exp θ) : X)
 have ho : Continuous v0 :=
  continuous_subtype_val.comp (eJ.continuous.comp Circle.exp.continuous)
 have hB : v0 θ₀=x₀:=by simp [v0,hp,u₀]
 have hantip_ne : v0 (θ₀+Real.pi)≠x₀:=by
  intro heq
  have h1:=congrArg Subtype.val (eJ.injective (Subtype.ext (heq.trans hB.symm)))
  rw [Circle.coe_exp,Circle.coe_exp] at h1
  have h2 : exp (((θ₀+Real.pi : ℝ) : ℂ)*I)=-(u₀ : ℂ):=by
   rw [ofReal_add,add_mul,exp_add,Complex.exp_pi_mul_I,← Circle.coe_exp,hp];ring
  have h3 : exp ((θ₀ : ℂ)*I)=(u₀ : ℂ):=by rw [← Circle.coe_exp,hp]
  rw [h2,h3] at h1
  have hK : (u₀ : ℂ)=0:=by linear_combination -h1 / 2
  have hn:=mem_sphere_zero_iff_norm.mp u₀.2
  rw [hK,norm_zero] at hn;norm_num at hn
 have hb : ∃ r₁ > 0,r₁ ≤ R∧v0 (θ₀+Real.pi) ∉ φ.e.symm ''
   closedBall (φ.e x₀) r₁:=by
  by_cases ha_s : v0 (θ₀+Real.pi)∈φ.source
  ·
   have hz : φ.e (v0 (θ₀+Real.pi))≠φ.e x₀:=by
    intro h;apply hantip_ne
    have:=congrArg φ.e.symm h
    rwa [φ.left_inv ha_s,φ.left_inv hx₀_s] at this
   let r₁:=min R (‖φ.e (v0 (θ₀+Real.pi)) - φ.e x₀‖ / 2)
   refine ⟨r₁,lt_min hR (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))),min_le_left _ _,?_⟩
   rintro ⟨w,hw_cb,hw_eq⟩
   have hw1 : w∈ball (0 : ℂ) 1:=hR_sub (closedBall_subset_closedBall (min_le_left _ _) hw_cb)
   have hweq : w=φ.e (v0 (θ₀+Real.pi)):=by
    have:=congrArg φ.e hw_eq
    rwa [φ.right_inv hw1] at this
   rw [hweq,mem_closedBall,dist_eq_norm] at hw_cb
   have hy : r₁ ≤ ‖φ.e (v0 (θ₀+Real.pi)) - φ.e x₀‖ / 2 :=
    min_le_right _ _
   have hL:=norm_pos_iff.mpr (sub_ne_zero.mpr hz)
   linarith
  ·
   refine ⟨R,hR,le_rfl,?_⟩
   rintro ⟨w,hw_cb,hw_eq⟩
   exact ha_s (hw_eq ▸ φ.symm_mem_source (hR_sub hw_cb))
 obtain ⟨r₁,hr₁_pos,hr₁_le,hantip_out⟩:=hb
 have hg : closedBall (φ.e x₀) r₁⊆ball (0 : ℂ) 1 :=
  (closedBall_subset_closedBall hr₁_le).trans hR_sub
 let U₁ : Set X:=φ.e.symm '' ball (φ.e x₀) r₁
 have hh : U₁=φ.source∩φ.e ⁻¹' ball (φ.e x₀) r₁:=by
  ext x;simp only [U₁,mem_image,mem_inter_iff,mem_preimage]
  constructor
  ·
   rintro ⟨w,hw,rfl⟩
   have hw1:=hg (ball_subset_closedBall hw)
   exact ⟨φ.symm_mem_source hw1,by rwa [φ.right_inv hw1]⟩
  · rintro ⟨hx,hxw⟩;exact ⟨φ.e x,hxw,φ.left_inv hx⟩
 have h7 : IsOpen U₁:=by
  rw [hh]
  exact φ.e.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source isOpen_ball
 have h6 : x₀∈U₁:=⟨φ.e x₀,mem_ball_self hr₁_pos,φ.left_inv hx₀_s⟩
 have h5 : IsClosed (φ.e.symm '' closedBall (φ.e x₀) r₁):=by
  have hF : ContinuousOn φ.e.symm (closedBall (φ.e x₀) r₁) :=
   φ.e.continuousOn_invFun.mono fun w hw => by rw [φ.target_eq];exact hg hw
  exact ((isCompact_closedBall _ _).image_of_continuousOn hF).isClosed
 have h8 : v0 (θ₀ - Real.pi)=v0 (θ₀+Real.pi):=by
  dsimp [v0];congr 2;apply Subtype.ext;simp only [Circle.coe_exp]
  have h1 : ((θ₀+Real.pi : ℝ) : ℂ)*I =
    ((θ₀ - Real.pi : ℝ) : ℂ)*I+2*Real.pi*I:=by push_cast;ring
  rw [h1,exp_add,Complex.exp_two_pi_mul_I,mul_one]
 let SL : Set ℝ:={θ∈Icc (θ₀ - Real.pi) θ₀ | v0 θ ∉ U₁}
 let SR : Set ℝ:={θ∈Icc θ₀ (θ₀+Real.pi) | v0 θ ∉ U₁}
 have hC : SL.Nonempty :=
  ⟨θ₀ - Real.pi,⟨le_rfl,by linarith [pi_pos]⟩,fun h =>
   hantip_out (h8 ▸ image_mono ball_subset_closedBall h)⟩
 have hu : SR.Nonempty :=
  ⟨θ₀+Real.pi,⟨by linarith [pi_pos],le_rfl⟩,fun h =>
   hantip_out (image_mono ball_subset_closedBall h)⟩
 have hv : IsClosed SL:=isClosed_Icc.inter (h7.isClosed_compl.preimage ho)
 have ht : IsClosed SR:=isClosed_Icc.inter (h7.isClosed_compl.preimage ho)
 let a : ℝ:=sSup SL
 let b : ℝ:=sInf SR
 have hA : a∈SL:=hv.csSup_mem hC ⟨θ₀,fun _ h => h.1.2⟩
 have hD : b∈SR:=ht.csInf_mem hu ⟨θ₀,fun _ h => h.1.1⟩
 have hd : a < θ₀:=lt_of_le_of_ne hA.1.2 (fun h => hA.2 (h ▸ hB.symm ▸ h6))
 have he : θ₀ < b:=lt_of_le_of_ne hD.1.1 (fun h => hD.2 (h ▸ hB.symm ▸ h6))
 have hH : θ₀ - Real.pi < a:=by
  refine lt_of_le_of_ne hA.1.1 fun heq => ?_
  have hr : ContinuousAt v0 (θ₀ - Real.pi):=ho.continuousAt
  have hnot : v0 (θ₀ - Real.pi) ∉ φ.e.symm ''
    closedBall (φ.e x₀) r₁:=h8 ▸ hantip_out
  obtain ⟨δ,hδ,hδ_sub⟩:=Metric.mem_nhds_iff.mp
   (hr.preimage_mem_nhds (h5.isOpen_compl.mem_nhds hnot))
  let t':=min θ₀ (θ₀ - Real.pi+δ / 2)
  have hs : t'∈SL:=⟨⟨le_min (by linarith [pi_pos]) (by linarith),
   min_le_left _ _⟩,fun hU => by
    have ht'_ball : t'∈ball (θ₀ - Real.pi) δ:=by
     rw [mem_ball,dist_eq,abs_lt]
     have : t' ≤ θ₀ - Real.pi+δ / 2:=min_le_right _ _
     have : θ₀ - Real.pi ≤ t':=le_min (by linarith [pi_pos]) (by linarith)
     exact ⟨by linarith,by linarith⟩
    exact hδ_sub ht'_ball (image_mono ball_subset_closedBall hU)⟩
  have hle : t' ≤ a:=le_csSup ⟨θ₀,fun _ h => h.1.2⟩ hs
  rw [← heq] at hle
  have hlt : θ₀ - Real.pi < t':=lt_min (by linarith [pi_pos]) (by linarith)
  linarith
 have hI : b < θ₀+Real.pi:=by
  refine lt_of_le_of_ne hD.1.2 fun heq => ?_
  obtain ⟨δ,hδ,hδ_sub⟩:=Metric.mem_nhds_iff.mp
   (ho.continuousAt.preimage_mem_nhds (h5.isOpen_compl.mem_nhds hantip_out))
  let t':=max θ₀ (θ₀+Real.pi - δ / 2)
  have hE : t'∈SR:=⟨⟨le_max_left _ _,by linarith [pi_pos,max_le (by linarith [pi_pos] : θ₀ ≤ θ₀+Real.pi) (by linarith : θ₀+Real.pi - δ / 2 ≤ θ₀+Real.pi)]⟩,fun hU => by
    have ht'_ball : t'∈ball (θ₀+Real.pi) δ:=by
     rw [mem_ball,dist_eq,abs_lt]
     have : θ₀+Real.pi - δ / 2 ≤ t':=le_max_right _ _
     have : t' ≤ θ₀+Real.pi:=max_le (by linarith [pi_pos]) (by linarith)
     exact ⟨by linarith,by linarith⟩
    exact hδ_sub ht'_ball (image_mono ball_subset_closedBall hU)⟩
  have hge : b ≤ t':=csInf_le ⟨θ₀,fun _ h => h.1.1⟩ hE
  rw [heq] at hge
  have hgt : t' < θ₀+Real.pi:=max_lt (by linarith [pi_pos]) (by linarith)
  linarith
 have hq : ∀ θ∈Ioo a b,v0 θ∈U₁:=by
  intro θ ⟨h1,h2⟩
  by_contra hnot
  rcases le_total θ θ₀ with hle | hge
  ·
   have hmem : θ∈SL:=⟨⟨by linarith [hH],hle⟩,hnot⟩
   have:=le_csSup ⟨θ₀,fun _ h => h.1.2⟩ hmem
   linarith
  ·
   have hmem : θ∈SR:=⟨⟨hge,by linarith [hI]⟩,hnot⟩
   have:=csInf_le ⟨θ₀,fun _ h => h.1.1⟩ hmem
   linarith
 have hj : ∀ θ∈Icc a b,v0 θ∈φ.e.symm ''
   closedBall (φ.e x₀) r₁:=by
  intro θ hθ
  have hcl : θ∈closure (Ioo a b):=by rw [closure_Ioo (lt_trans hd he).ne];exact hθ
  have hmem : v0 θ∈closure (φ.e.symm '' closedBall (φ.e x₀) r₁):=by
   rw [_root_.mem_closure_iff]
   intro V hV hmemV
   obtain ⟨δ,hδ,hδ_sub⟩:=Metric.mem_nhds_iff.mp (ho.continuousAt.preimage_mem_nhds (hV.mem_nhds hmemV))
   obtain ⟨θ',hθ'B,hθ'Ioo⟩:=_root_.mem_closure_iff.mp hcl (ball θ δ) isOpen_ball (mem_ball_self hδ)
   exact ⟨v0 θ',hδ_sub hθ'B,image_mono ball_subset_closedBall (hq θ' hθ'Ioo)⟩
  rwa [h5.closure_eq] at hmem
 have hN : ∀ θ∈Icc a b,v0 θ∈φ.source:=fun θ hθ => by
  obtain ⟨w,hw,hw_eq⟩:=hj θ hθ
  exact hw_eq ▸ φ.symm_mem_source (hg hw)
 have hi : ‖φ.e (v0 a) - φ.e x₀‖=r₁ ∧
   ‖φ.e (v0 b) - φ.e x₀‖=r₁:=by
  constructor
  ·
   obtain ⟨w,hw_cb,hw_eq⟩:=hj a (left_mem_Icc.mpr (lt_trans hd he).le)
   have hweq : φ.e (v0 a)=w:=by rw [← hw_eq,φ.right_inv (hg hw_cb)]
   rw [hweq];rw [mem_closedBall,dist_eq_norm] at hw_cb
   refine le_antisymm hw_cb (le_of_not_gt fun hlt => hA.2 ⟨w,by rwa [mem_ball,dist_eq_norm],hw_eq⟩)
  ·
   obtain ⟨w,hw_cb,hw_eq⟩:=hj b (right_mem_Icc.mpr (lt_trans hd he).le)
   have hweq : φ.e (v0 b)=w:=by rw [← hw_eq,φ.right_inv (hg hw_cb)]
   rw [hweq];rw [mem_closedBall,dist_eq_norm] at hw_cb
   refine le_antisymm hw_cb (le_of_not_gt fun hlt => hD.2 ⟨w,by rwa [mem_ball,dist_eq_norm],hw_eq⟩)
 let v1 : Set X:=v0 '' (Icc (θ₀ - Real.pi) a∪Icc b (θ₀+Real.pi))
 have h0 : IsClosed v1 :=
  ((isCompact_Icc.union isCompact_Icc).image ho).isClosed
 have h4 : x₀ ∉ v1:=by
  rintro ⟨θ,hθ,hθ_eq⟩
  have hce : exp ((θ : ℂ)*I)=exp ((θ₀ : ℂ)*I):=by
   have:=congrArg Subtype.val (eJ.injective (Subtype.ext (hθ_eq.trans hB.symm)))
   rwa [Circle.coe_exp,Circle.coe_exp] at this
  rcases hθ with ⟨h1,h2⟩ | ⟨h1,h2⟩
  ·
   by_cases hpi : θ=θ₀ - Real.pi
   · rw [hpi,h8] at hθ_eq;exact hantip_ne hθ_eq
   ·
    have hlt : |θ - θ₀| < 2*Real.pi:=abs_lt.mpr ⟨by linarith [lt_of_le_of_ne h1 (Ne.symm hpi),pi_pos],by linarith [hd,pi_pos]⟩
    have:=L17 hce hlt;linarith [hd]
  ·
   by_cases hpi : θ=θ₀+Real.pi
   · rw [hpi] at hθ_eq;exact hantip_ne hθ_eq
   ·
    have hlt : |θ - θ₀| < 2*Real.pi:=abs_lt.mpr ⟨by linarith [he,pi_pos],by linarith [lt_of_le_of_ne h2 hpi,pi_pos]⟩
    have:=L17 hce hlt;linarith [he]
 have h9 : IsOpen (ball (0 : ℂ) 1∩φ.e.symm ⁻¹' v1ᶜ) :=
  (φ.e.continuousOn_invFun.mono (by rw [φ.target_eq])).isOpen_inter_preimage
   isOpen_ball h0.isOpen_compl
 have hm : φ.e x₀∈ball (0 : ℂ) 1∩φ.e.symm ⁻¹' v1ᶜ :=
  ⟨φ.mem_ball_of_mem_source hx₀_s,by rw [mem_preimage,φ.left_inv hx₀_s];exact h4⟩
 obtain ⟨δ₂,hδ₂_pos,hδ₂_sub⟩:=Metric.isOpen_iff.mp h9 _ hm
 let r₂ : ℝ:=min (r₁ / 2) δ₂
 have ha : 0 < r₂:=lt_min (half_pos hr₁_pos) hδ₂_pos
 have hk : r₂ < r₁:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
 have hO : ∀ θ : ℝ,(∀ k : ℤ,θ+k*(2*Real.pi) ∉ Ioo a b) →
   v0 θ ∉ φ.e.symm '' ball (φ.e x₀) r₂:=by
  intro θ hnot ⟨w,hw2,hw_eq⟩
  let k : ℤ:=⌊(θ₀+Real.pi - θ) / (2*Real.pi)⌋
  let θ' : ℝ:=θ+k*(2*Real.pi)
  have hM : (0 : ℝ) < 2*Real.pi:=by positivity
  have hf : θ'∈Icc (θ₀ - Real.pi) (θ₀+Real.pi):=by
   have hfl:=Int.floor_le ((θ₀+Real.pi - θ) / (2*Real.pi))
   have hlt:=Int.lt_floor_add_one ((θ₀+Real.pi - θ) / (2*Real.pi))
   have h1 : (k : ℝ)*(2*Real.pi) ≤ θ₀+Real.pi - θ:=(le_div_iff₀ hM).mp hfl
   have h2 : θ₀+Real.pi - θ < ((k : ℝ)+1)*(2*Real.pi):=(div_lt_iff₀ hM).mp hlt
   exact ⟨by dsimp [θ'];linarith,by dsimp [θ'];linarith⟩
  have hG : v0 θ'=v0 θ:=by
   dsimp [v0,θ'];congr 2;apply Subtype.ext;simp only [Circle.coe_exp]
   have h1 : ((θ+k*(2*Real.pi) : ℝ) : ℂ)*I =
     (θ : ℂ)*I+k*(2*Real.pi*I):=by push_cast;ring
   rw [h1,exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hl : θ'∈Icc (θ₀ - Real.pi) a∪Icc b (θ₀+Real.pi):=by
   have hJ:=hnot k
   simp only [mem_Ioo,not_and_or,not_lt] at hJ
   rcases hJ with hle | hge
   · exact Or.inl ⟨hf.1,hle⟩
   · exact Or.inr ⟨hge,hf.2⟩
  have hc : φ.e.symm w∈v1 :=
   ⟨θ',hl,hG.trans hw_eq.symm⟩
  exact (hδ₂_sub (ball_subset_ball (min_le_right _ _) hw2)).2 hc
 refine ⟨⟨φ,φ.e x₀,r₁,r₂,a,b,hr₁_pos,ha,hk,hg,
  lt_trans hd he,by linarith,hN,hi.1,hi.2,
  fun θ hθ => by
   have h:=hh ▸ hq θ hθ
   have h2:=h.2;rwa [mem_preimage,mem_ball,dist_eq_norm] at h2,
  ⟨θ₀,⟨hd,he⟩,by change φ.e (v0 θ₀)=_;rw [hB]⟩,hO⟩,rfl,rfl,hr₁_le,?_⟩
 exact ⟨φ.e x₀,mem_ball_self (half_pos ha),φ.left_inv hx₀_s⟩
lemma L27 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] {G : Set X} {eJ : Circle ≃ₜ ↥(frontier G)}
  (C C' : LocalCollar eJ) (hφ : C'.φ=C.φ)
  {y : X} (hy : y∈frontier G) (hyB : y∈C.B) (_hyB' : y∈C'.B)
  (hc' : C'.c=C.φ.e y) (hball_sub : ball C'.c C'.r₁⊆ball C.c C.r₁) :
  ∃ W : Set X,IsOpen W∧y∈W∧W⊆C.B∩C'.B ∧
   C.Spos∩W=C'.Spos∩W∧C.Sneg∩W=C'.Sneg∩W:=by
 have hc : y∈frontier G∩C.B:=⟨hy,hyB⟩
 rw [C.frontier_inter_B] at hc
 obtain ⟨w_y,⟨⟨s_y,hs_y,rfl⟩,hwy2⟩,hwy_eq⟩:=hc
 have hA : y∈C.φ.source:=by
  rw [← hwy_eq];exact C.φ.symm_mem_source (C.ball_sub_one (C.ball2_sub_ball1 hwy2))
 have hr : C.α s_y=C.φ.e y:=by
  rw [← hwy_eq,C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hwy2))]
 obtain ⟨θ_y',hθy'_Ioo,hθy'_eq⟩:=C'.hc_on
 have he : (eJ (Circle.exp θ_y') : X)∈C.φ.source:=hφ ▸ C'.harc_src θ_y' (Ioo_subset_Icc_self hθy'_Ioo)
 have hv : (eJ (Circle.exp θ_y') : X)=y:=by
  have h1 : C'.φ.e (eJ (Circle.exp θ_y') : X)=C.φ.e y :=
   hθy'_eq.trans hc'
  rw [hφ] at h1
  have:=congrArg C.φ.e.symm h1
  rwa [C.φ.left_inv he,C.φ.left_inv hA] at this
 let θ_y : ℝ:=C.a+s_y*(C.b - C.a)
 have hg : θ_y∈Ioo C.a C.b:=⟨by nlinarith [hs_y.1,C.hab],by nlinarith [hs_y.2,C.hab]⟩
 have hH : (eJ (Circle.exp θ_y) : X)=y:=by
  have hT:=C.harc_src θ_y (Ioo_subset_Icc_self hg)
  have:=congrArg C.φ.e.symm hr
  dsimp only [LocalCollar.α] at this
  rwa [C.φ.left_inv hT,C.φ.left_inv hA] at this
 have hce : exp ((θ_y' : ℂ)*I)=exp ((θ_y : ℂ)*I):=by
  have:=congrArg Subtype.val (eJ.injective (Subtype.ext (hv.trans hH.symm)))
  rwa [Circle.coe_exp,Circle.coe_exp] at this
 rw [Complex.exp_eq_exp_iff_exists_int] at hce
 obtain ⟨k,hk⟩:=hce
 have hE : θ_y' - θ_y=(k : ℝ)*(2*Real.pi):=by
  have him:=congrArg Complex.im hk
  simp only [mul_im,add_im,ofReal_re,ofReal_im,
   I_re,I_im,Complex.intCast_re,Complex.intCast_im,
   Complex.re_ofNat,Complex.im_ofNat,mul_re] at him
  linarith
 let a' : ℝ:=C'.a - k*(2*Real.pi)
 let b' : ℝ:=C'.b - k*(2*Real.pi)
 have hI : a' < b':=by dsimp [a',b'];linarith [C'.hab]
 have hi : θ_y∈Ioo a' b':=⟨by dsimp [a'];linarith [hθy'_Ioo.1],by dsimp [b'];linarith [hθy'_Ioo.2]⟩
 have hq : ∀ θ : ℝ,Circle.exp (θ+k*(2*Real.pi))=Circle.exp θ:=fun θ => by
  apply Subtype.ext;simp only [Circle.coe_exp]
  have h1 : ((θ+k*(2*Real.pi) : ℝ) : ℂ)*I =
    (θ : ℂ)*I+k*(2*Real.pi*I):=by push_cast;ring
  rw [h1,exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
 have hF : C.a ≤ a':=by
  by_contra hlt;push Not at hlt
  have hmem : C.a+k*(2*Real.pi)∈Ioo C'.a C'.b :=
   ⟨by dsimp [a'] at hlt;linarith,by linarith [hg.1,hi.2]⟩
  have h1:=C'.hint _ hmem
  rw [hφ,hq] at h1
  have h2 : C.φ.e (eJ (Circle.exp C.a) : X)∈ball C.c C.r₁ :=
   hball_sub (by rwa [mem_ball,dist_eq_norm])
  rw [mem_ball,dist_eq_norm] at h2;linarith [C.h0]
 have hw : b' ≤ C.b:=by
  by_contra hlt;push Not at hlt
  have hmem : C.b+k*(2*Real.pi)∈Ioo C'.a C'.b :=
   ⟨by linarith [hg.2,hi.1],by dsimp [b'] at hlt;linarith⟩
  have h1:=C'.hint _ hmem
  rw [hφ,hq] at h1
  have h2 : C.φ.e (eJ (Circle.exp C.b) : X)∈ball C.c C.r₁ :=
   hball_sub (by rwa [mem_ball,dist_eq_norm])
  rw [mem_ball,dist_eq_norm] at h2;linarith [C.h1]
 have h3 : C'.c∈ball C.c C.r₂:=by rwa [hc',← hr]
 obtain ⟨δ_w,hδw_pos,hδw_sub⟩:=Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) C'.c
  ⟨h3,mem_ball_self C'.hr₂⟩
 let v0 : ℝ:=min δ_w C'.r₂
 have h8 : 0 < v0:=lt_min hδw_pos C'.hr₂
 have h7 : ball C'.c v0⊆ball C.c C.r₂∩ball C'.c C'.r₂ :=
  (ball_subset_ball (min_le_left _ _)).trans hδw_sub
 have h5 : v0 ≤ C'.r₁:=le_trans (min_le_right _ _) C'.hr₂_lt.le
 have hba : 0 < C.b - C.a:=sub_pos.mpr C.hab
 let s_a : ℝ:=(a' - C.a) / (C.b - C.a)
 let s_b : ℝ:=(b' - C.a) / (C.b - C.a)
 have hR : 0 ≤ s_a:=div_nonneg (sub_nonneg.mpr hF) hba.le
 have hS : s_a < s_b:=div_lt_div_of_pos_right (sub_lt_sub_right hI C.a) hba
 have hK : s_b ≤ 1:=(div_le_one hba).mpr (by linarith)
 obtain ⟨hc1,hl1,_,_,_⟩:=L74 C.hr₁ C.α_cont C.α_inj C.α_0 C.α_1 C.α_int
 obtain ⟨hc2,hl2,_,_,_⟩:=L74 C'.hr₁ C'.α_cont C'.α_inj C'.α_0 C'.α_1 C'.α_int
 have h6 : ∀ t∈Icc (0 : ℝ) s_a∪Icc s_b 1,C.α t ∉ ball C'.c v0:=by
  intro t ht hmem
  have hG : C.α t∈ball C'.c C'.r₂:=(h7 hmem).2
  let θ:=C.a+t*(C.b - C.a)
  have hC : (eJ (Circle.exp θ) : X)∈C.φ.source:=by
   apply C.harc_src
   rcases ht with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact ⟨by nlinarith,by nlinarith⟩
  have ha : (eJ (Circle.exp θ) : X)∈C'.φ.e.symm '' ball C'.c C'.r₂:=by
   rw [hφ];exact ⟨C.α t,hG,C.φ.left_inv hC⟩
  apply C'.hout θ _ ha
  intro m hm
  have h4 : θ ∉ Ioo a' b':=by
   simp only [mem_Ioo,not_and_or,not_lt]
   rcases ht with ⟨_,h2⟩ | ⟨h1,_⟩
   · left;dsimp [θ,s_a] at *;nlinarith [div_mul_cancel₀ (a' - C.a) hba.ne']
   · right;dsimp [θ,s_b] at *;nlinarith [div_mul_cancel₀ (b' - C.a) hba.ne']
  have hb : θ+(m - k : ℤ)*(2*Real.pi)∈Ioo a' b':=by
   push_cast;dsimp [a',b'];exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have hQ : m=k:=by
   by_contra hne
   have hO : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)|:=by
    rw [← Int.cast_abs];exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
   have hf : 2*Real.pi ≤ |(θ+(m - k : ℤ)*(2*Real.pi)) - θ|:=by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : (0 : ℝ) < 2*Real.pi)]
    nlinarith [pi_pos]
   have hl : θ∈Icc C.a C.b:=by
    rcases ht with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact ⟨by nlinarith,by nlinarith⟩
   have ho : θ+(m - k : ℤ)*(2*Real.pi)∈Icc C.a C.b :=
    ⟨by linarith [hF,hb.1],by linarith [hw,hb.2]⟩
   have hj : |(θ+(m - k : ℤ)*(2*Real.pi)) - θ| < 2*Real.pi:=by
    rw [abs_lt];constructor <;> linarith [hl.1,hl.2,ho.1,ho.2,C.hba_lt]
   linarith
  rw [hQ,sub_self,Int.cast_zero,zero_mul,add_zero] at hb
  exact h4 hb
 have hd : ∀ s∈Icc (0 : ℝ) 1,C.α (s_a+s*(s_b - s_a))=C'.α s:=by
  intro s _
  dsimp [LocalCollar.α]
  rw [hφ]
  congr 3
  have hP : C.a+(s_a+s*(s_b - s_a))*(C.b - C.a) =
    C'.a+s*(C'.b - C'.a) - k*(2*Real.pi):=by
   dsimp [s_a,s_b,a',b'];field_simp [hba.ne'];ring
  rw [hP]
  have h1:=hq (C'.a+s*(C'.b - C'.a) - k*(2*Real.pi))
  rw [sub_add_cancel] at h1
  exact h1.symm
 obtain ⟨C_diff,hC_diff⟩:=L9 hc1 hl1 hc2 hl2
  (a₁:=s_a / 2) (b₁:=s_b / 2) (a₂:=0) (b₂:=1 / 2)
  (φ:=fun s => (s_a+(2*s)*(s_b - s_a)) / 2) (c₀:=C'.c) (r₀:=v0)
  (by linarith) (by linarith) (by linarith) le_rfl (by norm_num) (by norm_num)
  (by fun_prop) (fun s ⟨hs0,hs1⟩ => ⟨by nlinarith,by nlinarith⟩) (by ring) (by ring)
  (fun s ⟨hs0,hs1⟩ => by
   dsimp [L90]
   rw [if_pos (by nlinarith : (s_a+2*s*(s_b - s_a)) / 2 ≤ 1 / 2),if_pos hs1]
   rw [show 2*((s_a+2*s*(s_b - s_a)) / 2)=s_a+(2*s)*(s_b - s_a) by ring]
   exact hd (2*s) ⟨by linarith,by linarith⟩)
  (fun t ht => by
   rcases ht with ⟨ht0,hta⟩ | ⟨htb,ht1⟩
   ·
    dsimp [L90];rw [if_pos (by linarith)]
    exact h6 (2*t) (Or.inl ⟨by linarith,by linarith⟩)
   ·
    by_cases hle : t ≤ 1 / 2
    ·
     dsimp [L90];rw [if_pos hle]
     exact h6 (2*t) (Or.inr ⟨by linarith,by linarith⟩)
    ·
     intro hmem
     have hJ : L90 C.c C.r₁ C.α t∈ball C.c C.r₁:=C.ball2_sub_ball1 (h7 hmem).1
     have hn : ‖L90 C.c C.r₁ C.α t - C.c‖=C.r₁:=by
      dsimp [L90];rw [if_neg hle,add_sub_cancel_left,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos C.hr₁,norm_exp_ofReal_mul_I,mul_one]
     rw [mem_ball,dist_eq_norm] at hJ;linarith)
  (fun t ht => by
   rcases ht with ⟨ht0,hta⟩ | ⟨htb,ht1⟩
   ·
    have hN : t=0:=le_antisymm hta ht0
    rw [hN];dsimp [L90]
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),mul_zero]
    intro hmem
    have hmem1:=ball_subset_ball h5 hmem
    rw [mem_ball,dist_eq_norm,C'.α_0] at hmem1;linarith
   ·
    intro hmem
    have hmem1:=ball_subset_ball h5 hmem
    have hn : ‖L90 C'.c C'.r₁ C'.α t - C'.c‖=C'.r₁:=by
     dsimp [L90]
     split_ifs with hle
     ·
      have hteq : t=1 / 2:=le_antisymm hle htb
      rw [hteq,show (2 : ℝ)*(1 / 2)=1 by norm_num,C'.α_1]
     ·
      rw [add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs,abs_of_pos C'.hr₁,
        norm_exp_ofReal_mul_I,mul_one]
    rw [mem_ball,dist_eq_norm] at hmem1;linarith)
 have hu : L90 C'.c C'.r₁ C'.α '' Icc 0 (1 / 2)=C'.α '' Icc 0 1:=by
  ext w;simp only [mem_image,mem_Icc]
  constructor
  ·
   rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
   exact ⟨2*t,⟨by linarith,by linarith⟩,by dsimp [L90];rw [if_pos ht1]⟩
  ·
   rintro ⟨s,⟨hs0,hs1⟩,rfl⟩
   exact ⟨s / 2,⟨by linarith,by linarith⟩,by dsimp [L90];rw [if_pos (by linarith)];congr 1;ring⟩
 have hh : ball C'.c v0 \ (C'.α '' Icc 0 1)=(ball C.c C.r₁ \ (C.α '' Icc 0 1))∩ball C'.c v0:=by
  ext z;simp only [Set.mem_sdiff,mem_inter_iff]
  constructor
  ·
   rintro ⟨hzt,hzα'⟩
   refine ⟨⟨C.ball2_sub_ball1 (h7 hzt).1,fun ⟨t,ht,hteq⟩ => ?_⟩,hzt⟩
   by_cases hmid : t∈Icc s_a s_b
   ·
    have hL : 0 < s_b - s_a:=sub_pos.mpr hS
    let s:=(t - s_a) / (s_b - s_a)
    have hx : s∈Icc (0 : ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr hmid.1) hL.le,(div_le_one hL).mpr (by linarith [hmid.2])⟩
    apply hzα'
    refine ⟨s,hx,?_⟩
    rw [← hd s hx];dsimp [s];rw [div_mul_cancel₀ _ hL.ne',add_sub_cancel];exact hteq
   ·
    simp only [mem_Icc,not_and_or,not_le] at hmid
    rcases hmid with hlt | hgt
    · exact h6 t (Or.inl ⟨ht.1,hlt.le⟩) (hteq.symm ▸ hzt)
    · exact h6 t (Or.inr ⟨hgt.le,ht.2⟩) (hteq.symm ▸ hzt)
  ·
   rintro ⟨⟨_,hzα⟩,hzt⟩
   refine ⟨hzt,fun ⟨s,hs,hseq⟩ => hzα ?_⟩
   refine ⟨s_a+s*(s_b - s_a),⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩,?_⟩
   rw [hd s hs];exact hseq
 have hs1:=L67 C.hr₁ C.α_cont C.α_inj C.α_0 C.α_1 C.α_int
 have hs2:=L67 C'.hr₁ C'.α_cont C'.α_inj C'.α_0 C'.α_1 C'.α_int
 have hC0 : C_diff=0:=by
  have h9 : C'.c∈C'.α '' Ioo 0 1:=by
   have hM : 0 < C'.b - C'.a:=sub_pos.mpr C'.hab
   refine ⟨(θ_y' - C'.a) / (C'.b - C'.a),
    ⟨div_pos (sub_pos.mpr hθy'_Ioo.1) hM,(div_lt_one hM).mpr (by linarith [hθy'_Ioo.2])⟩,?_⟩
   dsimp [LocalCollar.α];rw [div_mul_cancel₀ _ hM.ne',add_sub_cancel];exact hθy'_eq
  obtain ⟨z1,hz1_b,hz1_l⟩:=_root_.mem_closure_iff.mp (hs2.2.2.2.2.2.2.1 h9)
   (ball C'.c v0) isOpen_ball (mem_ball_self h8)
  obtain ⟨z0,hz0_b,hz0_r⟩:=_root_.mem_closure_iff.mp (hs2.2.2.2.2.2.2.2 h9)
   (ball C'.c v0) isOpen_ball (mem_ball_self h8)
  have hB : ∀ z∈ball C'.c v0 \ (C'.α '' Icc 0 1),
    L89 (fun t => L90 C.c C.r₁ C.α t - z) 0 1=1 ∨
    L89 (fun t => L90 C.c C.r₁ C.α t - z) 0 1=0:=fun z hz => by
   have hz1 : z∈L95 C.c C.r₁ C.α∪L91 C.c C.r₁ C.α:=by
    rw [hs1.2.2.2.2.2.1];exact (hh ▸ hz).1
   rcases hz1 with h | h <;> [exact Or.inl h.2;exact Or.inr h.2]
  have h1:=hC_diff z1 (by rw [hu];exact ⟨hz1_b,hz1_l.1.2⟩)
  have h0':=hC_diff z0 (by rw [hu];exact ⟨hz0_b,hz0_r.1.2⟩)
  have hw1 : L89 (fun t => L90 C'.c C'.r₁ C'.α t - z1) 0 1=1:=hz1_l.2
  have hw0 : L89 (fun t => L90 C'.c C'.r₁ C'.α t - z0) 0 1=0:=hz0_r.2
  rcases hB z1 ⟨hz1_b,hz1_l.1.2⟩ with h1a | h1b <;>
   rcases hB z0 ⟨hz0_b,hz0_r.1.2⟩ with h0a | h0b <;> omega
 let W : Set X:=C.φ.e.symm '' ball C'.c v0
 have hp : IsOpen W:=by
  have:=C'.isOpen_symm_image isOpen_ball ((ball_subset_ball h5).trans C'.ball_sub_one)
  rwa [hφ] at this
 have hyW : y∈W:=⟨C'.c,mem_ball_self h8,by rw [hc',C.φ.left_inv hA]⟩
 have hD : W⊆C.B∩C'.B:=fun x ⟨w,hwt,hw_eq⟩ =>
  ⟨⟨w,(h7 hwt).1,hw_eq⟩,by dsimp [LocalCollar.B];rw [hφ];exact ⟨w,(h7 hwt).2,hw_eq⟩⟩
 have hw_eq : ∀ z∈ball C'.c v0 \ (C'.α '' Icc 0 1),
   L89 (fun t => L90 C.c C.r₁ C.α t - z) 0 1 =
   L89 (fun t => L90 C'.c C'.r₁ C'.α t - z) 0 1:=fun z hz => by
  have h:=hC_diff z (by rwa [hu]);omega
 refine ⟨W,hp,hyW,hD,?_,?_⟩
 ·
  ext x;simp only [LocalCollar.Spos,W,hφ,mem_inter_iff,mem_image]
  constructor
  ·
   rintro ⟨⟨w,⟨hwL,hw2⟩,rfl⟩,⟨w',hw't,hw_eq'⟩⟩
   have hww : w=w':=by
    have:=congrArg C.φ.e hw_eq'.symm
    rwa [C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2)),
       C.φ.right_inv (C'.ball_sub_one (ball_subset_ball h5 hw't))] at this
   subst hww
   have hw_d : w∈ball C'.c v0 \ (C'.α '' Icc 0 1):=hh.symm ▸ ⟨hwL.1,hw't⟩
   exact ⟨⟨w,⟨⟨⟨ball_subset_ball h5 hw't,hw_d.2⟩,(hw_eq w hw_d).symm.trans hwL.2⟩,
    (h7 hw't).2⟩,rfl⟩,⟨w,hw't,rfl⟩⟩
  ·
   rintro ⟨⟨w,⟨hwL',hw2'⟩,rfl⟩,⟨w',hw't,hw_eq'⟩⟩
   have hww : w=w':=by
    have:=congrArg C.φ.e hw_eq'.symm
    rwa [C.φ.right_inv (C'.ball_sub_one (C'.ball2_sub_ball1 hw2')),
       C.φ.right_inv (C'.ball_sub_one (ball_subset_ball h5 hw't))] at this
   subst hww
   have hw_d : w∈ball C'.c v0 \ (C'.α '' Icc 0 1):=⟨hw't,hwL'.1.2⟩
   exact ⟨⟨w,⟨⟨(hh ▸ hw_d).1,(hw_eq w hw_d).trans hwL'.2⟩,(h7 hw't).1⟩,rfl⟩,
    ⟨w,hw't,rfl⟩⟩
 ·
  ext x;simp only [LocalCollar.Sneg,W,hφ,mem_inter_iff,mem_image]
  constructor
  ·
   rintro ⟨⟨w,⟨hwR,hw2⟩,rfl⟩,⟨w',hw't,hw_eq'⟩⟩
   have hww : w=w':=by
    have:=congrArg C.φ.e hw_eq'.symm
    rwa [C.φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2)),
       C.φ.right_inv (C'.ball_sub_one (ball_subset_ball h5 hw't))] at this
   subst hww
   have hw_d : w∈ball C'.c v0 \ (C'.α '' Icc 0 1):=hh.symm ▸ ⟨hwR.1,hw't⟩
   exact ⟨⟨w,⟨⟨⟨ball_subset_ball h5 hw't,hw_d.2⟩,(hw_eq w hw_d).symm.trans hwR.2⟩,
    (h7 hw't).2⟩,rfl⟩,⟨w,hw't,rfl⟩⟩
  ·
   rintro ⟨⟨w,⟨hwR',hw2'⟩,rfl⟩,⟨w',hw't,hw_eq'⟩⟩
   have hww : w=w':=by
    have:=congrArg C.φ.e hw_eq'.symm
    rwa [C.φ.right_inv (C'.ball_sub_one (C'.ball2_sub_ball1 hw2')),
       C.φ.right_inv (C'.ball_sub_one (ball_subset_ball h5 hw't))] at this
   subst hww
   have hw_d : w∈ball C'.c v0 \ (C'.α '' Icc 0 1):=⟨hw't,hwR'.1.2⟩
   exact ⟨⟨w,⟨⟨(hh ▸ hw_d).1,(hw_eq w hw_d).trans hwR'.2⟩,(h7 hw't).1⟩,rfl⟩,
    ⟨w,hw't,rfl⟩⟩
lemma L47 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} {eJ : Circle ≃ₜ ↥(frontier G)}
  (C₁ C₂ : LocalCollar eJ) {y : X} (hy : y∈frontier G) (hy1 : y∈C₁.B) (hy2 : y∈C₂.B) :
  ∃ W : Set X,IsOpen W∧y∈W∧W⊆C₁.B∩C₂.B ∧
   C₁.Spos∩W=C₂.Spos∩W∧C₁.Sneg∩W=C₂.Sneg∩W:=by
 have hM : y∈C₁.φ.source:=by
  obtain ⟨w,hw,rfl⟩:=hy1;exact C₁.φ.symm_mem_source (C₁.ball_sub_one (C₁.ball2_sub_ball1 hw))
 have hI : y∈C₂.φ.source:=by
  obtain ⟨w,hw,rfl⟩:=hy2;exact C₂.φ.symm_mem_source (C₂.ball_sub_one (C₂.ball2_sub_ball1 hw))
 set c₁ : ℂ:=C₁.φ.e y
 set c₂ : ℂ:=C₂.φ.e y
 let ψ : ℂ→ℂ:=C₂.φ.e ∘ C₁.φ.e.symm
 have htr:=HoloChart.transition_holo C₁.φ C₂.φ
 have h24 : c₁∈ball (0 : ℂ) 1∩C₁.φ.e.symm ⁻¹' C₂.φ.source :=
  ⟨C₁.φ.mem_ball_of_mem_source hM,by rw [mem_preimage,C₁.φ.left_inv hM];exact hI⟩
 obtain ⟨hψ_sd,hψ_d_ne⟩:=htr.2.2 c₁ h24
 let v : ℂ:=deriv ψ c₁
 have hD:=hψ_sd.isLittleO.bound (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (norm_pos_iff.mpr hψ_d_ne))
 rw [nhds_prod_eq,Filter.eventually_prod_iff] at hD
 obtain ⟨P1,hP1,P2,hP2,hP12⟩:=hD
 have h14 : c₁∈ball C₁.c C₁.r₁:=by
  obtain ⟨w,hw,hwy⟩:=hy1
  have hweq : c₁=w:=by dsimp [c₁];rw [← hwy,C₁.φ.right_inv (C₁.ball_sub_one (C₁.ball2_sub_ball1 hw))]
  rw [hweq];exact C₁.ball2_sub_ball1 hw
 obtain ⟨δ_lip,hδlip_pos,hδlip_sub⟩:=Metric.mem_nhds_iff.mp
  (Filter.inter_mem (Filter.inter_mem hP1 hP2) (Filter.inter_mem (htr.1.mem_nhds h24) (isOpen_ball.mem_nhds h14)))
 let R₀ : ℝ:=δ_lip / 2
 have hA : 0 < R₀:=half_pos hδlip_pos
 have hu : closedBall c₁ R₀⊆ball c₁ δ_lip:=Metric.closedBall_subset_ball (half_lt_self hδlip_pos)
 obtain ⟨C₁',hC1'_φ,hC1'_c,hC1'_r,hy_B1'⟩:=L52 eJ C₁.φ hy hM hA
  (hu.trans fun z hz => (hδlip_sub hz).2.1.1)
 change C₁'.c=c₁ at hC1'_c
 have h4 : ball C₁'.c C₁'.r₁⊆ball C₁.c C₁.r₁ :=
  (ball_subset_ball hC1'_r).trans (ball_subset_closedBall.trans
   (by rw [hC1'_c];exact hu.trans fun z hz => (hδlip_sub hz).2.2))
 have h16 : ψ c₁=c₂:=by dsimp [ψ,c₁,c₂];rw [C₁.φ.left_inv hM]
 have h10 : c₂∈ball C₂.c C₂.r₁:=by
  obtain ⟨w,hw,hwy⟩:=hy2
  have hweq : c₂=w:=by dsimp [c₂];rw [← hwy,C₂.φ.right_inv (C₂.ball_sub_one (C₂.ball2_sub_ball1 hw))]
  rw [hweq];exact C₂.ball2_sub_ball1 hw
 have h5 : IsOpen (ball (0 : ℂ) 1∩C₂.φ.e.symm ⁻¹'
   (C₁.φ.e.symm '' ball c₁ C₁'.r₁)):=by
  have he : IsOpen (C₁.φ.e.symm '' ball c₁ C₁'.r₁):=by
   have hsub1 : ball c₁ C₁'.r₁⊆ball (0 : ℂ) 1:=by
    rw [← hC1'_c];exact C₁'.ball_sub_one
   have heq : C₁.φ.e.symm '' ball c₁ C₁'.r₁ =
      C₁.φ.source∩C₁.φ.e ⁻¹' ball c₁ C₁'.r₁:=by
    ext x;simp only [mem_image,mem_inter_iff,mem_preimage]
    constructor
    · rintro ⟨w,hw,rfl⟩;exact ⟨C₁.φ.symm_mem_source (hsub1 hw),by rwa [C₁.φ.right_inv (hsub1 hw)]⟩
    · rintro ⟨hx,hxw⟩;exact ⟨C₁.φ.e x,hxw,C₁.φ.left_inv hx⟩
   rw [heq]
   exact C₁.φ.e.continuousOn_toFun.isOpen_inter_preimage C₁.φ.isOpen_source isOpen_ball
  exact (C₂.φ.e.continuousOn_invFun.mono (by rw [C₂.φ.target_eq])).isOpen_inter_preimage
   isOpen_ball he
 have h9 : c₂∈ball (0 : ℂ) 1∩C₂.φ.e.symm ⁻¹'
   (C₁.φ.e.symm '' ball c₁ C₁'.r₁) :=
  ⟨C₂.φ.mem_ball_of_mem_source hI,by
   rw [mem_preimage,C₂.φ.left_inv hI]
   exact ⟨c₁,mem_ball_self C₁'.hr₁,C₁.φ.left_inv hM⟩⟩
 obtain ⟨δ₂,hδ₂_pos,hδ₂_sub⟩:=Metric.isOpen_iff.mp (h5.inter isOpen_ball) c₂ ⟨h9,h10⟩
 let R₂ : ℝ:=δ₂ / 2
 have hH : 0 < R₂:=half_pos hδ₂_pos
 have hr : closedBall c₂ R₂⊆ball c₂ δ₂:=Metric.closedBall_subset_ball (half_lt_self hδ₂_pos)
 obtain ⟨C₂',hC2'_φ,hC2'_c,hC2'_r,hy_B2'⟩:=L52 eJ C₂.φ hy hI hH
  (hr.trans fun z hz => (hδ₂_sub hz).1.1)
 change C₂'.c=c₂ at hC2'_c
 have h3 : ball C₂'.c C₂'.r₁⊆ball C₂.c C₂.r₁ :=
  (ball_subset_ball hC2'_r).trans (ball_subset_closedBall.trans
   (by rw [hC2'_c];exact hr.trans fun z hz => (hδ₂_sub hz).2))
 obtain ⟨W₁,hW1_open,hyW1,hW1_sub,hW1_pos,hW1_neg⟩ :=
  L27 C₁ C₁' hC1'_φ hy hy1 (image_mono (ball_subset_ball (by linarith [C₁'.hr₂])) hy_B1')
   hC1'_c h4
 obtain ⟨W₂,hW2_open,hyW2,hW2_sub,hW2_pos,hW2_neg⟩ :=
  L27 C₂ C₂' hC2'_φ hy hy2 (image_mono (ball_subset_ball (by linarith [C₂'.hr₂])) hy_B2')
   hC2'_c h3
 obtain ⟨θ₁,hθ1_Ioo,hθ1_eq⟩:=C₁'.hc_on
 obtain ⟨θ₂,hθ2_Ioo,hθ2_eq⟩:=C₂'.hc_on
 have h18 : (eJ (Circle.exp θ₁) : X)=y:=by
  have h1 : C₁.φ.e (eJ (Circle.exp θ₁) : X)=c₁:=by
   rw [← hC1'_φ,hθ1_eq];exact hC1'_c
  have hsrc1 : (eJ (Circle.exp θ₁) : X)∈C₁.φ.source:=hC1'_φ ▸ C₁'.harc_src θ₁ (Ioo_subset_Icc_self hθ1_Ioo)
  have:=congrArg C₁.φ.e.symm h1
  rwa [C₁.φ.left_inv hsrc1,C₁.φ.left_inv hM] at this
 have hW : (eJ (Circle.exp θ₂) : X)=y:=by
  have h2 : C₂.φ.e (eJ (Circle.exp θ₂) : X)=c₂:=by
   rw [← hC2'_φ,hθ2_eq];exact hC2'_c
  have h20 : (eJ (Circle.exp θ₂) : X)∈C₂.φ.source:=hC2'_φ ▸ C₂'.harc_src θ₂ (Ioo_subset_Icc_self hθ2_Ioo)
  have:=congrArg C₂.φ.e.symm h2
  rwa [C₂.φ.left_inv h20,C₂.φ.left_inv hI] at this
 have hce : exp ((θ₂ : ℂ)*I)=exp ((θ₁ : ℂ)*I):=by
  have:=congrArg Subtype.val (eJ.injective (Subtype.ext (hW.trans h18.symm)))
  rwa [Circle.coe_exp,Circle.coe_exp] at this
 rw [Complex.exp_eq_exp_iff_exists_int] at hce
 obtain ⟨k,hk⟩:=hce
 have hY : θ₂ - θ₁=(k : ℝ)*(2*Real.pi):=by
  have him:=congrArg Complex.im hk
  simp only [mul_im,add_im,ofReal_re,ofReal_im,
   I_re,I_im,Complex.intCast_re,Complex.intCast_im,
   Complex.re_ofNat,Complex.im_ofNat,mul_re] at him
  linarith
 have hN : ∀ θ : ℝ,Circle.exp (θ+k*(2*Real.pi))=Circle.exp θ:=fun θ => by
  apply Subtype.ext;simp only [Circle.coe_exp]
  have h1 : ((θ+k*(2*Real.pi) : ℝ) : ℂ)*I =
    (θ : ℂ)*I+k*(2*Real.pi*I):=by push_cast;ring
  rw [h1,exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
 have ha : ball (ψ c₁) C₂'.r₁⊆ψ '' ball c₁ C₁'.r₁:=by
  intro w hw
  rw [h16] at hw
  have hw_δ2 : w∈ball c₂ δ₂:=hr (ball_subset_closedBall (ball_subset_ball hC2'_r hw))
  have hmem:=(hδ₂_sub hw_δ2).1.2
  rw [mem_preimage] at hmem
  obtain ⟨u,hu_b,hu_eq⟩:=hmem
  refine ⟨u,hu_b,?_⟩
  dsimp [ψ];rw [hu_eq,C₂.φ.right_inv (hδ₂_sub hw_δ2).1.1]
 let a' : ℝ:=C₂'.a - k*(2*Real.pi)
 let b' : ℝ:=C₂'.b - k*(2*Real.pi)
 have h26 : 0 < C₁'.b - C₁'.a:=sub_pos.mpr C₁'.hab
 have hp : θ₁∈Ioo a' b':=⟨by dsimp [a'];linarith [hθ2_Ioo.1],by dsimp [b'];linarith [hθ2_Ioo.2]⟩
 have hS : C₁'.a < a':=by
  by_contra hge;push Not at hge
  have hmem : C₁'.a+k*(2*Real.pi)∈Icc C₂'.a C₂'.b :=
   ⟨by dsimp [a'] at hge;linarith,by linarith [hθ1_Ioo.1,hp.2]⟩
  have hnorm2 : ‖C₂.φ.e (eJ (Circle.exp C₁'.a) : X) - c₂‖ ≤ C₂'.r₁:=by
   have hsrc:=hC2'_φ ▸ C₂'.harc_src _ hmem
   rw [hN] at hsrc
   by_cases hlt : C₁'.a+k*(2*Real.pi)=C₂'.a
   · have h:=C₂'.h0;rw [hC2'_φ,hC2'_c,← hlt,hN] at h;exact h.le
   ·
    by_cases hrt : C₁'.a+k*(2*Real.pi)=C₂'.b
    · have h:=C₂'.h1;rw [hC2'_φ,hC2'_c,← hrt,hN] at h;exact h.le
    ·
      have h:=C₂'.hint _ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hlt),lt_of_le_of_ne hmem.2 hrt⟩
      rw [hC2'_φ,hC2'_c,hN] at h;exact h.le
  have hw_δ2 : C₂.φ.e (eJ (Circle.exp C₁'.a) : X)∈ball c₂ δ₂ :=
   hr (closedBall_subset_closedBall hC2'_r (by rwa [mem_closedBall,dist_eq_norm]))
  have hmem_B1:=(hδ₂_sub hw_δ2).1.2
  rw [mem_preimage,C₂.φ.left_inv (by
   have:=hC2'_φ ▸ C₂'.harc_src _ hmem;rwa [hN] at this)] at hmem_B1
  obtain ⟨u,hu_b,hu_eq⟩:=hmem_B1
  have hu_eq' : u=C₁.φ.e (eJ (Circle.exp C₁'.a) : X):=by
   have:=congrArg C₁.φ.e hu_eq
   rwa [C₁.φ.right_inv (C₁'.ball_sub_one (by rwa [hC1'_c]))] at this
  rw [hu_eq',mem_ball,dist_eq_norm] at hu_b
  have h0:=C₁'.h0;rw [hC1'_φ,hC1'_c] at h0;linarith
 have hT : b' < C₁'.b:=by
  by_contra hge;push Not at hge
  have hmem : C₁'.b+k*(2*Real.pi)∈Icc C₂'.a C₂'.b :=
   ⟨by linarith [hθ1_Ioo.2,hp.1],by dsimp [b'] at hge;linarith⟩
  have hnorm2 : ‖C₂.φ.e (eJ (Circle.exp C₁'.b) : X) - c₂‖ ≤ C₂'.r₁:=by
   by_cases hlt : C₁'.b+k*(2*Real.pi)=C₂'.a
   · have h:=C₂'.h0;rw [hC2'_φ,hC2'_c,← hlt,hN] at h;exact h.le
   ·
    by_cases hrt : C₁'.b+k*(2*Real.pi)=C₂'.b
    · have h:=C₂'.h1;rw [hC2'_φ,hC2'_c,← hrt,hN] at h;exact h.le
    ·
      have h:=C₂'.hint _ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hlt),lt_of_le_of_ne hmem.2 hrt⟩
      rw [hC2'_φ,hC2'_c,hN] at h;exact h.le
  have hw_δ2 : C₂.φ.e (eJ (Circle.exp C₁'.b) : X)∈ball c₂ δ₂ :=
   hr (closedBall_subset_closedBall hC2'_r (by rwa [mem_closedBall,dist_eq_norm]))
  have hmem_B1:=(hδ₂_sub hw_δ2).1.2
  rw [mem_preimage,C₂.φ.left_inv (by
   have:=hC2'_φ ▸ C₂'.harc_src _ hmem;rwa [hN] at this)] at hmem_B1
  obtain ⟨u,hu_b,hu_eq⟩:=hmem_B1
  have hu_eq' : u=C₁.φ.e (eJ (Circle.exp C₁'.b) : X):=by
   have:=congrArg C₁.φ.e hu_eq
   rwa [C₁.φ.right_inv (C₁'.ball_sub_one (by rwa [hC1'_c]))] at this
  rw [hu_eq',mem_ball,dist_eq_norm] at hu_b
  have h1:=C₁'.h1;rw [hC1'_φ,hC1'_c] at h1;linarith
 let s_a : ℝ:=(a' - C₁'.a) / (C₁'.b - C₁'.a)
 let s_b : ℝ:=(b' - C₁'.a) / (C₁'.b - C₁'.a)
 have hsa : 0 < s_a:=div_pos (sub_pos.mpr hS) h26
 have h30 : s_a < s_b:=div_lt_div_of_pos_right (by dsimp [a',b'];linarith [C₂'.hab]) h26
 have hsb : s_b < 1:=(div_lt_one h26).mpr (by linarith)
 have hb : ∀ s∈Icc (0 : ℝ) 1,
   ψ (C₁'.α s)=C₂.φ.e (eJ (Circle.exp (C₁'.a+s*(C₁'.b - C₁'.a))) : X):=by
  intro s hs
  dsimp [ψ,LocalCollar.α]
  have hsrc:=hC1'_φ ▸ C₁'.harc_src (C₁'.a+s*(C₁'.b - C₁'.a))
   ⟨by nlinarith [hs.1,C₁'.hab],by nlinarith [hs.2,C₁'.hab]⟩
  rw [hC1'_φ,C₁.φ.left_inv hsrc]
 have h25:=L23 (ψ:=ψ) C₁'.hr₁ C₂'.hr₁ C₂'.hr₂ C₂'.hr₂_lt.le hψ_d_ne
  (htr.2.1.continuousOn.mono ((closedBall_subset_closedBall hC1'_r).trans (hu.trans fun z hz => (hδlip_sub hz).2.1)))
  (fun z hz w hw => by
   have hz':=hδlip_sub (hu (closedBall_subset_closedBall hC1'_r hz))
   have hw':=hδlip_sub (hu (closedBall_subset_closedBall hC1'_r hw))
   have h1:=hP12 hz'.1.1 hw'.1.2
   simpa [ψ,norm_eq_abs,smul_eq_mul,mul_comm,mul_assoc,mul_left_comm] using h1)
  ha C₁'.α_cont C₁'.α_inj (by rw [← hC1'_c];exact C₁'.α_0) (by rw [← hC1'_c];exact C₁'.α_1)
  (by rw [← hC1'_c];exact C₁'.α_int) hsa h30 hsb
  (by
   rw [hb s_a ⟨hsa.le,(lt_trans h30 hsb).le⟩,h16]
   dsimp [s_a];rw [div_mul_cancel₀ _ h26.ne',add_sub_cancel]
   have h:=C₂'.h0;rw [hC2'_φ,hC2'_c] at h
   have h1 : Circle.exp C₂'.a=Circle.exp a':=by
    have h2:=hN a';dsimp [a'] at h2;rwa [sub_add_cancel] at h2
   rw [← h1];exact h)
  (by
   rw [hb s_b ⟨(lt_trans hsa h30).le,hsb.le⟩,h16]
   dsimp [s_b];rw [div_mul_cancel₀ _ h26.ne',add_sub_cancel]
   have h:=C₂'.h1;rw [hC2'_φ,hC2'_c] at h
   have h1 : Circle.exp C₂'.b=Circle.exp b':=by
    have h2:=hN b';dsimp [b'] at h2;rwa [sub_add_cancel] at h2
   rw [← h1];exact h)
  (fun s hs => by
   rw [hb s ⟨by linarith [hsa,hs.1],by linarith [hsb,hs.2]⟩,h16]
   have hi : C₁'.a+s*(C₁'.b - C₁'.a)+k*(2*Real.pi)∈Ioo C₂'.a C₂'.b:=by
    have h1 : a' < C₁'.a+s*(C₁'.b - C₁'.a):=by
      have hs1:=hs.1;dsimp [s_a] at hs1;nlinarith [div_mul_cancel₀ (a' - C₁'.a) h26.ne']
    have h2 : C₁'.a+s*(C₁'.b - C₁'.a) < b':=by
      have hs2:=hs.2;dsimp [s_b] at hs2;nlinarith [div_mul_cancel₀ (b' - C₁'.a) h26.ne']
    dsimp [a',b'] at h1 h2;exact ⟨by linarith,by linarith⟩
   have h:=C₂'.hint _ hi
   rw [hC2'_φ,hC2'_c,hN] at h;exact h)
  (by
   refine ⟨(θ₁ - C₁'.a) / (C₁'.b - C₁'.a),
    ⟨div_lt_div_of_pos_right (sub_lt_sub_right hp.1 _) h26,
     div_lt_div_of_pos_right (sub_lt_sub_right hp.2 _) h26⟩,?_⟩
   dsimp [LocalCollar.α];rw [div_mul_cancel₀ _ h26.ne',add_sub_cancel,hθ1_eq,hC1'_c])
  (fun s hs hmem => by
   have h11 : s∈Icc (0 : ℝ) 1:=by
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
   rw [hb s h11,h16] at hmem
   let θ:=C₁'.a+s*(C₁'.b - C₁'.a)
   have hC : (eJ (Circle.exp θ) : X)∈C₂.φ.source:=by
    have hsrc1 : (eJ (Circle.exp θ) : X)∈C₁.φ.source :=
      hC1'_φ ▸ C₁'.harc_src θ ⟨by nlinarith [h11.1,C₁'.hab],by nlinarith [h11.2,C₁'.hab]⟩
    have hcb : C₁'.α s∈closedBall c₁ C₁'.r₁:=by
      rw [mem_closedBall,dist_eq_norm]
      by_cases h0 : s=0
      · subst h0;rw [← hC1'_c,C₁'.α_0]
      ·
        by_cases h1 : s=1
        · subst h1;rw [← hC1'_c,C₁'.α_1]
        · exact (hC1'_c ▸ C₁'.α_int s ⟨lt_of_le_of_ne h11.1 (Ne.symm h0),lt_of_le_of_ne h11.2 h1⟩).le
    have h21:=(hδlip_sub (hu (closedBall_subset_closedBall hC1'_r hcb))).2.1.2
    rw [mem_preimage] at h21
    dsimp [LocalCollar.α] at h21;rw [hC1'_φ,C₁.φ.left_inv hsrc1] at h21;exact h21
   have hE : (eJ (Circle.exp θ) : X)∈C₂'.φ.e.symm '' ball C₂'.c C₂'.r₂:=by
    rw [hC2'_φ,hC2'_c];exact ⟨C₂.φ.e (eJ (Circle.exp θ) : X),hmem,C₂.φ.left_inv hC⟩
   apply C₂'.hout θ _ hE
   intro m hm
   have h6 : θ ∉ Ioo a' b':=by
    simp only [mem_Ioo,not_and_or,not_lt]
    rcases hs with ⟨_,h2⟩ | ⟨h1,_⟩
    · left;dsimp [θ,s_a] at *;nlinarith [div_mul_cancel₀ (a' - C₁'.a) h26.ne']
    · right;dsimp [θ,s_b] at *;nlinarith [div_mul_cancel₀ (b' - C₁'.a) h26.ne']
   have hc : θ+(m - k : ℤ)*(2*Real.pi)∈Ioo a' b':=by
    push_cast;dsimp [a',b'];exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
   have h29 : m=k:=by
    by_contra hne
    have h28 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)|:=by
      rw [← Int.cast_abs];exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hq : 2*Real.pi ≤ |(θ+(m - k : ℤ)*(2*Real.pi)) - θ|:=by
      rw [add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : (0 : ℝ) < 2*Real.pi)]
      nlinarith [pi_pos]
    have hF : θ∈Icc C₁'.a C₁'.b:=⟨by nlinarith [h11.1,C₁'.hab],by nlinarith [h11.2,C₁'.hab]⟩
    have hK : θ+(m - k : ℤ)*(2*Real.pi)∈Icc C₁'.a C₁'.b :=
      ⟨by linarith [hS,hc.1],by linarith [hT,hc.2]⟩
    have hl : |(θ+(m - k : ℤ)*(2*Real.pi)) - θ| < 2*Real.pi:=by
      rw [abs_lt];constructor <;> linarith [hF.1,hF.2,hK.1,hK.2,C₁'.hba_lt]
    linarith
   rw [h29,sub_self,Int.cast_zero,zero_mul,add_zero] at hc
   exact h6 hc)
 let v0 : ℝ→ℂ:=fun s => ψ (C₁'.α (s_a+s*(s_b - s_a)))
 have h7 : ∀ s∈Icc (0 : ℝ) 1,v0 s=C₂'.α s:=by
  intro s hs
  have h27 : C₁'.a+(s_a+s*(s_b - s_a))*(C₁'.b - C₁'.a) =
    C₂'.a+s*(C₂'.b - C₂'.a) - k*(2*Real.pi):=by
   dsimp [s_a,s_b,a',b'];field_simp [h26.ne'];ring
  have hs' : s_a+s*(s_b - s_a)∈Icc (0 : ℝ) 1 :=
   ⟨by nlinarith [hsa,hs.1,h30],by nlinarith [hsb,hs.2,h30]⟩
  dsimp [v0]
  rw [hb _ hs',h27]
  have h1:=hN (C₂'.a+s*(C₂'.b - C₂'.a) - k*(2*Real.pi))
  rw [sub_add_cancel] at h1
  dsimp [LocalCollar.α];rw [hC2'_φ,h1]
 have hf : v0 '' Icc 0 1=C₂'.α '' Icc 0 1:=by
  ext w;simp only [mem_image]
  exact ⟨fun ⟨s,hs,h⟩ => ⟨s,hs,(h7 s hs).symm.trans h⟩,
       fun ⟨s,hs,h⟩ => ⟨s,hs,(h7 s hs).trans h⟩⟩
 have hh : ∀ t∈Icc (0 : ℝ) 1,L90 c₂ C₂'.r₁ v0 t=L90 c₂ C₂'.r₁ C₂'.α t:=by
  intro t ht
  dsimp [L90]
  rw [h7 0 (left_mem_Icc.mpr zero_le_one),h7 1 (right_mem_Icc.mpr zero_le_one)]
  split_ifs with hle
  · exact h7 (2*t) ⟨by linarith [ht.1],by linarith⟩
  · rfl
 have hg : ∀ w∈ball c₂ C₂'.r₁ \ (C₂'.α '' Icc 0 1),
   (w∈L95 c₂ C₂'.r₁ v0↔w∈L95 c₂ C₂'.r₁ C₂'.α) ∧
   (w∈L91 c₂ C₂'.r₁ v0↔w∈L91 c₂ C₂'.r₁ C₂'.α):=by
  intro w ⟨hwB,hwα⟩
  have hP : ContinuousOn v0 (Icc 0 1):=C₂'.α_cont.congr fun s hs => h7 s hs
  have hG : InjOn v0 (Icc 0 1):=fun s₁ h1 s₂ h2 h =>
   C₂'.α_inj h1 h2 ((h7 s₁ h1).symm.trans (h.trans (h7 s₂ h2)))
  have hB : ‖v0 0 - c₂‖=C₂'.r₁:=by
   rw [h7 0 (left_mem_Icc.mpr zero_le_one),← hC2'_c];exact C₂'.α_0
  have hJ : ‖v0 1 - c₂‖=C₂'.r₁:=by
   rw [h7 1 (right_mem_Icc.mpr zero_le_one),← hC2'_c];exact C₂'.α_1
  have hd : ∀ s∈Ioo (0 : ℝ) 1,‖v0 s - c₂‖ < C₂'.r₁:=fun s hs => by
   rw [h7 s (Ioo_subset_Icc_self hs),← hC2'_c];exact C₂'.α_int s hs
  obtain ⟨hc_a,hl_a,_,_,_⟩:=L74 C₂'.hr₁ hP hG hB hJ hd
  have h22 : ∀ t∈Icc (0 : ℝ) 1,L90 c₂ C₂'.r₁ v0 t - w≠0:=by
   intro t ht h0'
   have heq:=sub_eq_zero.mp h0'
   dsimp [L90] at heq
   split_ifs at heq with hle
   · exact hwα ⟨2*t,⟨by linarith [ht.1],by linarith⟩,(h7 (2*t) ⟨by linarith [ht.1],by linarith⟩).symm.trans heq⟩
   ·
    have hn : ‖w - c₂‖=C₂'.r₁:=by
      rw [← heq,add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs,
        abs_of_pos C₂'.hr₁,norm_exp_ofReal_mul_I,mul_one]
    rw [mem_ball,dist_eq_norm] at hwB;linarith
  have hL : L89 (fun t => L90 c₂ C₂'.r₁ v0 t - w) 0 1 =
    L89 (fun t => L90 c₂ C₂'.r₁ C₂'.α t - w) 0 1 :=
   L73 zero_le_one (hc_a.sub continuousOn_const) h22 (by simp [hl_a])
    fun t ht => by rw [hh t ht]
  simp only [L95,L91,mem_ofPred_eq,Set.mem_sdiff,hf,hL]
  exact ⟨trivial,trivial⟩
 let W : Set X:=W₁∩W₂
 have hR : IsOpen W:=hW1_open.inter hW2_open
 have hyW : y∈W:=⟨hyW1,hyW2⟩
 have hX : W⊆C₁.B∩C₂.B:=fun x ⟨hx1,hx2⟩ => ⟨(hW1_sub hx1).1,(hW2_sub hx2).1⟩
 have h8 : ∀ x∈W,(x∈C₁'.Spos↔x∈C₂'.Spos)∧(x∈C₁'.Sneg↔x∈C₂'.Sneg):=by
  intro x ⟨hx1,hx2⟩
  have h19 : x∈C₁'.B:=(hW1_sub hx1).2
  have h23 : x∈C₂'.B:=(hW2_sub hx2).2
  obtain ⟨z,hz2,rfl⟩:=h19
  have hz1 : z∈ball c₁ C₁'.r₁:=by rw [← hC1'_c];exact C₁'.ball2_sub_ball1 hz2
  have ho : z∈ball (0 : ℂ) 1:=C₁'.ball_sub_one (C₁'.ball2_sub_ball1 hz2)
  have hQ : C₁'.φ.e.symm z∈C₁.φ.source:=by
   rw [hC1'_φ];exact C₁.φ.symm_mem_source ho
  have hv : ψ z=C₂.φ.e (C₁'.φ.e.symm z):=by
   dsimp [ψ];rw [hC1'_φ]
  obtain ⟨w,hw2,hwx⟩:=h23
  have hj : w∈ball (0 : ℂ) 1:=C₂'.ball_sub_one (C₂'.ball2_sub_ball1 hw2)
  have h13 : ψ z=w:=by
   rw [hv,← hwx,hC2'_φ,C₂.φ.right_inv hj]
  have hO : ψ z∈ball (ψ c₁) C₂'.r₂:=by rwa [h16,h13,← hC2'_c]
  by_cases hxfr : C₁'.φ.e.symm z∈frontier G
  ·
   have h12 : C₁'.φ.e.symm z ∉ C₁'.Spos:=fun h =>
    ((C₁'.Spos_union_Sneg ▸ Or.inl h : _∈C₁'.B \ frontier G)).2 hxfr
   have h17 : C₁'.φ.e.symm z ∉ C₁'.Sneg:=fun h =>
    ((C₁'.Spos_union_Sneg ▸ Or.inr h : _∈C₁'.B \ frontier G)).2 hxfr
   have hZ : C₁'.φ.e.symm z ∉ C₂'.Spos:=fun h =>
    ((C₂'.Spos_union_Sneg ▸ Or.inl h : _∈C₂'.B \ frontier G)).2 hxfr
   have hU : C₁'.φ.e.symm z ∉ C₂'.Sneg:=fun h =>
    ((C₂'.Spos_union_Sneg ▸ Or.inr h : _∈C₂'.B \ frontier G)).2 hxfr
   exact ⟨iff_of_false h12 hZ,iff_of_false h17 hU⟩
  ·
   have hV : z ∉ C₁'.α '' Icc 0 1:=by
    rintro ⟨s,hs,rfl⟩
    by_cases h0 : s=0
    · subst h0;have:=C₁'.α_0;rw [mem_ball,dist_eq_norm] at hz2;linarith [C₁'.hr₂_lt]
    ·
      by_cases h1 : s=1
      · subst h1;have:=C₁'.α_1;rw [mem_ball,dist_eq_norm] at hz2;linarith [C₁'.hr₂_lt]
      ·
        have hmem : C₁'.φ.e.symm (C₁'.α s)∈frontier G∩C₁'.B:=by
          rw [C₁'.frontier_inter_B]
          exact ⟨C₁'.α s,⟨⟨s,⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩,rfl⟩,hz2⟩,rfl⟩
        exact hxfr hmem.1
   have h15 : w ∉ C₂'.α '' Icc 0 1:=by
    rintro ⟨s,hs,rfl⟩
    by_cases h0 : s=0
    · subst h0;have:=C₂'.α_0;rw [mem_ball,dist_eq_norm] at hw2;linarith [C₂'.hr₂_lt]
    ·
      by_cases h1 : s=1
      · subst h1;have:=C₂'.α_1;rw [mem_ball,dist_eq_norm] at hw2;linarith [C₂'.hr₂_lt]
      ·
        have hmem : C₂'.φ.e.symm (C₂'.α s)∈frontier G∩C₂'.B:=by
          rw [C₂'.frontier_inter_B]
          exact ⟨C₂'.α s,⟨⟨s,⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩,rfl⟩,hw2⟩,rfl⟩
        rw [hwx] at hmem;exact hxfr hmem.1
   have hhl:=h25 z ⟨hz1,hV⟩ hO
   change (z∈L95 c₁ C₁'.r₁ C₁'.α↔ψ z∈L95 (ψ c₁) C₂'.r₁ v0) ∧
         (z∈L91 c₁ C₁'.r₁ C₁'.α↔ψ z∈L91 (ψ c₁) C₂'.r₁ v0) at hhl
   rw [h16,h13] at hhl
   have h31:=hg w ⟨by rw [← hC2'_c];exact C₂'.ball2_sub_ball1 hw2,h15⟩
   have h1p : C₁'.φ.e.symm z∈C₁'.Spos↔z∈L95 c₁ C₁'.r₁ C₁'.α:=by
    simp only [LocalCollar.Spos,mem_image,mem_inter_iff]
    constructor
    ·
      rintro ⟨z',⟨hz'L,hz'2⟩,hzeq⟩
      have heq : z'=z:=by
        have:=congrArg C₁'.φ.e hzeq
        rwa [C₁'.φ.right_inv (C₁'.ball_sub_one (C₁'.ball2_sub_ball1 hz'2)),
           C₁'.φ.right_inv ho] at this
      rw [← heq,← hC1'_c];exact hz'L
    · intro hzL;exact ⟨z,⟨by rwa [hC1'_c],hz2⟩,rfl⟩
   have h1n : C₁'.φ.e.symm z∈C₁'.Sneg↔z∈L91 c₁ C₁'.r₁ C₁'.α:=by
    simp only [LocalCollar.Sneg,mem_image,mem_inter_iff]
    constructor
    ·
      rintro ⟨z',⟨hz'R,hz'2⟩,hzeq⟩
      have heq : z'=z:=by
        have:=congrArg C₁'.φ.e hzeq
        rwa [C₁'.φ.right_inv (C₁'.ball_sub_one (C₁'.ball2_sub_ball1 hz'2)),
           C₁'.φ.right_inv ho] at this
      rw [← heq,← hC1'_c];exact hz'R
    · intro hzR;exact ⟨z,⟨by rwa [hC1'_c],hz2⟩,rfl⟩
   have h2p : C₁'.φ.e.symm z∈C₂'.Spos↔w∈L95 c₂ C₂'.r₁ C₂'.α:=by
    rw [← hwx];simp only [LocalCollar.Spos,mem_image,mem_inter_iff]
    constructor
    ·
      rintro ⟨w',⟨hw'L,hw'2⟩,hweq⟩
      have heq : w'=w:=by
        have:=congrArg C₂'.φ.e hweq
        rwa [C₂'.φ.right_inv (C₂'.ball_sub_one (C₂'.ball2_sub_ball1 hw'2)),
           C₂'.φ.right_inv hj] at this
      rw [← heq,← hC2'_c];exact hw'L
    · intro hwL;exact ⟨w,⟨by rwa [hC2'_c],hw2⟩,rfl⟩
   have h2n : C₁'.φ.e.symm z∈C₂'.Sneg↔w∈L91 c₂ C₂'.r₁ C₂'.α:=by
    rw [← hwx];simp only [LocalCollar.Sneg,mem_image,mem_inter_iff]
    constructor
    ·
      rintro ⟨w',⟨hw'R,hw'2⟩,hweq⟩
      have heq : w'=w:=by
        have:=congrArg C₂'.φ.e hweq
        rwa [C₂'.φ.right_inv (C₂'.ball_sub_one (C₂'.ball2_sub_ball1 hw'2)),
           C₂'.φ.right_inv hj] at this
      rw [← heq,← hC2'_c];exact hw'R
    · intro hwR;exact ⟨w,⟨by rwa [hC2'_c],hw2⟩,rfl⟩
   exact ⟨h1p.trans (hhl.1.trans (h31.1.trans h2p.symm)),
         h1n.trans (hhl.2.trans (h31.2.trans h2n.symm))⟩
 refine ⟨W,hR,hyW,hX,?_,?_⟩
 ·
  ext x;simp only [mem_inter_iff]
  constructor
  ·
   rintro ⟨hx1p,hxW⟩
   have h1 : x∈C₁'.Spos:=((Set.ext_iff.mp hW1_pos x).mp ⟨hx1p,hxW.1⟩).1
   have h2 : x∈C₂'.Spos:=(h8 x hxW).1.mp h1
   exact ⟨((Set.ext_iff.mp hW2_pos x).mpr ⟨h2,hxW.2⟩).1,hxW⟩
  ·
   rintro ⟨hx2p,hxW⟩
   have h2 : x∈C₂'.Spos:=((Set.ext_iff.mp hW2_pos x).mp ⟨hx2p,hxW.2⟩).1
   have h1 : x∈C₁'.Spos:=(h8 x hxW).1.mpr h2
   exact ⟨((Set.ext_iff.mp hW1_pos x).mpr ⟨h1,hxW.1⟩).1,hxW⟩
 ·
  ext x;simp only [mem_inter_iff]
  constructor
  ·
   rintro ⟨hx1n,hxW⟩
   have h1 : x∈C₁'.Sneg:=((Set.ext_iff.mp hW1_neg x).mp ⟨hx1n,hxW.1⟩).1
   have h2 : x∈C₂'.Sneg:=(h8 x hxW).2.mp h1
   exact ⟨((Set.ext_iff.mp hW2_neg x).mpr ⟨h2,hxW.2⟩).1,hxW⟩
  ·
   rintro ⟨hx2n,hxW⟩
   have h2 : x∈C₂'.Sneg:=((Set.ext_iff.mp hW2_neg x).mp ⟨hx2n,hxW.2⟩).1
   have h1 : x∈C₁'.Sneg:=(h8 x hxW).2.mpr h2
   exact ⟨((Set.ext_iff.mp hW1_neg x).mpr ⟨h1,hxW.1⟩).1,hxW⟩
lemma L32 {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
  IsPathConnected {z : ℂ | R < ‖z‖∧‖z‖ < 1}:=by
 let r₀ : ℝ:=(R+1) / 2
 have h5 : R < r₀:=by dsimp [r₀];linarith
 have h6 : r₀ < 1:=by dsimp [r₀];linarith
 have h0 : 0 < r₀:=lt_trans hR0 h5
 refine ⟨(r₀ : ℂ),?_,fun z ⟨hzR,hz1⟩ => ?_⟩
 ·
  simp only [mem_ofPred_eq,norm_real,norm_eq_abs,abs_of_pos h0]
  exact ⟨h5,h6⟩
 ·
  have h7 : 0 < ‖z‖:=lt_trans hR0 hzR
  let θ:=Complex.arg z
  have h8 : ((‖z‖ : ℝ) : ℂ)*exp ((θ : ℂ)*I)=z :=
   Complex.norm_mul_exp_arg_mul_I z
  have h1 : JoinedIn {w : ℂ | R < ‖w‖∧‖w‖ < 1} (r₀ : ℂ) (((r₀ : ℝ) : ℂ)*exp ((θ : ℂ)*I)):=by
   refine ⟨{
      toFun:=fun t => ((r₀ : ℝ) : ℂ)*exp ((((t : ℝ)*θ : ℝ) : ℂ)*I)
      continuous_toFun:=by fun_prop
      source':=by simp
      target':=by simp },fun t => ?_⟩
   dsimp only [Path.coe_mk_mk,mem_ofPred_eq]
   rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos h0,
    norm_exp_ofReal_mul_I,mul_one]
   exact ⟨h5,h6⟩
  have h2 : JoinedIn {w : ℂ | R < ‖w‖∧‖w‖ < 1} (((r₀ : ℝ) : ℂ)*exp ((θ : ℂ)*I)) z:=by
   refine ⟨{
      toFun:=fun t => (((1 - (t : ℝ))*r₀+(t : ℝ)*‖z‖ : ℝ) : ℂ) *
       exp ((θ : ℂ)*I)
      continuous_toFun:=by fun_prop
      source':=by simp
      target':=by simpa using h8 },fun t => ?_⟩
   dsimp only [Path.coe_mk_mk,mem_ofPred_eq]
   have ht0 : 0 ≤ (t : ℝ):=t.2.1
   have ht1 : (t : ℝ) ≤ 1:=t.2.2
   have h4 : R < (1 - (t : ℝ))*r₀+(t : ℝ)*‖z‖:=by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h];linarith
    · nlinarith
   have h3 : (1 - (t : ℝ))*r₀+(t : ℝ)*‖z‖ < 1:=by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h];linarith
    · nlinarith
   rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (lt_trans hR0 h4),
    norm_exp_ofReal_mul_I,mul_one]
   exact ⟨h4,h3⟩
  exact h1.trans h2
theorem L19 {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G) (eJ : Circle ≃ₜ ↥(frontier G))
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (F : ↥(closedBall (0 : ℂ) 1)→↥(closure G))
  (hF_cont : Continuous F)
  (hF_ball : ∀ (z : ℂ) (hz : z∈ball (0 : ℂ) 1),(F ⟨z,ball_subset_closedBall hz⟩ : X)=f z)
  (hF_sph : ∀ (ζ : ℂ) (hζ : ζ∈sphere (0 : ℂ) 1),(F ⟨ζ,sphere_subset_closedBall hζ⟩ : X)∈frontier G)
  {q : X} (hq : q∈frontier G) (φ : HoloChart X) (hq_s : q∈φ.source)
  {R_q : ℝ} (hRq : 0 < R_q) (hRq_sub : closedBall (φ.e q) R_q⊆ball (0 : ℂ) 1) :
  ∃ (C : LocalCollar eJ) (W : Set X),
   C.φ=φ∧C.c=φ.e q∧C.r₁ ≤ R_q ∧
   IsOpen W∧q∈W∧W⊆C.B ∧
   (Disjoint G (C.Spos∩W)∨Disjoint G (C.Sneg∩W)):=by
 have hi : ∀ x : ↥(frontier G),∃ C : LocalCollar eJ,x.1∈C.B_half:=by
  intro ⟨x,hx⟩
  obtain ⟨φx,hx_q,hx_0⟩:=L59 x
  have hR : closedBall (φx.e x) (1 / 2)⊆ball (0 : ℂ) 1:=by
   rw [hx_0];exact Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨C,_,_,_,hx_B⟩:=L52 eJ φx hx
   (φx.halfSource_subset_source (φx.quarterSource_subset_halfSource hx_q)) (by norm_num) hR
  exact ⟨C,hx_B⟩
 choose C_pt hCpt using hi
 have hg : IsCompact (frontier G):=isClosed_frontier.isCompact
 have hK : frontier G⊆⋃ x : ↥(frontier G),(C_pt x).B_half:=fun x hx =>
  mem_iUnion.mpr ⟨⟨x,hx⟩,hCpt ⟨x,hx⟩⟩
 obtain ⟨t,ht_cov⟩:=hg.elim_finite_subcover (fun x => (C_pt x).B_half)
  (fun x => (C_pt x).isOpen_B_half) hK
 let v3 : Fin t.card ≃ t:=(Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
 let v0 : Fin t.card→LocalCollar eJ:=fun j => C_pt (v3 j).1
 have he : frontier G⊆⋃ j : Fin t.card,(v0 j).B_half:=by
  intro x hx
  have h:=ht_cov hx;simp only [mem_iUnion] at h ⊢
  obtain ⟨y,hy,hxy⟩:=h
  exact ⟨v3.symm ⟨y,hy⟩,by simpa [v0] using hxy⟩
 let v2 : Fin t.card→Set X:=fun j => (v0 j).Spos∩(v0 j).B_half
 let v1 : Fin t.card→Set X:=fun j => (v0 j).Sneg∩(v0 j).B_half
 let Bad : Set X:=⋃ j : Fin t.card,⋃ l : Fin t.card,closure (v2 j∩v1 l)
 have h2 : IsClosed Bad :=
  isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun l => isClosed_closure
 have h1 : Disjoint (frontier G) Bad:=by
  rw [Set.disjoint_left]
  intro y hy hyBad
  simp only [Bad,mem_iUnion] at hyBad
  obtain ⟨j,l,hy_cl⟩:=hyBad
  by_cases hj : y∈closure (v0 j).B_half
  ·
   by_cases hl : y∈closure (v0 l).B_half
   ·
    have hJ : y∈(v0 j).B:=(v0 j).closure_B_half_sub_B hj
    have hI : y∈(v0 l).B:=(v0 l).closure_B_half_sub_B hl
    obtain ⟨W,hW_open,hyW,_,hWp,_⟩:=L47 (v0 j) (v0 l) hy hJ hI
    obtain ⟨z,hzW,hz1,hz2⟩:=_root_.mem_closure_iff.mp hy_cl W hW_open hyW
    have hr : z∈(v0 l).Spos:=((Set.ext_iff.mp hWp z).mp ⟨hz1.1,hzW⟩).1
    exact Set.disjoint_left.mp (v0 l).disjoint_Spos_Sneg hr hz2.1
   ·
    obtain ⟨z,hzU,_,hz2⟩:=_root_.mem_closure_iff.mp hy_cl (closure (v0 l).B_half)ᶜ
     isClosed_closure.isOpen_compl hl
    exact hzU (subset_closure hz2.2)
  ·
   obtain ⟨z,hzU,hz1,_⟩:=_root_.mem_closure_iff.mp hy_cl (closure (v0 j).B_half)ᶜ
    isClosed_closure.isOpen_compl hj
   exact hzU (subset_closure hz1.2)
 let N : Set X:=(⋃ j,(v0 j).B_half) \ Bad
 let v5 : Set X:=(⋃ j,v2 j) \ Bad
 let v4 : Set X:=(⋃ j,v1 j) \ Bad
 have hh : IsOpen N :=
  (isOpen_iUnion fun j => (v0 j).isOpen_B_half).sdiff h2
 have h5 : IsOpen v5 :=
  (isOpen_iUnion fun j => (v0 j).isOpen_Spos.inter (v0 j).isOpen_B_half).sdiff h2
 have h6 : IsOpen v4 :=
  (isOpen_iUnion fun j => (v0 j).isOpen_Sneg.inter (v0 j).isOpen_B_half).sdiff h2
 have ha : frontier G⊆N:=fun y hy => ⟨he hy,Set.disjoint_left.mp h1 hy⟩
 have hk : v5∪v4=N \ frontier G:=by
  ext x;simp only [v5,v4,N,v2,v1,mem_union,Set.mem_sdiff,mem_iUnion,mem_inter_iff]
  constructor
  ·
   rintro (⟨⟨j,hj1,hj2⟩,hnB⟩ | ⟨⟨j,hj1,hj2⟩,hnB⟩)
   ·
    have hfr : x ∉ frontier G:=((v0 j).Spos_union_Sneg ▸ Or.inl hj1 : x∈(v0 j).B \ frontier G).2
    exact ⟨⟨⟨j,hj2⟩,hnB⟩,hfr⟩
   ·
    have hfr : x ∉ frontier G:=((v0 j).Spos_union_Sneg ▸ Or.inr hj1 : x∈(v0 j).B \ frontier G).2
    exact ⟨⟨⟨j,hj2⟩,hnB⟩,hfr⟩
  ·
   rintro ⟨⟨⟨j,hj2⟩,hnB⟩,hnfr⟩
   have hB : x∈(v0 j).B:=(v0 j).closure_B_half_sub_B (subset_closure hj2)
   have hmem : x∈(v0 j).Spos∪(v0 j).Sneg:=by
    rw [(v0 j).Spos_union_Sneg];exact ⟨hB,hnfr⟩
   rcases hmem with hP | hN
   · exact Or.inl ⟨⟨j,hP,hj2⟩,hnB⟩
   · exact Or.inr ⟨⟨j,hN,hj2⟩,hnB⟩
 have hn : Disjoint v5 v4:=by
  rw [Set.disjoint_left]
  intro x ⟨hxP,hnB⟩ ⟨hxN,_⟩
  simp only [mem_iUnion] at hxP hxN
  obtain ⟨j,hj⟩:=hxP;obtain ⟨l,hl⟩:=hxN
  exact hnB (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨l,subset_closure ⟨hj,hl⟩⟩⟩)
 let U_F : Set ↥(closedBall (0 : ℂ) 1):=(fun z => (F z : X)) ⁻¹' N
 have hc : IsOpen U_F:=hh.preimage (continuous_subtype_val.comp hF_cont)
 have hf : IsClosed (Subtype.val '' U_Fᶜ):=by
  have hcomp_cb : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
   isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact ((hc.isClosed_compl.isCompact).image continuous_subtype_val).isClosed
 have h8 : ∃ R∈Ioo (0 : ℝ) 1,∀ z∈ball (0 : ℂ) 1,R < ‖z‖→f z∈N:=by
  by_cases hne : (Subtype.val '' U_Fᶜ).Nonempty
  ·
   have ho : IsCompact (Subtype.val '' U_Fᶜ):=by
    have hcomp_cb : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
     isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    exact hc.isClosed_compl.isCompact.image continuous_subtype_val
   obtain ⟨z_max,hz_max,hmax⟩:=ho.exists_isMaxOn hne continuous_norm.continuousOn
   obtain ⟨⟨z',hz'cb⟩,hz'not,rfl⟩:=hz_max
   have hu : ‖z'‖ < 1:=by
    have hle : ‖z'‖ ≤ 1:=by simpa [mem_closedBall,dist_zero_right] using hz'cb
    refine lt_of_le_of_ne hle fun heq => hz'not ?_
    have hS : z'∈sphere (0 : ℂ) 1:=by simpa [mem_sphere,dist_zero_right] using heq
    exact ha (hF_sph z' hS)
   let R : ℝ:=max (1 / 2) ((‖z'‖+1) / 2)
   refine ⟨R,⟨by positivity,max_lt (by norm_num) (by linarith)⟩,fun z hzB hzR => ?_⟩
   by_contra hnotN
   have hv : z∈Subtype.val '' U_Fᶜ :=
    ⟨⟨z,ball_subset_closedBall hzB⟩,by simp [U_F,hF_ball z hzB,hnotN],rfl⟩
   have hle : ‖z‖ ≤ ‖z'‖:=hmax hv
   have : (‖z'‖+1) / 2 ≤ R:=le_max_right _ _
   linarith
  ·
   rw [Set.not_nonempty_iff_eq_empty] at hne
   refine ⟨1 / 2,⟨by norm_num,by norm_num⟩,fun z hzB _ => ?_⟩
   by_contra hnotN
   have hmem : z∈Subtype.val '' U_Fᶜ :=
    ⟨⟨z,ball_subset_closedBall hzB⟩,by simp [U_F,hF_ball z hzB,hnotN],rfl⟩
   rw [hne] at hmem;exact hmem
 obtain ⟨R,⟨hR0,hR1⟩,hR_N⟩:=h8
 let A_R : Set ℂ:={z : ℂ | R < ‖z‖∧‖z‖ < 1}
 have hd : f '' A_R⊆v5∪v4:=by
  rw [hk]
  rintro _ ⟨z,⟨hzR,hz1⟩,rfl⟩
  have hzB : z∈ball (0 : ℂ) 1:=by simpa [mem_ball,dist_zero_right] using hz1
  have hfG : f z∈G:=by rw [← ht];exact f.map_source (by rw [hs];exact hzB)
  exact ⟨hR_N z hzB hzR,fun hfr => (hG.frontier_eq ▸ hfr).2 hfG⟩
 have h9 : IsPreconnected (f '' A_R):=by
  have hm : ContinuousOn f (ball (0 : ℂ) 1):=by rw [← hs];exact f.continuousOn_toFun
  exact (L32 hR0 hR1).isConnected.isPreconnected.image f
   (hm.mono fun z hz => by simpa [mem_ball,dist_zero_right] using hz.2)
 have h0 : f '' A_R⊆v5∨f '' A_R⊆v4:=by
  by_cases hp : (f '' A_R∩v5).Nonempty
  ·
   left
   intro x hx
   by_contra hnotP
   have hxN : x∈v4:=(hd hx).resolve_left hnotP
   obtain ⟨y,_,hyP,hyN⟩:=h9 v5 v4 h5 h6 hd hp ⟨x,hx,hxN⟩
   exact Set.disjoint_left.mp hn hyP hyN
  ·
   right
   intro x hx
   exact (hd hx).resolve_left fun hP => hp ⟨x,hx,hP⟩
 have h3 : IsClosed (f '' closedBall (0 : ℂ) R):=by
  have hC : ContinuousOn f (closedBall (0 : ℂ) R) :=
   f.continuousOn_toFun.mono fun z hz => by
    rw [hs,mem_ball,dist_zero_right];rw [mem_closedBall,dist_zero_right] at hz;linarith
  exact ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hC).isClosed
 let N₁ : Set X:=N \ (f '' closedBall (0 : ℂ) R)
 have hb : IsOpen N₁:=hh.sdiff h3
 have h4 : frontier G⊆N₁:=fun y hy => ⟨ha hy,by
  rintro ⟨z,hzR,rfl⟩
  have hzB : z∈ball (0 : ℂ) 1:=by
   rw [mem_ball,dist_zero_right];rw [mem_closedBall,dist_zero_right] at hzR;linarith
  have hfG : f z∈G:=by rw [← ht];exact f.map_source (by rw [hs];exact hzB)
  exact (hG.frontier_eq ▸ hy).2 hfG⟩
 have h7 : G∩N₁⊆f '' A_R:=by
  intro x ⟨hxG,hxN1⟩
  have hfs : f.symm x∈ball (0 : ℂ) 1:=by rw [← hs];exact f.map_target (by rw [ht];exact hxG)
  have hfx : f (f.symm x)=x:=f.right_inv (by rw [ht];exact hxG)
  refine ⟨f.symm x,⟨?_,by simpa [mem_ball,dist_zero_right] using hfs⟩,hfx⟩
  by_contra hle;push Not at hle
  exact hxN1.2 ⟨f.symm x,by simpa [mem_closedBall,dist_zero_right] using hle,hfx⟩
 obtain ⟨C,hC_φ,hC_c,hC_r,hq_Chalf⟩:=L52 eJ φ hq hq_s hRq hRq_sub
 have hH : q∈C.B:=C.closure_B_half_sub_B (subset_closure hq_Chalf)
 have hA:=he hq
 simp only [mem_iUnion] at hA
 obtain ⟨j,hq_jhalf⟩:=hA
 have hD : q∈(v0 j).B:=(v0 j).closure_B_half_sub_B (subset_closure hq_jhalf)
 obtain ⟨W₀,hW0_open,hqW0,hW0_sub,hW0_pos,hW0_neg⟩ :=
  L47 C (v0 j) hq hH hD
 let W : Set X:=W₀∩(v0 j).B_half∩N₁
 have hW_open : IsOpen W:=(hW0_open.inter (v0 j).isOpen_B_half).inter hb
 have hqW : q∈W:=⟨⟨hqW0,hq_jhalf⟩,h4 hq⟩
 have hw : W⊆C.B:=fun x hx => (hW0_sub hx.1.1).1
 refine ⟨C,W,hC_φ,hC_c,hC_r,hW_open,hqW,hw,?_⟩
 rcases h0 with hpos | hneg
 ·
  right
  rw [Set.disjoint_left]
  intro x hxG ⟨hxCn,hxW⟩
  have hE : x∈(v0 j).Sneg:=((Set.ext_iff.mp hW0_neg x).mp ⟨hxCn,hxW.1.1⟩).1
  have hx_Nneg : x∈v4:=⟨mem_iUnion.mpr ⟨j,hE,hxW.1.2⟩,hxW.2.1.2⟩
  have hx_Npos : x∈v5:=hpos (h7 ⟨hxG,hxW.2⟩)
  exact Set.disjoint_left.mp hn hx_Npos hx_Nneg
 ·
  left
  rw [Set.disjoint_left]
  intro x hxG ⟨hxCp,hxW⟩
  have hF : x∈(v0 j).Spos:=((Set.ext_iff.mp hW0_pos x).mp ⟨hxCp,hxW.1.1⟩).1
  have hx_Npos : x∈v5:=⟨mem_iUnion.mpr ⟨j,hF,hxW.1.2⟩,hxW.2.1.2⟩
  have hx_Nneg : x∈v4:=hneg (h7 ⟨hxG,hxW.2⟩)
  exact Set.disjoint_left.mp hn hx_Npos hx_Nneg
end
section
open scoped Classical Manifold Topology
open Set Metric Filter
lemma L44 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G)
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  (F : ↥(closedBall (0 : ℂ) 1)→↥(closure G))
  (hF_cont : Continuous F)
  (hF_ball : ∀ (z : ℂ) (hz : z∈ball (0 : ℂ) 1),(F ⟨z,ball_subset_closedBall hz⟩ : X)=f z)
  {ζ₀ : ℂ} (hζ₀ : ζ₀∈sphere (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ) {p : X} (hp : p∈frontier G) :
  ∃ ζ : ℂ,∃ hζ : ζ∈sphere (0 : ℂ) 1,ζ∈ball ζ₀ δ ∧
   (F ⟨ζ,sphere_subset_closedBall hζ⟩ : X)≠p:=by
 by_contra hconst
 push Not at hconst
 have hζ0_norm : ‖ζ₀‖=1:=by simpa [mem_sphere,dist_zero_right] using hζ₀
 have hv : ζ₀≠0:=by intro h;rw [h,norm_zero] at hζ0_norm;norm_num at hζ0_norm
 have hM : (F ⟨ζ₀,sphere_subset_closedBall hζ₀⟩ : X)=p :=
  hconst ζ₀ hζ₀ (mem_ball_self hδ)
 obtain ⟨φ,hp_q,hp_0⟩:=L59 p
 have hE : p∈φ.halfSource:=φ.quarterSource_subset_halfSource hp_q
 have ha : IsOpen ((fun z : ↥(closedBall (0 : ℂ) 1) => (F z : X)) ⁻¹' φ.halfSource) :=
  φ.isOpen_halfSource.preimage (continuous_subtype_val.comp hF_cont)
 have hn : (⟨ζ₀,sphere_subset_closedBall hζ₀⟩ : ↥(closedBall (0 : ℂ) 1)) ∈
   (fun z : ↥(closedBall (0 : ℂ) 1) => (F z : X)) ⁻¹' φ.halfSource:=by
  rw [mem_preimage,hM];exact hE
 obtain ⟨δ',hδ'_pos,hδ'_sub⟩:=Metric.isOpen_iff.mp ha _ hn
 let δ₁ : ℝ:=min (min δ (1 / 2)) (δ' / 2)
 have hg : 0 < δ₁:=lt_min (lt_min hδ (by norm_num)) (half_pos hδ'_pos)
 have h4 : δ₁ ≤ δ:=le_trans (min_le_left _ _) (min_le_left _ _)
 have h2 : δ₁ ≤ 1 / 2:=le_trans (min_le_left _ _) (min_le_right _ _)
 have h5 : ∀ (z : ℂ) (hz : z∈closedBall (0 : ℂ) 1),z∈closedBall ζ₀ δ₁ →
   (F ⟨z,hz⟩ : X)∈φ.halfSource:=by
  intro z hz hzd
  apply hδ'_sub
  change dist z ζ₀ < δ'
  rw [mem_closedBall] at hzd
  have : δ₁ ≤ δ' / 2:=min_le_right _ _
  linarith
 let ε : ℝ:=δ₁ / 8
 have hA : 0 < ε:=by positivity
 let c : ℂ:=((1 - ε : ℝ) : ℂ)*ζ₀
 have hx : ‖c‖=1 - ε:=by
  dsimp [c];rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (by dsimp [ε];linarith),
   hζ0_norm,mul_one]
 have hr : c∈ball (0 : ℂ) 1:=by rw [mem_ball,dist_zero_right,hx];linarith
 have hw : ‖c - ζ₀‖=ε:=by
  have h1 : c - ζ₀=-((ε : ℂ)*ζ₀):=by dsimp [c];push_cast;ring
  rw [h1,norm_neg,norm_mul,norm_real,norm_eq_abs,abs_of_pos hA,hζ0_norm,mul_one]
 let rotU : Fin 4→ℂ:=![1,I,-1,-I]
 let R : Fin 4→ℂ→ℂ:=fun k z => c+rotU k*(z - c)
 have h6 : ∀ k : Fin 4,‖rotU k‖=1:=by
  intro k;fin_cases k <;> simp [rotU]
 have h9 : ∀ (k : Fin 4) (z : ℂ),‖R k z - c‖=‖z - c‖:=fun k z => by
  dsimp [R];rw [add_sub_cancel_left,norm_mul,h6 k,one_mul]
 let V : Set ℂ:=⋂ k : Fin 4,R k ⁻¹' (ball (0 : ℂ) 1∩ball ζ₀ δ₁)
 have hq : ∀ k : Fin 4,Continuous (R k):=fun k => by dsimp [R];fun_prop
 have hD : IsOpen V :=
  isOpen_iInter_of_finite fun k => (isOpen_ball.inter isOpen_ball).preimage (hq k)
 have hy : c∈V:=by
  rw [mem_iInter];intro k
  have hRc : R k c=c:=by simp [R]
  rw [mem_preimage,hRc]
  exact ⟨hr,by rw [mem_ball,dist_eq_norm,hw];dsimp [ε];linarith⟩
 have hP : Bornology.IsBounded V :=
  (isBounded_ball (x:=(0 : ℂ)) (r:=1)).subset fun z hz => by
   have h0:=(mem_iInter.mp hz 0).1
   simpa [R,rotU] using h0
 have hb : ∀ z∈closure V,∀ k : Fin 4,R k z∈closedBall (0 : ℂ) 1:=by
  intro z hz k
  have hcl : R k z∈closure (ball (0 : ℂ) 1):=by
   have h1 : R k z∈closure (R k '' V) :=
    image_closure_subset_closure_image (hq k) (mem_image_of_mem (R k) hz)
   exact closure_mono
    (show R k '' V⊆ball (0 : ℂ) 1 by rintro _ ⟨u,hu,rfl⟩;exact (mem_iInter.mp hu k).1) h1
  rwa [closure_ball (0 : ℂ) one_ne_zero] at hcl
 have h8 : ∀ z∈closure V,‖z - c‖ ≤ δ₁ / 2:=by
  intro z hz
  by_contra hgt;push Not at hgt
  let w : ℂ:=(z - c) / ζ₀
  have hC : ‖w‖=‖z - c‖:=by rw [norm_div,hζ0_norm,div_one]
  have hI : ∃ k : Fin 4,‖z - c‖ / 2 ≤ (rotU k*w).re:=by
   have h20 : ‖w‖ ≤ |w.re|+|w.im|:=Complex.norm_le_abs_re_add_abs_im w
   rw [hC] at h20
   rcases le_or_gt |w.im| |w.re| with hle | hlt
   ·
    have hre : ‖z - c‖ / 2 ≤ |w.re|:=by linarith
    rcases le_or_gt 0 w.re with hpos | hneg
    · refine ⟨0,?_⟩;rw [abs_of_nonneg hpos] at hre;simpa [rotU] using hre
    · refine ⟨2,?_⟩;rw [abs_of_neg hneg] at hre;simpa [rotU] using hre
   ·
    have him : ‖z - c‖ / 2 ≤ |w.im|:=by linarith
    rcases le_or_gt 0 w.im with hpos | hneg
    · refine ⟨3,?_⟩;rw [abs_of_nonneg hpos] at him;simpa [rotU] using him
    · refine ⟨1,?_⟩;rw [abs_of_neg hneg] at him;simpa [rotU] using him
  obtain ⟨k,hk_re⟩:=hI
  have hh : 1 < ‖R k z‖:=by
   have h12 : R k z / ζ₀=((1 - ε : ℝ) : ℂ)+rotU k*w:=by
    dsimp [R,c,w];field_simp [hv]
   have hL : (R k z / ζ₀).re ≤ ‖R k z / ζ₀‖:=Complex.re_le_norm _
   have hl : (R k z / ζ₀).re=1 - ε+(rotU k*w).re:=by
    rw [h12];simp
   rw [norm_div,hζ0_norm,div_one] at hL
   dsimp [ε] at hl;linarith
  have h13 : ‖R k z‖ ≤ 1:=by simpa [mem_closedBall,dist_zero_right] using hb z hz k
  linarith
 have h7 : ∀ z∈closure V,∀ k : Fin 4,R k z∈ball ζ₀ δ₁:=by
  intro z hz k
  rw [mem_ball,dist_eq_norm]
  calc
     ‖R k z - ζ₀‖=‖(R k z - c)+(c - ζ₀)‖:=by ring_nf
   _ ≤ ‖R k z - c‖+‖c - ζ₀‖:=norm_add_le _ _
   _=‖z - c‖+ε:=by rw [h9 k z,hw]
   _ < δ₁:=by have:=h8 z hz;dsimp [ε];linarith
 let v0 : ℂ→ℂ:=fun z =>
  if hz : z∈closedBall (0 : ℂ) 1 then φ.e (F ⟨z,hz⟩ : X) else 0
 let H : ℂ→ℂ:=fun z => ∏ k : Fin 4,v0 (R k z)
 have hK : ContinuousOn v0 (closedBall (0 : ℂ) 1∩closedBall ζ₀ δ₁):=by
  have h10 : ContinuousOn (fun z : ↥(closedBall (0 : ℂ) 1) => φ.e (F z : X))
    {z : ↥(closedBall (0 : ℂ) 1) | z.1∈closedBall ζ₀ δ₁} :=
   φ.e.continuousOn_toFun.comp (continuous_subtype_val.comp hF_cont).continuousOn
    fun z hz => φ.halfSource_subset_source (h5 z.1 z.2 hz)
  intro z hz
  rw [ContinuousWithinAt,_root_.tendsto_nhds]
  intro U hU hzU
  have hT : (⟨z,hz.1⟩ : ↥(closedBall (0 : ℂ) 1)) ∈
    {w : ↥(closedBall (0 : ℂ) 1) | w.1∈closedBall ζ₀ δ₁}:=hz.2
  have he:=h10 ⟨z,hz.1⟩ hT
  rw [ContinuousWithinAt,_root_.tendsto_nhds] at he
  have h19 : φ.e (F ⟨z,hz.1⟩ : X)∈U:=by
   dsimp [v0] at hzU;rwa [dif_pos hz.1] at hzU
  have h15:=he U hU h19
  rw [mem_nhdsWithin_iff] at h15
  obtain ⟨δu,hδu_pos,hδu_sub⟩:=h15
  rw [mem_nhdsWithin_iff]
  refine ⟨δu,hδu_pos,fun w ⟨hwB,hw1,hw2⟩ => ?_⟩
  have h1:=hδu_sub (a:=⟨w,hw1⟩) ⟨hwB,hw2⟩
  rw [mem_preimage];dsimp only [v0];rw [dif_pos hw1];exact h1
 have hJ : ContinuousOn H (closure V):=by
  refine continuousOn_finsetProd _ fun k _ => ?_
  exact hK.comp (hq k).continuousOn fun z hz =>
   ⟨hb z hz k,ball_subset_closedBall (h7 z hz k)⟩
 have hF : DifferentiableOn ℂ H V:=by
  have hgb:=HoloChart.comp_biholo hG f hs ht hf hi φ
  have h14 : ∀ k : Fin 4,DifferentiableOn ℂ (fun z => v0 (R k z)) V:=fun k => by
   have hc : DifferentiableOn ℂ (R k) V :=
    ((differentiable_const c).add ((differentiable_const (rotU k)).mul
      (differentiable_id.sub (differentiable_const c)))).differentiableOn
   have hk : DifferentiableOn ℂ (φ.e ∘ f) (ball (0 : ℂ) 1∩ball ζ₀ δ₁) :=
    hgb.2.1.mono fun w ⟨hwB,hwζ⟩ =>
      ⟨hwB,by
       have:=h5 w (ball_subset_closedBall hwB) (ball_subset_closedBall hwζ)
       rw [hF_ball w hwB] at this
       exact φ.halfSource_subset_source this⟩
   have hV:=hk.comp hc (fun z hz => mem_iInter.mp hz k)
   refine hV.congr fun z hz => ?_
   have h17:=(mem_iInter.mp hz k).1
   simp only [v0,Function.comp_apply,dif_pos (ball_subset_closedBall h17),hF_ball _ h17]
  have h11 : H=fun z => v0 (R 0 z)*v0 (R 1 z)*v0 (R 2 z)*v0 (R 3 z):=by
   ext z;dsimp [H];rw [Fin.prod_univ_four]
  rw [h11]
  exact (((h14 0).mul (h14 1)).mul (h14 2)).mul (h14 3)
 have hX : ∀ z∈frontier V,‖H z‖ ≤ 0:=by
  intro z hz
  have hS : z∈closure V:=hz.1
  have hZ : z ∉ V:=by simpa [hD.interior_eq] using hz.2
  rw [mem_iInter] at hZ;push Not at hZ
  obtain ⟨k,hk_not⟩:=hZ
  have h3 : R k z∈ball ζ₀ δ₁:=h7 z hS k
  have hQ : R k z∈closedBall (0 : ℂ) 1:=hb z hS k
  have hN : R k z ∉ ball (0 : ℂ) 1:=fun hB => hk_not ⟨hB,h3⟩
  have hm : R k z∈sphere (0 : ℂ) 1:=by
   rw [mem_closedBall] at hQ;rw [mem_ball,not_lt] at hN;rw [mem_sphere];linarith
  have ho : (F ⟨R k z,hQ⟩ : X)=p :=
   hconst (R k z) hm (ball_subset_ball h4 h3)
  have h18 : v0 (R k z)=0:=by
   dsimp [v0];rw [dif_pos hQ,ho,hp_0]
  have hH0 : H z=0:=Finset.prod_eq_zero (Finset.mem_univ k) h18
  rw [hH0,norm_zero]
 have hR:=Complex.norm_le_of_forall_mem_frontier_norm_le hP ⟨hF,hJ⟩ hX
  (subset_closure hy)
 have h16 : H c=0:=norm_le_zero_iff.mp hR
 have hH : H c=(φ.e (f c)) ^ 4:=by
  dsimp [H]
  have hY : ∀ k : Fin 4,v0 (R k c)=φ.e (f c):=fun k => by
   have hRc : R k c=c:=by simp [R]
   rw [hRc];dsimp [v0];rw [dif_pos (ball_subset_closedBall hr),hF_ball c hr]
  simp [hY]
 rw [hH] at h16
 have hO : φ.e (f c)=0:=eq_zero_of_pow_eq_zero h16
 have hj : f c∈φ.halfSource:=by
  have:=h5 c (ball_subset_closedBall hr)
   (by rw [mem_closedBall,dist_eq_norm,hw];dsimp [ε];linarith)
  rwa [hF_ball c hr] at this
 have hd : f c=p:=by
  have h1 : φ.e (f c)=φ.e p:=by rw [hO,hp_0]
  have:=congrArg φ.e.symm h1
  rwa [φ.left_inv (φ.halfSource_subset_source hj),φ.left_inv (φ.halfSource_subset_source hE)] at this
 have hW : f c∈G:=by rw [← ht];exact f.map_source (by rw [hs];exact hr)
 rw [hd] at hW
 exact (hG.frontier_eq ▸ hp).2 hW
lemma L80 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G)
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  (φ : HoloChart X) {u₁ u₂ : ℂ} (hu₁ : u₁∈sphere (0 : ℂ) 1) (hu₂ : u₂∈sphere (0 : ℂ) 1)
  (hu_ne : u₁≠u₂) (hu_nanti : u₁+u₂≠0)
  {ρ k t₀ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (hk : 0 < k) (ht₀ : t₀∈Ioo (0 : ℝ) 1)
  {Γ : ℝ→ℂ} (hΓ_cont : ContinuousOn Γ (Icc 0 1)) (hΓ_loop : Γ 0=Γ 1) (hΓ_inj : InjOn Γ (Ico 0 1))
  (hΓ_ball : Γ '' Icc 0 1⊆ball (0 : ℂ) ρ)
  (hΓ_src : φ.e.symm '' (Γ '' Icc 0 1) ⊆
   f '' ((fun t : ℝ => (1 - (t : ℂ))*u₁+(t : ℂ)*u₂) '' Ioo 0 1)∪frontier G)
  (hm_src : f ((u₁+u₂) / 2)∈φ.source)
  (hΓ_t0 : Γ t₀=φ.e (f ((u₁+u₂) / 2)))
  (hΓ_sd : HasStrictDerivAt Γ
   (deriv (φ.e ∘ f) ((u₁+u₂) / 2)*(u₂ - u₁)*(k : ℂ)) t₀)
  (hf0_out : f 0 ∉ φ.e.symm '' ball (0 : ℂ) ρ) :
  let m : ℂ:=(u₁+u₂) / 2
  let D_cap : Set ℂ:={z∈ball (0 : ℂ) 1 | ‖m‖ ^ 2 < (z*starRingEnd ℂ m).re}
  let E_main : Set ℂ:={z∈ball (0 : ℂ) 1 | (z*starRingEnd ℂ m).re < ‖m‖ ^ 2}
  ∃ ε₀ : ℤ,(ε₀=1∨ε₀=-1) ∧
   (∀ w∈(Γ '' Icc 0 1)ᶜ,L89 (fun t => Γ t - w) 0 1=0 ∨
     L89 (fun t => Γ t - w) 0 1=ε₀) ∧
   let U_in : Set ℂ:={w∈(Γ '' Icc 0 1)ᶜ | L89 (fun t => Γ t - w) 0 1=ε₀}
   U_in⊆ball (0 : ℂ) ρ∧IsOpen U_in ∧
   f '' D_cap⊆φ.e.symm '' U_in ∧
   Disjoint (f '' E_main) (φ.e.symm '' U_in):=by
 intro m D_cap E_main
 have hL : ‖u₁‖=1:=by simpa [mem_sphere,dist_zero_right] using hu₁
 have hF : ‖u₂‖=1:=by simpa [mem_sphere,dist_zero_right] using hu₂
 have h32 : m≠0:=div_ne_zero hu_nanti two_ne_zero
 have hh : 0 < ‖m‖:=norm_pos_iff.mpr h32
 have hq : (u₁*starRingEnd ℂ u₂).re < 1:=by
  have hsq : 0 < ‖u₁ - u₂‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))
  have h41 : ‖u₁ - u₂‖ ^ 2=2 - 2*(u₁*starRingEnd ℂ u₂).re:=by
   have h1 : ‖u₁ - u₂‖ ^ 2=Complex.normSq (u₁ - u₂):=(normSq_eq_norm_sq _).symm
   rw [h1,normSq_apply]
   have h2:=normSq_eq_norm_sq u₁;rw [hL,one_pow,normSq_apply] at h2
   have h3:=normSq_eq_norm_sq u₂;rw [hF,one_pow,normSq_apply] at h3
   simp only [sub_re,sub_im,mul_re,conj_re,conj_im]
   nlinarith
  linarith
 have h35 : ‖m‖ ^ 2=(1+(u₁*starRingEnd ℂ u₂).re) / 2:=by
  have h1 : ‖m‖ ^ 2=Complex.normSq m:=(normSq_eq_norm_sq m).symm
  rw [h1];dsimp [m]
  rw [normSq_div,normSq_ofNat,normSq_apply]
  have h2:=normSq_eq_norm_sq u₁;rw [hL,one_pow,normSq_apply] at h2
  have h3:=normSq_eq_norm_sq u₂;rw [hF,one_pow,normSq_apply] at h3
  simp only [add_re,add_im,mul_re,conj_re,conj_im]
  nlinarith
 have hN : m∈ball (0 : ℂ) 1:=by
  rw [mem_ball,dist_zero_right]
  have hsq : ‖m‖ ^ 2 < 1:=by rw [h35];linarith
  nlinarith [norm_nonneg m]
 have hM : (u₁*starRingEnd ℂ m).re=‖m‖ ^ 2:=by
  rw [h35];dsimp [m]
  have h2:=normSq_eq_norm_sq u₁;rw [hL,one_pow,normSq_apply] at h2
  simp only [map_div₀,map_add,conj_ofNat,mul_re,div_ofNat_re,
   div_ofNat_im,add_re,add_im,conj_re,conj_im]
  nlinarith
 have hI : (u₂*starRingEnd ℂ m).re=‖m‖ ^ 2:=by
  rw [h35];dsimp [m]
  have h3:=normSq_eq_norm_sq u₂;rw [hF,one_pow,normSq_apply] at h3
  simp only [map_div₀,map_add,conj_ofNat,mul_re,div_ofNat_re,
   div_ofNat_im,add_re,add_im,conj_re,conj_im]
  nlinarith
 have hp : ∀ t : ℝ,(((1 - (t : ℂ))*u₁+(t : ℂ)*u₂)*starRingEnd ℂ m).re=‖m‖ ^ 2:=by
  intro t
  have hlin : ((1 - (t : ℂ))*u₁+(t : ℂ)*u₂)*starRingEnd ℂ m =
     ((1 - t : ℝ) : ℂ)*(u₁*starRingEnd ℂ m)+(t : ℂ)*(u₂*starRingEnd ℂ m):=by
   push_cast;ring
  rw [hlin,add_re,re_ofReal_mul,re_ofReal_mul,hM,hI]
  ring
 have hC : ((I*(u₂ - u₁))*starRingEnd ℂ m).re≠0:=by
  intro h0
  have h40 : ((I*(u₂ - u₁))*starRingEnd ℂ m).re=(u₁*starRingEnd ℂ u₂).im:=by
   dsimp [m]
   simp only [map_div₀,map_add,conj_ofNat,mul_re,mul_im,
     I_re,I_im,sub_re,sub_im,div_ofNat_re,
     div_ofNat_im,add_re,add_im,conj_re,conj_im]
   ring
  rw [h40] at h0
  have h15 : ‖u₁*starRingEnd ℂ u₂‖=1:=by
   rw [norm_mul,hL,one_mul,norm_conj,hF]
  have h42:=normSq_eq_norm_sq (u₁*starRingEnd ℂ u₂)
  rw [h15,one_pow,normSq_apply,h0,mul_zero,add_zero] at h42
  have h22 : (u₁*starRingEnd ℂ u₂).re=1∨(u₁*starRingEnd ℂ u₂).re=-1:=by
   have : ((u₁*starRingEnd ℂ u₂).re - 1)*((u₁*starRingEnd ℂ u₂).re+1)=0:=by linarith
   rcases mul_eq_zero.mp this with h | h <;> [left;right] <;> linarith
  rcases h22 with h1 | hm1
  · linarith
  ·
   rw [hm1] at h35
   have h0 : ‖m‖ ^ 2=0:=by linarith
   exact h32 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
 have h37:=HoloChart.comp_biholo hG f hs ht hf hi φ
 let c : ℂ:=deriv (φ.e ∘ f) m
 have h28 : c≠0:=(h37.2.2.2.2 m ⟨hN,hm_src⟩).2
 let v : ℂ:=c*(u₂ - u₁)*(k : ℂ)
 have h30 : v≠0:=by
  dsimp [v]
  simp [h28,sub_ne_zero.mpr hu_ne.symm,ofReal_ne_zero.mpr hk.ne']
 have hd : ball (0 : ℂ) ρ⊆ball (0 : ℂ) 1:=ball_subset_ball (by linarith)
 obtain ⟨t_max,ht_max,hmax⟩:=isCompact_Icc.exists_isMaxOn
  ⟨0,left_mem_Icc.mpr zero_le_one⟩ hΓ_cont.norm
 have hO : ‖Γ t_max‖ < ρ:=by
  have:=hΓ_ball ⟨t_max,ht_max,rfl⟩;rwa [mem_ball,dist_zero_right] at this
 let ρ' : ℝ:=(‖Γ t_max‖+ρ) / 2
 have hT : ρ' < ρ:=by dsimp [ρ'];linarith
 have h14 : Γ '' Icc 0 1⊆closedBall (0 : ℂ) ρ':=by
  rintro _ ⟨t,ht,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  have hle : ‖Γ t‖ ≤ ‖Γ t_max‖:=hmax ht
  dsimp [ρ'];linarith
 have h7 : closedBall (0 : ℂ) ρ'⊆ball (0 : ℂ) ρ:=closedBall_subset_ball hT
 obtain ⟨ε₀,hε₀,hw_vals,hUin_open,_,_,hUout_open,_,_,_⟩ :=
  L5 hΓ_cont hΓ_loop hΓ_inj ht₀ hΓ_sd h30
 let KΓ : Set ℂ:=Γ '' Icc 0 1
 let U_in : Set ℂ:={w∈KΓᶜ | L89 (fun t => Γ t - w) 0 1=ε₀}
 let v1 : Set ℂ:={w∈KΓᶜ | L89 (fun t => Γ t - w) 0 1=0}
 have hj : U_in⊆closedBall (0 : ℂ) ρ':=by
  intro w hw;by_contra hnot
  have hw0:=L10 hΓ_cont hΓ_loop h14 hnot
  have hwe:=hw.2;rw [hw0] at hwe;rcases hε₀ with rfl | rfl <;> omega
 have h6 : U_in⊆ball (0 : ℂ) ρ:=hj.trans h7
 let v2 : Set X:=φ.e.symm '' U_in
 let v3 : Set X:=φ.e.symm '' KΓ
 let v0 : Set X:=v3ᶜ \ v2
 have hm : IsOpen v2:=by
  have heq : v2=φ.source∩φ.e ⁻¹' U_in:=by
   ext x;simp only [v2,mem_image,mem_inter_iff,mem_preimage]
   constructor
   ·
     rintro ⟨w,hw,rfl⟩
     have hw1:=hd (h6 hw)
     exact ⟨φ.symm_mem_source hw1,by rwa [φ.right_inv hw1]⟩
   · rintro ⟨hx,hxw⟩;exact ⟨φ.e x,hxw,φ.left_inv hx⟩
  rw [heq];exact φ.e.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source hUin_open
 have hc : IsOpen v0:=by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hcb : x∈φ.e.symm '' closedBall (0 : ℂ) ρ'
  ·
   obtain ⟨w,hw_cb,rfl⟩:=hcb
   have hw1:=hd (h7 hw_cb)
   have h29 : w ∉ KΓ:=fun h => hx.1 ⟨w,h,rfl⟩
   have h25 : w ∉ U_in:=fun h => hx.2 ⟨w,h,rfl⟩
   have h19 : w∈v1:=by
     rcases hw_vals w h29 with h0 | he
     · exact ⟨h29,h0⟩
     · exact absurd ⟨h29,he⟩ h25
   refine ⟨φ.source∩φ.e ⁻¹' v1,?_,
     φ.e.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source hUout_open,
     ⟨φ.symm_mem_source hw1,by rwa [mem_preimage,φ.right_inv hw1]⟩⟩
   intro y ⟨hyS,hyU⟩
   refine ⟨?_,?_⟩
   ·
     rintro ⟨u,huK,rfl⟩
     rw [mem_preimage,φ.right_inv (hd (hΓ_ball huK))] at hyU;exact hyU.1 huK
   ·
     rintro ⟨u,huIn,rfl⟩
     rw [mem_preimage,φ.right_inv (hd (h6 huIn))] at hyU
     have h1:=hyU.2;have h2:=huIn.2;rw [h1] at h2;rcases hε₀ with rfl | rfl <;> omega
  ·
   have hl : IsClosed (φ.e.symm '' closedBall (0 : ℂ) ρ'):=by
     have h34 : ContinuousOn φ.e.symm (closedBall (0 : ℂ) ρ') :=
      φ.e.continuousOn_invFun.mono fun w hw => by
        rw [φ.target_eq];exact hd (h7 hw)
     exact ((isCompact_closedBall _ _).image_of_continuousOn h34).isClosed
   refine ⟨(φ.e.symm '' closedBall (0 : ℂ) ρ')ᶜ,?_,hl.isOpen_compl,hcb⟩
   intro y hy
   exact ⟨fun ⟨w,hwK,hwy⟩ => hy ⟨w,h14 hwK,hwy⟩,
         fun ⟨w,hwIn,hwy⟩ => hy ⟨w,hj hwIn,hwy⟩⟩
 have h13 : Convex ℝ D_cap:=by
  refine (convex_ball (0 : ℂ) 1).inter fun x hx y hy a b ha hb hab => ?_
  change ‖m‖ ^ 2 < ((a • x+b • y)*starRingEnd ℂ m).re
  change ‖m‖ ^ 2 < (x*starRingEnd ℂ m).re at hx
  change ‖m‖ ^ 2 < (y*starRingEnd ℂ m).re at hy
  have hlin : (a • x+b • y)*starRingEnd ℂ m =
     (a : ℂ)*(x*starRingEnd ℂ m)+(b : ℂ)*(y*starRingEnd ℂ m):=by
   simp [real_smul];ring
  rw [hlin,add_re,re_ofReal_mul,re_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab;rw [hab];linarith
  · nlinarith
 have hQ : Convex ℝ E_main:=by
  refine (convex_ball (0 : ℂ) 1).inter fun x hx y hy a b ha hb hab => ?_
  change ((a • x+b • y)*starRingEnd ℂ m).re < ‖m‖ ^ 2
  change (x*starRingEnd ℂ m).re < ‖m‖ ^ 2 at hx
  change (y*starRingEnd ℂ m).re < ‖m‖ ^ 2 at hy
  have hlin : (a • x+b • y)*starRingEnd ℂ m =
     (a : ℂ)*(x*starRingEnd ℂ m)+(b : ℂ)*(y*starRingEnd ℂ m):=by
   simp [real_smul];ring
  rw [hlin,add_re,re_ofReal_mul,re_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab;rw [hab];linarith
  · nlinarith
 have h8 : ContinuousOn f (ball (0 : ℂ) 1):=by rw [← hs];exact f.continuousOn_toFun
 have hu : IsPreconnected (f '' D_cap) :=
  h13.isPreconnected.image f (h8.mono fun _ h => h.1)
 have hJ : IsPreconnected (f '' E_main) :=
  hQ.isPreconnected.image f (h8.mono fun _ h => h.1)
 have hn : ∀ S : Set ℂ,S⊆ball (0 : ℂ) 1 →
   (∀ z∈S,(z*starRingEnd ℂ m).re≠‖m‖ ^ 2)→f '' S⊆v3ᶜ:=by
  rintro S hS_ball hS_ne _ ⟨z,hzS,rfl⟩ hmemB
  rcases hΓ_src hmemB with ⟨_,⟨t,ht_Ioo,rfl⟩,hw_eq⟩ | hfr
  ·
   have h10 : (1 - (t : ℂ))*u₁+(t : ℂ)*u₂∈ball (0 : ℂ) 1:=by
     have h1t : 0 < 1 - t:=sub_pos.mpr ht_Ioo.2
     have hsq : ‖(1 - (t : ℂ))*u₁+(t : ℂ)*u₂‖ ^ 2 < 1:=by
      have h1 : ‖(1 - (t : ℂ))*u₁+(t : ℂ)*u₂‖ ^ 2 =
          (1 - t) ^ 2+t ^ 2+2*(1 - t)*t*(u₁*starRingEnd ℂ u₂).re:=by
        rw [← normSq_eq_norm_sq,normSq_apply]
        have h2:=normSq_eq_norm_sq u₁;rw [hL,one_pow,normSq_apply] at h2
        have h3:=normSq_eq_norm_sq u₂;rw [hF,one_pow,normSq_apply] at h3
        simp only [add_re,add_im,mul_re,mul_im,
          sub_re,sub_im,one_re,one_im,ofReal_re,
          ofReal_im,conj_re,conj_im]
        nlinarith
      rw [h1];nlinarith [mul_pos h1t ht_Ioo.1]
     rw [mem_ball,dist_zero_right];nlinarith [norm_nonneg ((1 - (t : ℂ))*u₁+(t : ℂ)*u₂)]
   have hzw:=f.injOn (by rw [hs];exact h10) (by rw [hs];exact hS_ball hzS) hw_eq
   exact hS_ne z hzS (by rw [← hzw];exact hp t)
  ·
   have h26 : f z∈G:=by rw [← ht];exact f.map_source (by rw [hs];exact hS_ball hzS)
   exact (hG.frontier_eq ▸ hfr).2 h26
 have h11 : f '' D_cap⊆v3ᶜ:=hn D_cap (fun _ h => h.1) (fun _ h => ne_of_gt h.2)
 have hP : f '' E_main⊆v3ᶜ:=hn E_main (fun _ h => h.1) (fun _ h => ne_of_lt h.2)
 have hX : (0 : ℂ)∈E_main:=⟨by simp,by simp [sq_pos_of_pos hh]⟩
 have h5 : Disjoint (f '' E_main) v2:=by
  rw [Set.disjoint_left]
  intro x hxE hxIn
  have hcov : f '' E_main⊆v2∪v0:=fun y hy => by
   by_cases h : y∈v2
   · exact Or.inl h
   · exact Or.inr ⟨hP hy,h⟩
  have hD : f 0∈v0 :=
   ⟨hP ⟨0,hX,rfl⟩,fun h => hf0_out (image_mono h6 h)⟩
  obtain ⟨y,_,hy1,hy2⟩:=hJ v2 v0 hm hc hcov
   ⟨x,hxE,hxIn⟩ ⟨f 0,⟨0,hX,rfl⟩,hD⟩
  exact hy2.2 hy1
 let h : ℂ→ℂ:=f.symm ∘ φ.e.symm
 let V_h : Set ℂ:=ball (0 : ℂ) 1∩φ.e.symm ⁻¹' G
 have hB : IsOpen V_h :=
  (φ.e.continuousOn_invFun.mono (by rw [φ.target_eq])).isOpen_inter_preimage
   isOpen_ball hG
 have hK : Γ t₀∈V_h:=by
  rw [hΓ_t0]
  refine ⟨φ.mem_ball_of_mem_source hm_src,?_⟩
  rw [mem_preimage,φ.left_inv hm_src,← ht]
  exact f.map_source (by rw [hs];exact hN)
 have hR : DifferentiableOn ℂ h V_h:=by
  apply L3
  exact hi.comp (φ.mdiff_symm.mono inter_subset_left) (by rw [ht];exact inter_subset_right)
 have hv : HasDerivAt h c⁻¹ (Γ t₀):=by
  have hdh : HasDerivAt h (deriv h (Γ t₀)) (Γ t₀) :=
   (hR.differentiableAt (hB.mem_nhds hK)).hasDerivAt
  have hdg : HasDerivAt (φ.e ∘ f) c m :=
   (h37.2.2.2.2 m ⟨hN,hm_src⟩).1.hasDerivAt
  have h44 : HasDerivAt h (deriv h (Γ t₀)) ((φ.e ∘ f) m):=by
   change HasDerivAt h (deriv h (Γ t₀)) (φ.e (f m))
   rwa [← hΓ_t0]
  have h36 : HasDerivAt (h ∘ (φ.e ∘ f)) (deriv h (Γ t₀)*c) m :=
   h44.comp m hdg
  have hid : HasDerivAt (h ∘ (φ.e ∘ f)) 1 m:=by
   refine (hasDerivAt_id m).congr_of_eventuallyEq ?_
   filter_upwards [h37.1.mem_nhds ⟨hN,hm_src⟩] with z hz
   simp only [Function.comp_apply,h,φ.left_inv hz.2]
   exact f.left_inv (by rw [hs];exact hz.1)
  have h43 : deriv h (Γ t₀)*c=1:=h36.unique hid
  rwa [eq_inv_of_mul_eq_one_left h43] at hdh
 have h27:=L78 hΓ_cont hΓ_loop hΓ_inj ht₀ hΓ_sd.hasDerivAt h30
 let v4 : ℝ:=((I*(u₂ - u₁))*starRingEnd ℂ m).re
 have hH : v4≠0:=hC
 have hS : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,
   Γ t₀+(s : ℂ)*(I*v)∈V_h ∧
   Γ t₀ - (s : ℂ)*(I*v)∈V_h ∧
   ((h (Γ t₀+(s : ℂ)*(I*v))∈D_cap∧h (Γ t₀ - (s : ℂ)*(I*v))∈E_main) ∨
    (h (Γ t₀+(s : ℂ)*(I*v))∈E_main∧h (Γ t₀ - (s : ℂ)*(I*v))∈D_cap)):=by
  have h0c : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[Ioi 0] 0) (𝓝 (0 : ℂ)):=by
   simpa using (Complex.continuous_ofReal.continuousAt (x:=(0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hU : Tendsto (fun s : ℝ => Γ t₀+(s : ℂ)*(I*v)) (𝓝[Ioi 0] 0) (𝓝 (Γ t₀)):=by
   simpa using tendsto_const_nhds.add (h0c.mul tendsto_const_nhds)
  have hY : Tendsto (fun s : ℝ => Γ t₀ - (s : ℂ)*(I*v)) (𝓝[Ioi 0] 0) (𝓝 (Γ t₀)):=by
   simpa using tendsto_const_nhds.sub (h0c.mul tendsto_const_nhds)
  have hhm : h (Γ t₀)=m:=by
   rw [hΓ_t0];simp only [h,Function.comp_apply,φ.left_inv hm_src]
   exact f.left_inv (by rw [hs];exact hN)
  have h20 : Tendsto (fun s : ℝ => h (Γ t₀+(s : ℂ)*(I*v))) (𝓝[Ioi 0] 0) (𝓝 m) :=
   hhm ▸ hv.continuousAt.tendsto.comp hU
  have h16 : Tendsto (fun s : ℝ => h (Γ t₀ - (s : ℂ)*(I*v))) (𝓝[Ioi 0] 0) (𝓝 m) :=
   hhm ▸ hv.continuousAt.tendsto.comp hY
  have hE : 0 < ‖I*v‖:=norm_pos_iff.mpr (mul_ne_zero I_ne_zero h30)
  have hW : 0 < (k*|v4| / (2*‖m‖)) / ‖I*v‖:=by
   have : 0 < |v4|:=abs_pos.mpr hH;positivity
  have ho:=hv.isLittleO.bound hW
  filter_upwards [hU.eventually (hB.mem_nhds hK),
   hY.eventually (hB.mem_nhds hK),
   h20.eventually (isOpen_ball.mem_nhds hN),
   h16.eventually (isOpen_ball.mem_nhds hN),
   hU.eventually ho,hY.eventually ho,self_mem_nhdsWithin] with
   s hpVh hmVh hpB hmB hop hom hs0
  have h23 : 0 < s:=hs0
  have hr : c⁻¹*((s : ℂ)*(I*v))=((s*k : ℝ) : ℂ)*(I*(u₂ - u₁)):=by
   dsimp [v];push_cast;field_simp [h28]
  have hsn : ‖(s : ℂ)*(I*v)‖=s*‖I*v‖:=by
   rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos h23]
  have hg : (k*|v4| / (2*‖m‖)) / ‖I*v‖*(s*‖I*v‖) =
     (k*|v4| / (2*‖m‖))*s:=by field_simp [hE.ne']
  have hZ : (m*starRingEnd ℂ m).re=‖m‖ ^ 2:=by
   rw [mul_conj,ofReal_re,normSq_eq_norm_sq]
  have h17 : |(h (Γ t₀+(s : ℂ)*(I*v))*starRingEnd ℂ m).re -
     (‖m‖ ^ 2+s*k*v4)| ≤ (s*k*|v4|) / 2:=by
   have h38 : ‖h (Γ t₀+(s : ℂ)*(I*v)) - m - ((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))‖ ≤
      (k*|v4| / (2*‖m‖))*s:=by
     have h1 : (Γ t₀+(s : ℂ)*(I*v)) - Γ t₀=(s : ℂ)*(I*v):=by ring
     rw [hhm,h1,show ((s : ℂ)*(I*v)) • c⁻¹=c⁻¹*((s : ℂ)*(I*v)) by
      rw [smul_eq_mul,mul_comm],hr,hsn,hg] at hop
     exact hop
   have hdiff : (h (Γ t₀+(s : ℂ)*(I*v))*starRingEnd ℂ m).re - (‖m‖ ^ 2+s*k*v4) =
      ((h (Γ t₀+(s : ℂ)*(I*v)) - m - ((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
        starRingEnd ℂ m).re:=by
     have hlin : (h (Γ t₀+(s : ℂ)*(I*v)) - m - ((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
          starRingEnd ℂ m =
        h (Γ t₀+(s : ℂ)*(I*v))*starRingEnd ℂ m - m*starRingEnd ℂ m -
          ((s*k : ℝ) : ℂ)*((I*(u₂ - u₁))*starRingEnd ℂ m):=by ring
     rw [hlin,sub_re,sub_re,hZ,re_ofReal_mul]
     dsimp [v4];ring
   rw [hdiff]
   calc
       |((h (Γ t₀+(s : ℂ)*(I*v)) - m - ((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
          starRingEnd ℂ m).re|
      ≤ ‖(h (Γ t₀+(s : ℂ)*(I*v)) - m - ((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
          starRingEnd ℂ m‖:=abs_re_le_norm _
     _=‖h (Γ t₀+(s : ℂ)*(I*v)) - m - ((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))‖*‖m‖:=by
        rw [norm_mul,norm_conj]
     _ ≤ ((k*|v4| / (2*‖m‖))*s)*‖m‖:=mul_le_mul_of_nonneg_right h38 hh.le
     _=(s*k*|v4|) / 2:=by field_simp [hh.ne']
  have h24 : |(h (Γ t₀ - (s : ℂ)*(I*v))*starRingEnd ℂ m).re -
     (‖m‖ ^ 2 - s*k*v4)| ≤ (s*k*|v4|) / 2:=by
   have h39 : ‖h (Γ t₀ - (s : ℂ)*(I*v)) - m+((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))‖ ≤
      (k*|v4| / (2*‖m‖))*s:=by
     have h1 : (Γ t₀ - (s : ℂ)*(I*v)) - Γ t₀=-((s : ℂ)*(I*v)):=by ring
     rw [hhm,h1,show (-((s : ℂ)*(I*v))) • c⁻¹=-(c⁻¹*((s : ℂ)*(I*v))) by
      rw [smul_eq_mul];ring,hr,sub_neg_eq_add,norm_neg,hsn,hg] at hom
     exact hom
   have hdiff : (h (Γ t₀ - (s : ℂ)*(I*v))*starRingEnd ℂ m).re - (‖m‖ ^ 2 - s*k*v4) =
      ((h (Γ t₀ - (s : ℂ)*(I*v)) - m+((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
        starRingEnd ℂ m).re:=by
     have hlin : (h (Γ t₀ - (s : ℂ)*(I*v)) - m+((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
          starRingEnd ℂ m =
        h (Γ t₀ - (s : ℂ)*(I*v))*starRingEnd ℂ m - m*starRingEnd ℂ m +
          ((s*k : ℝ) : ℂ)*((I*(u₂ - u₁))*starRingEnd ℂ m):=by ring
     rw [hlin,add_re,sub_re,hZ,re_ofReal_mul]
     dsimp [v4];ring
   rw [hdiff]
   calc
       |((h (Γ t₀ - (s : ℂ)*(I*v)) - m+((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
          starRingEnd ℂ m).re|
      ≤ ‖(h (Γ t₀ - (s : ℂ)*(I*v)) - m+((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))) *
          starRingEnd ℂ m‖:=abs_re_le_norm _
     _=‖h (Γ t₀ - (s : ℂ)*(I*v)) - m+((s*k : ℝ) : ℂ)*(I*(u₂ - u₁))‖*‖m‖:=by
        rw [norm_mul,norm_conj]
     _ ≤ ((k*|v4| / (2*‖m‖))*s)*‖m‖:=mul_le_mul_of_nonneg_right h39 hh.le
     _=(s*k*|v4|) / 2:=by field_simp [hh.ne']
  refine ⟨hpVh,hmVh,?_⟩
  rcases lt_or_gt_of_ne hH with hneg | hpos
  ·
   right
   rw [abs_of_neg hneg] at h17 h24
   have hsk_pos : 0 < s*k*(-v4):=mul_pos (mul_pos h23 hk) (neg_pos.mpr hneg)
   exact ⟨⟨hpB,by linarith [(abs_le.mp h17).2]⟩,⟨hmB,by linarith [(abs_le.mp h24).1]⟩⟩
  ·
   left
   rw [abs_of_pos hpos] at h17 h24
   have hsk_pos : 0 < s*k*v4:=mul_pos (mul_pos h23 hk) hpos
   exact ⟨⟨hpB,by linarith [(abs_le.mp h17).1]⟩,⟨hmB,by linarith [(abs_le.mp h24).2]⟩⟩
 have hA : (𝓝[Ioi (0 : ℝ)] 0).NeBot:=nhdsGT_neBot 0
 obtain ⟨s,⟨hwp_nK,hwm_nK,hjump_s⟩,hpVh,hmVh,hcases⟩:=(h27.and hS).exists
 let wp : ℂ:=Γ t₀+(s : ℂ)*(I*v)
 let wm : ℂ:=Γ t₀ - (s : ℂ)*(I*v)
 have h4 : ∃ x∈f '' D_cap,x∈v2:=by
  rcases hcases with ⟨hpD,hmE⟩ | ⟨hpE,hmD⟩
  ·
   have hsymm_wm : φ.e.symm wm∈f '' E_main :=
     ⟨h wm,hmE,f.right_inv (by rw [ht];exact hmVh.2)⟩
   have hsymm_wp : φ.e.symm wp∈f '' D_cap :=
     ⟨h wp,hpD,f.right_inv (by rw [ht];exact hpVh.2)⟩
   have hV : wm ∉ U_in:=fun hwIn => Set.disjoint_left.mp h5 hsymm_wm ⟨wm,hwIn,rfl⟩
   have h31 : L89 (fun t => Γ t - wm) 0 1=0 :=
     (hw_vals wm hwm_nK).resolve_right fun he => hV ⟨hwm_nK,he⟩
   have h18 : wp∈U_in:=by
     rcases hw_vals wp hwp_nK with h0 | he
     · exfalso;dsimp only [wp,wm] at h0 h31;rw [h0,h31] at hjump_s;omega
     · exact ⟨hwp_nK,he⟩
   exact ⟨φ.e.symm wp,hsymm_wp,⟨wp,h18,rfl⟩⟩
  ·
   have hsymm_wp : φ.e.symm wp∈f '' E_main :=
     ⟨h wp,hpE,f.right_inv (by rw [ht];exact hpVh.2)⟩
   have hsymm_wm : φ.e.symm wm∈f '' D_cap :=
     ⟨h wm,hmD,f.right_inv (by rw [ht];exact hmVh.2)⟩
   have h12 : wp ∉ U_in:=fun hwIn => Set.disjoint_left.mp h5 hsymm_wp ⟨wp,hwIn,rfl⟩
   have h33 : L89 (fun t => Γ t - wp) 0 1=0 :=
     (hw_vals wp hwp_nK).resolve_right fun he => h12 ⟨hwp_nK,he⟩
   have h21 : wm∈U_in:=by
     rcases hw_vals wm hwm_nK with h0 | he
     · exfalso;dsimp only [wp,wm] at h0 h33;rw [h33,h0] at hjump_s;omega
     · exact ⟨hwm_nK,he⟩
   exact ⟨φ.e.symm wm,hsymm_wm,⟨wm,h21,rfl⟩⟩
 have h9 : f '' D_cap⊆v2:=by
  intro x hxD;by_contra hx_nIn
  have hcov : f '' D_cap⊆v2∪v0:=fun y hy => by
   by_cases h : y∈v2
   · exact Or.inl h
   · exact Or.inr ⟨h11 hy,h⟩
  obtain ⟨x₀,hx0D,hx0In⟩:=h4
  obtain ⟨y,_,hy1,hy2⟩:=hu v2 v0 hm hc hcov
   ⟨x₀,hx0D,hx0In⟩ ⟨x,hxD,⟨h11 hxD,hx_nIn⟩⟩
  exact hy2.2 hy1
 exact ⟨ε₀,hε₀,hw_vals,h6,hUin_open,h9,h5⟩
lemma L11 {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {G : Set X} {eJ : Circle ≃ₜ ↥(frontier G)} (C : LocalCollar eJ) (hC_c0 : C.c=0)
  {Γ : ℝ→ℂ} (hΓ_cont : ContinuousOn Γ (Icc 0 1)) (hΓ_loop : Γ 0=Γ 1)
  {ε₀ : ℤ} (hε₀ : ε₀=1∨ε₀=-1)
  (hw_vals : ∀ w∈(Γ '' Icc 0 1)ᶜ,L89 (fun t => Γ t - w) 0 1=0 ∨
   L89 (fun t => Γ t - w) 0 1=ε₀)
  {s₁ s₂ s_q r_tiny : ℝ} (hs1 : s₁∈Ioo (0 : ℝ) 1) (hs2 : s₂∈Ioo (0 : ℝ) 1)
  (hs_ne : s₁≠s₂) (hsq_mid : s_q∈Ioo (min s₁ s₂) (max s₁ s₂)) (hsq_0 : C.α s_q=0)
  (hr_tiny : 0 < r_tiny) (hr_le : r_tiny ≤ C.r₂)
  (hΓ_half : ∀ t∈Icc (1 / 2 : ℝ) 1,Γ t=C.α (s₂+(2*t - 1)*(s₁ - s₂)))
  (hΓ_out : ∀ t∈Icc (0 : ℝ) (1 / 2),Γ t ∉ ball (0 : ℂ) r_tiny)
  (hα_out : ∀ s∈Icc (0 : ℝ) (min s₁ s₂)∪Icc (max s₁ s₂) 1,C.α s ∉ ball (0 : ℂ) r_tiny) :
  let U_in : Set ℂ:={w∈(Γ '' Icc 0 1)ᶜ | L89 (fun t => Γ t - w) 0 1=ε₀}
  let U_out : Set ℂ:={w∈(Γ '' Icc 0 1)ᶜ | L89 (fun t => Γ t - w) 0 1=0}
  (∀ w∈ball (0 : ℂ) r_tiny \ (C.α '' Icc 0 1),
   (w∈U_in↔w∈L95 0 C.r₁ C.α)∧(w∈U_out↔w∈L91 0 C.r₁ C.α)) ∨
  (∀ w∈ball (0 : ℂ) r_tiny \ (C.α '' Icc 0 1),
   (w∈U_in↔w∈L91 0 C.r₁ C.α)∧(w∈U_out↔w∈L95 0 C.r₁ C.α)):=by
 intro U_in U_out
 have hm : ‖C.α 0 - 0‖=C.r₁:=hC_c0 ▸ C.α_0
 have hi : ‖C.α 1 - 0‖=C.r₁:=hC_c0 ▸ C.α_1
 have hd : ∀ s∈Ioo (0 : ℝ) 1,‖C.α s - 0‖ < C.r₁:=hC_c0 ▸ C.α_int
 obtain ⟨hcC,hlC,_,_,_⟩:=L74 C.hr₁ C.α_cont C.α_inj hm hi hd
 have hsC:=L67 C.hr₁ C.α_cont C.α_inj hm hi hd
 have hf : r_tiny ≤ C.r₁:=le_trans hr_le C.hr₂_lt.le
 have h9 : (0 : ℂ)∈C.α '' Ioo 0 1 :=
  ⟨s_q,⟨lt_of_lt_of_le (lt_min hs1.1 hs2.1) hsq_mid.1.le,lt_of_le_of_lt hsq_mid.2.le (max_lt hs1.2 hs2.2)⟩,hsq_0⟩
 have h6 : ∀ w∈ball (0 : ℂ) r_tiny \ (C.α '' Icc 0 1),w ∉ Γ '' Icc 0 1:=by
  intro w ⟨hwB,hwα⟩ ⟨t,ht,hteq⟩
  by_cases hle : t ≤ 1 / 2
  · exact hΓ_out t ⟨ht.1,hle⟩ (hteq.symm ▸ hwB)
  ·
   push Not at hle
   rw [hΓ_half t ⟨hle.le,ht.2⟩] at hteq
   have hc : s₂+(2*t - 1)*(s₁ - s₂)∈Icc (0 : ℝ) 1:=by
    have hr : 0 ≤ 2*t - 1:=by linarith
    have hp : 2*t - 1 ≤ 1:=by linarith [ht.2]
    constructor <;> nlinarith [hs1.1,hs1.2,hs2.1,hs2.2]
   exact hwα ⟨s₂+(2*t - 1)*(s₁ - s₂),hc,hteq⟩
 have h3 : ∀ t∈Icc (0 : ℝ) (min s₁ s₂ / 2)∪Icc (max s₁ s₂ / 2) 1,
   L90 0 C.r₁ C.α t ∉ ball (0 : ℂ) r_tiny:=by
  intro t ht
  rcases ht with ⟨ht0,hta⟩ | ⟨htb,ht1⟩
  ·
   dsimp [L90];rw [if_pos (by linarith [min_le_left s₁ s₂,hs1.2])]
   exact hα_out (2*t) (Or.inl ⟨by linarith,by linarith⟩)
  ·
   by_cases hle : t ≤ 1 / 2
   ·
    dsimp [L90];rw [if_pos hle]
    exact hα_out (2*t) (Or.inr ⟨by linarith,by linarith⟩)
   ·
    intro hmem
    have hk:=ball_subset_ball hf hmem
    have hn : ‖L90 0 C.r₁ C.α t - 0‖=C.r₁:=by
     dsimp [L90];rw [if_neg hle,add_sub_cancel_left,norm_mul,
       norm_real,norm_eq_abs,abs_of_pos C.hr₁,norm_exp_ofReal_mul_I,mul_one]
    rw [mem_ball,dist_eq_norm] at hk;linarith
 obtain ⟨zL,hzL_b,hzL_in⟩:=_root_.mem_closure_iff.mp (hsC.2.2.2.2.2.2.1 h9)
  (ball (0 : ℂ) r_tiny) isOpen_ball (mem_ball_self hr_tiny)
 obtain ⟨zR,hzR_b,hzR_in⟩:=_root_.mem_closure_iff.mp (hsC.2.2.2.2.2.2.2 h9)
  (ball (0 : ℂ) r_tiny) isOpen_ball (mem_ball_self hr_tiny)
 have h7 : ∀ a b : ℝ,0 < a→a < b→b < 1 →
   ∀ w∈ball (0 : ℂ) r_tiny \ (C.α '' Icc 0 1),
    w∈ball (0 : ℂ) r_tiny \ (L90 0 C.r₁ C.α '' Icc (a / 2) (b / 2)):=by
  intro a b _ _ hb w ⟨hwB,hwα⟩
  refine ⟨hwB,?_⟩
  rintro ⟨t,ht,rfl⟩
  dsimp [L90] at hwα
  rw [if_pos (by linarith [ht.2])] at hwα
  exact hwα ⟨2*t,⟨by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩
 rcases lt_or_gt_of_ne hs_ne.symm with hlt | hgt
 ·
  have hmin_eq : min s₁ s₂=s₂:=min_eq_right hlt.le
  have hmax_eq : max s₁ s₂=s₁:=max_eq_left hlt.le
  rw [hmin_eq,hmax_eq] at h3
  have h12 : 0 < s₁ - s₂:=sub_pos.mpr hlt
  obtain ⟨D,hD⟩:=L9 hΓ_cont hΓ_loop hcC hlC
   (a₁:=1 / 2) (b₁:=1) (a₂:=s₂ / 2) (b₂:=s₁ / 2)
   (φ:=fun t => 1 / 2+(2*t - s₂) / (2*(s₁ - s₂))) (c₀:=0) (r₀:=r_tiny)
   (by norm_num) (by norm_num) le_rfl (by linarith [hs2.1]) (by linarith) (by linarith [hs1.2])
   (by fun_prop) (fun t ⟨ht1,ht2⟩ => ⟨by
    have : 0 ≤ (2*t - s₂) / (2*(s₁ - s₂)):=div_nonneg (by linarith) (by linarith)
    linarith,by
    have : (2*t - s₂) / (2*(s₁ - s₂)) ≤ 1 / 2:=by
     rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
    linarith⟩)
   (by ring) (by field_simp [h12.ne'];ring)
   (fun t ⟨ht1,ht2⟩ => by
    have hh : 1 / 2+(2*t - s₂) / (2*(s₁ - s₂))∈Icc (1 / 2 : ℝ) 1 :=
     ⟨by have : 0 ≤ (2*t - s₂) / (2*(s₁ - s₂)):=div_nonneg (by linarith) (by linarith);linarith,
      by
        have : (2*t - s₂) / (2*(s₁ - s₂)) ≤ 1 / 2:=by
         rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
        linarith⟩
    rw [hΓ_half _ hh]
    dsimp [L90];rw [if_pos (by linarith [hs1.2])]
    congr 1;field_simp [h12.ne'];ring)
   (fun t ht => by
    rcases ht with ⟨ht0,hth⟩ | ⟨ht1,ht1'⟩
    · exact hΓ_out t ⟨ht0,hth⟩
    ·
     have hl : t=1:=le_antisymm ht1' ht1
     rw [hl,← hΓ_loop];exact hΓ_out 0 ⟨le_rfl,by norm_num⟩)
   h3
  have hDL:=hD zL (h7 s₂ s₁ hs2.1 hlt hs1.2 zL ⟨hzL_b,hzL_in.1.2⟩)
  have hDR:=hD zR (h7 s₂ s₁ hs2.1 hlt hs1.2 zR ⟨hzR_b,hzR_in.1.2⟩)
  have hwCL : L89 (fun t => L90 0 C.r₁ C.α t - zL) 0 1=1:=hzL_in.2
  have hwCR : L89 (fun t => L90 0 C.r₁ C.α t - zR) 0 1=0:=hzR_in.2
  have hwΓL:=hw_vals zL (h6 zL ⟨hzL_b,hzL_in.1.2⟩)
  have hwΓR:=hw_vals zR (h6 zR ⟨hzR_b,hzR_in.1.2⟩)
  rcases hε₀ with rfl | rfl
  ·
   left
   have hD0 : D=0:=by rcases hwΓL with h1 | h1 <;> rcases hwΓR with h2 | h2 <;> omega
   intro w hw
   have hDw:=hD w (h7 s₂ s₁ hs2.1 hlt hs1.2 w hw)
   have hw_nΓ:=h6 w hw
   have hw1:=ball_subset_ball hf hw.1
   simp only [U_in,U_out,L95,L91,mem_ofPred_eq,Set.mem_sdiff]
   constructor
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
  ·
   right
   have hDm1 : D=-1:=by rcases hwΓL with h1 | h1 <;> rcases hwΓR with h2 | h2 <;> omega
   intro w hw
   have hDw:=hD w (h7 s₂ s₁ hs2.1 hlt hs1.2 w hw)
   have hw_nΓ:=h6 w hw
   have hw1:=ball_subset_ball hf hw.1
   simp only [U_in,U_out,L95,L91,mem_ofPred_eq,Set.mem_sdiff]
   constructor
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
 ·
  have hmin_eq : min s₁ s₂=s₁:=min_eq_left hgt.le
  have hmax_eq : max s₁ s₂=s₂:=max_eq_right hgt.le
  rw [hmin_eq,hmax_eq] at h3
  have h21 : 0 < s₂ - s₁:=sub_pos.mpr hgt
  let v0 : ℝ→ℂ:=fun t => Γ (1 - t)
  have h4 : ContinuousOn v0 (Icc 0 1) :=
   hΓ_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h5 : v0 0=v0 1:=by simp [v0,hΓ_loop]
  have h8 : ∀ w ∉ Γ '' Icc 0 1,
    L89 (fun t => v0 t - w) 0 1=-L89 (fun t => Γ t - w) 0 1:=by
   intro w hw
   have hc1 : ContinuousOn (fun t => Γ t - w) (Icc 0 1):=hΓ_cont.sub continuousOn_const
   have hn1 : ∀ t∈Icc (0 : ℝ) 1,Γ t - w≠0:=fun t ht h0 => hw ⟨t,ht,sub_eq_zero.mp h0⟩
   have hc2 : ContinuousOn (fun t => v0 t - w) (Icc 0 1):=h4.sub continuousOn_const
   have hn2 : ∀ t∈Icc (0 : ℝ) 1,v0 t - w≠0:=fun t ht h0 =>
    hw ⟨1 - t,⟨by linarith [ht.2],by linarith [ht.1]⟩,sub_eq_zero.mp h0⟩
   have hq:=L69 zero_le_one hc1 hn1
   have ho:=L76 zero_le_one hc1 hn1 (by simp [hΓ_loop])
   have hs:=L76 zero_le_one hc2 hn2 (by simp [h5])
   have he : (2*Real.pi*I : ℂ)≠0:=by simp [pi_ne_zero,I_ne_zero]
   have hj : ((L89 (fun t => v0 t - w) 0 1 : ℤ) : ℂ)*(2*Real.pi*I) =
     ((-L89 (fun t => Γ t - w) 0 1 : ℤ) : ℂ)*(2*Real.pi*I):=by
    push_cast
    have h1 : L92 (fun t => v0 t - w) 0 1=-L92 (fun t => Γ t - w) 0 1:=by
     simpa [v0] using hq
    linear_combination -hs+h1 - ho
   exact Int.cast_injective (mul_right_cancel₀ he hj)
  obtain ⟨D,hD⟩:=L9 h4 h5 hcC hlC
   (a₁:=0) (b₁:=1 / 2) (a₂:=s₁ / 2) (b₂:=s₂ / 2)
   (φ:=fun t => (2*t - s₁) / (2*(s₂ - s₁))) (c₀:=0) (r₀:=r_tiny)
   le_rfl (by norm_num) (by norm_num) (by linarith [hs1.1]) (by linarith) (by linarith [hs2.2])
   (by fun_prop) (fun t ⟨ht1,ht2⟩ => ⟨div_nonneg (by linarith) (by linarith),by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith⟩)
   (by ring) (by field_simp [h21.ne'])
   (fun t ⟨ht1,ht2⟩ => by
    have hg : 1 - (2*t - s₁) / (2*(s₂ - s₁))∈Icc (1 / 2 : ℝ) 1:=by
     have ha : 0 ≤ (2*t - s₁) / (2*(s₂ - s₁)):=div_nonneg (by linarith) (by linarith)
     have hb : (2*t - s₁) / (2*(s₂ - s₁)) ≤ 1 / 2:=by
       rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
     exact ⟨by linarith,by linarith⟩
    dsimp [v0];rw [hΓ_half _ hg]
    dsimp [L90];rw [if_pos (by linarith [hs2.2])]
    congr 1;field_simp [h21.ne'];ring)
   (fun t ht => by
    rcases ht with ⟨ht0,ht0'⟩ | ⟨hth,ht1⟩
    ·
     have hteq : t=0:=le_antisymm ht0' ht0
     rw [hteq];dsimp [v0];rw [sub_zero,← hΓ_loop];exact hΓ_out 0 ⟨le_rfl,by norm_num⟩
    · dsimp [v0];exact hΓ_out (1 - t) ⟨by linarith,by linarith⟩)
   h3
  have hDL:=hD zL (h7 s₁ s₂ hs1.1 hgt hs2.2 zL ⟨hzL_b,hzL_in.1.2⟩)
  have hDR:=hD zR (h7 s₁ s₂ hs1.1 hgt hs2.2 zR ⟨hzR_b,hzR_in.1.2⟩)
  rw [h8 zL (h6 zL ⟨hzL_b,hzL_in.1.2⟩)] at hDL
  rw [h8 zR (h6 zR ⟨hzR_b,hzR_in.1.2⟩)] at hDR
  have hwCL : L89 (fun t => L90 0 C.r₁ C.α t - zL) 0 1=1:=hzL_in.2
  have hwCR : L89 (fun t => L90 0 C.r₁ C.α t - zR) 0 1=0:=hzR_in.2
  have hwΓL:=hw_vals zL (h6 zL ⟨hzL_b,hzL_in.1.2⟩)
  have hwΓR:=hw_vals zR (h6 zR ⟨hzR_b,hzR_in.1.2⟩)
  rcases hε₀ with rfl | rfl
  ·
   right
   have hDm1 : D=-1:=by rcases hwΓL with h1 | h1 <;> rcases hwΓR with h2 | h2 <;> omega
   intro w hw
   have hDw:=hD w (h7 s₁ s₂ hs1.1 hgt hs2.2 w hw)
   have hw_nΓ:=h6 w hw
   rw [h8 w hw_nΓ] at hDw
   have hw1:=ball_subset_ball hf hw.1
   simp only [U_in,U_out,L95,L91,mem_ofPred_eq,Set.mem_sdiff]
   constructor
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
  ·
   left
   have hD0 : D=0:=by rcases hwΓL with h1 | h1 <;> rcases hwΓR with h2 | h2 <;> omega
   intro w hw
   have hDw:=hD w (h7 s₁ s₂ hs1.1 hgt hs2.2 w hw)
   have hw_nΓ:=h6 w hw
   rw [h8 w hw_nΓ] at hDw
   have hw1:=ball_subset_ball hf hw.1
   simp only [U_in,U_out,L95,L91,mem_ofPred_eq,Set.mem_sdiff]
   constructor
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
   · exact ⟨fun h => ⟨⟨hw1,hw.2⟩,by omega⟩,fun h => ⟨hw_nΓ,by omega⟩⟩
private lemma L38 {z₁ z₂ u₁ u₂ : ℂ} {δ η_ang β₁ β₂ : ℝ}
  (hz1_norm : ‖z₁‖=1) (hz2_norm : ‖z₂‖=1) (hu1_norm : ‖u₁‖=1) (hu2_norm : ‖u₂‖=1)
  (hu1_eq : u₁=z₁*exp ((β₁ : ℂ)*I))
  (hu2_eq : u₂=z₁*exp ((β₂ : ℂ)*I))
  (hβ1_neg : β₁ < 0) (hβ1_gt : -2*η_ang < β₁)
  (hβ2_pos : 0 < β₂) (hβ2_lt : β₂ < 2*η_ang)
  (hη_le_8 : η_ang ≤ 1 / 8)
  (hu1_dist : ‖u₁ - z₁‖ < δ / 2) (hu2_dist : ‖u₂ - z₁‖ < δ / 2)
  (hδ_le : δ ≤ ‖z₁ - z₂‖ / 4) (hδ_pos : 0 < δ)
  (hu_ne : u₁≠u₂) (hu_nanti : u₁+u₂≠0) :
  let m : ℂ:=(u₁+u₂) / 2
  let D_cap : Set ℂ:={z∈ball (0 : ℂ) 1 | ‖m‖ ^ 2 < (z*starRingEnd ℂ m).re}
  let E_main : Set ℂ:={z∈ball (0 : ℂ) 1 | (z*starRingEnd ℂ m).re < ‖m‖ ^ 2}
  let c_seg : ℝ→ℂ:=fun t => (1 - (t : ℂ))*u₁+(t : ℂ)*u₂
  z₁∈closure D_cap∧z₂∈closure E_main ∧
   (∀ t∈Icc (0 : ℝ) 1,c_seg t∈closedBall (0 : ℂ) 1∧c_seg t∈closedBall z₁ δ) ∧
   (∀ t∈Ioo (0 : ℝ) 1,c_seg t∈ball (0 : ℂ) 1):=by
 intro m D_cap E_main c_seg
 have h0 : ‖m‖ ^ 2 < (z₁*starRingEnd ℂ m).re:=by
  have hp : ‖m‖ ^ 2=(1+cos (β₂ - β₁)) / 2:=by
   have h1 : ‖m‖ ^ 2=Complex.normSq m:=(normSq_eq_norm_sq m).symm
   rw [h1];dsimp [m];rw [hu1_eq,hu2_eq]
   have hs : (z₁*exp ((β₁ : ℂ)*I)+z₁*exp ((β₂ : ℂ)*I)) / 2 =
     z₁*exp ((β₁ : ℂ)*I)*((1+exp (((β₂ - β₁ : ℝ) : ℂ)*I)) / 2):=by
    rw [ofReal_sub,sub_mul,exp_sub]
    field_simp [exp_ne_zero _]
   rw [hs,normSq_mul,normSq_mul,normSq_eq_norm_sq z₁,hz1_norm,
    normSq_eq_norm_sq (exp _),norm_exp_ofReal_mul_I,one_pow,mul_one,one_mul,
    normSq_div,normSq_ofNat,normSq_apply]
   simp only [add_re,one_re,exp_ofReal_mul_I_re,
    add_im,one_im,exp_ofReal_mul_I_im,zero_add]
   have hsc:=sin_sq_add_cos_sq (β₂ - β₁)
   nlinarith
  have hm : (z₁*starRingEnd ℂ m).re=(cos β₁+cos β₂) / 2:=by
   dsimp [m];rw [hu1_eq,hu2_eq]
   have h1 : z₁*starRingEnd ℂ ((z₁*exp ((β₁ : ℂ)*I) +
     z₁*exp ((β₂ : ℂ)*I)) / 2) =
     ((exp ((-(β₁ : ℂ))*I)+exp ((-(β₂ : ℂ))*I)) / 2):=by
    simp only [map_div₀,map_add,map_mul,conj_ofNat]
    have hzc : z₁*starRingEnd ℂ z₁=1:=by
     rw [Complex.mul_conj',hz1_norm];norm_num
    have hce : ∀ α : ℝ,starRingEnd ℂ (exp ((α : ℂ)*I)) =
       exp ((-(α : ℂ))*I):=fun α => by
     rw [← Complex.exp_conj];congr 1;simp
    rw [hce β₁,hce β₂]
    calc
        z₁*((starRingEnd ℂ z₁*exp (-(β₁ : ℂ)*I) +
          starRingEnd ℂ z₁*exp (-(β₂ : ℂ)*I)) / 2)
      =(z₁*starRingEnd ℂ z₁)*((exp (-(β₁ : ℂ)*I) +
          exp (-(β₂ : ℂ)*I)) / 2):=by ring
     _=_:=by rw [hzc,one_mul]
   rw [h1]
   simp only [div_ofNat_re,add_re,← ofReal_neg,
    exp_ofReal_mul_I_re,cos_neg]
  rw [hp,hm]
  have hc : cos β₁+cos β₂ =
    2*cos ((β₁+β₂) / 2)*cos ((β₂ - β₁) / 2):=by
   have h:=cos_add_cos β₂ β₁
   rw [add_comm (cos β₂),add_comm β₂ β₁] at h;exact h
  have ha : 1+cos (β₂ - β₁)=2*cos ((β₂ - β₁) / 2) ^ 2:=by
   have h:=cos_two_mul ((β₂ - β₁) / 2)
   rw [show 2*((β₂ - β₁) / 2)=β₂ - β₁ by ring] at h;linarith
  rw [hc,ha]
  have h4 : 0 < (β₂ - β₁) / 2:=by linarith only [hβ1_neg,hβ2_pos]
  have hd : (β₂ - β₁) / 2 < Real.pi / 2:=by linarith only [hβ1_gt,hβ2_lt,hη_le_8,pi_gt_three]
  have h9 : 0 < cos ((β₂ - β₁) / 2) :=
   Real.cos_pos_of_mem_Ioo ⟨by linarith only [h4,pi_pos],hd⟩
  have hh : |(β₁+β₂) / 2| < (β₂ - β₁) / 2 :=
   abs_lt.mpr ⟨by linarith only [hβ1_neg,hβ2_pos],by linarith only [hβ1_neg,hβ2_pos]⟩
  have hi : cos ((β₂ - β₁) / 2) < cos ((β₁+β₂) / 2):=by
   rw [← cos_abs ((β₁+β₂) / 2)]
   exact strictAntiOn_cos ⟨abs_nonneg _,by linarith only [hh,hd,pi_pos]⟩
    ⟨h4.le,by linarith only [hd,pi_pos]⟩ hh
  nlinarith only [h9,hi]
 have h5 : (z₂*starRingEnd ℂ m).re < ‖m‖ ^ 2:=by
  have hb : ‖m - z₁‖ < δ / 2:=by
   have h1 : m - z₁=((u₁ - z₁)+(u₂ - z₁)) / 2:=by dsimp [m];ring
   rw [h1,norm_div,norm_ofNat]
   linarith [norm_add_le (u₁ - z₁) (u₂ - z₁)]
  have h6 : ‖u₁ - m‖ < δ / 2:=by
   have h1 : u₁ - m=((u₁ - z₁) - (u₂ - z₁)) / 2:=by dsimp [m];ring
   rw [h1,norm_div,norm_ofNat]
   linarith [norm_sub_le (u₁ - z₁) (u₂ - z₁)]
  have hk : ‖u₁ - m‖ ^ 2=1 - ‖m‖ ^ 2:=by
   have h1 : ‖u₁ - m‖ ^ 2=‖u₁‖ ^ 2 - 2*(u₁*starRingEnd ℂ m).re+‖m‖ ^ 2:=by
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    simp only [normSq_apply,sub_re,sub_im,mul_re,
     conj_re,conj_im]
    ring
   have hf : (u₁*starRingEnd ℂ m).re=‖m‖ ^ 2:=by
    have hx:=normSq_eq_norm_sq u₁;rw [hu1_norm,one_pow,normSq_apply] at hx
    have hq:=normSq_eq_norm_sq u₂;rw [hu2_norm,one_pow,normSq_apply] at hq
    have hu : ‖m‖ ^ 2=Complex.normSq m:=(normSq_eq_norm_sq m).symm
    rw [hu];dsimp [m]
    rw [normSq_div,normSq_ofNat,normSq_apply]
    simp only [map_div₀,map_add,conj_ofNat,mul_re,div_ofNat_re,
     div_ofNat_im,add_re,add_im,conj_re,conj_im]
    nlinarith
   rw [hu1_norm,one_pow,hf] at h1;linarith
  have h8 : δ / 2 < ‖z₂ - m‖:=by
   have hv : ‖z₁ - z₂‖ ≤ ‖m - z₁‖+‖z₂ - m‖:=by
    calc
        ‖z₁ - z₂‖=‖(z₂ - m)+(m - z₁)‖:=by rw [norm_sub_rev];ring_nf
     _ ≤ ‖z₂ - m‖+‖m - z₁‖:=norm_add_le _ _
     _=‖m - z₁‖+‖z₂ - m‖:=add_comm _ _
   linarith
  have hg : ‖z₂ - m‖ ^ 2=1 - 2*(z₂*starRingEnd ℂ m).re+‖m‖ ^ 2:=by
   have h1 : ‖z₂ - m‖ ^ 2=‖z₂‖ ^ 2 - 2*(z₂*starRingEnd ℂ m).re+‖m‖ ^ 2:=by
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    simp only [normSq_apply,sub_re,sub_im,mul_re,
     conj_re,conj_im]
    ring
   rwa [hz2_norm,one_pow] at h1
  have hl : ‖u₁ - m‖ ^ 2 < ‖z₂ - m‖ ^ 2:=by nlinarith [norm_nonneg (u₁ - m)]
  linarith
 refine ⟨?_,?_,?_,?_⟩
 ·
  rw [Metric.mem_closure_iff]
  intro r_e hr_e
  let t : ℝ:=max (1 / 2) (max (1 - r_e / 2) ((‖m‖ ^ 2 / (z₁*starRingEnd ℂ m).re+1) / 2))
  have he : 0 < (z₁*starRingEnd ℂ m).re:=lt_of_le_of_lt (sq_nonneg _) h0
  have hj : ‖m‖ ^ 2 / (z₁*starRingEnd ℂ m).re < 1:=(div_lt_one he).mpr h0
  have ht_lt1 : t < 1:=max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  have ht_pos : 0 < t:=lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  refine ⟨(t : ℂ)*z₁,⟨?_,?_⟩,?_⟩
  ·
   rw [mem_ball,dist_zero_right,norm_mul,norm_real,norm_eq_abs,
    abs_of_pos ht_pos,hz1_norm,mul_one];exact ht_lt1
  ·
   rw [mul_assoc,re_ofReal_mul]
   have h1 : (‖m‖ ^ 2 / (z₁*starRingEnd ℂ m).re+1) / 2 ≤ t :=
    le_trans (le_max_right _ _) (le_max_right _ _)
   have h2 : ‖m‖ ^ 2 / (z₁*starRingEnd ℂ m).re < t:=by linarith only [h1,hj]
   exact (div_lt_iff₀ he).mp h2
  ·
   rw [dist_eq_norm,show z₁ - (t : ℂ)*z₁=((1 - t : ℝ) : ℂ)*z₁ by push_cast;ring,
    norm_mul,norm_real,norm_eq_abs,abs_of_pos (sub_pos.mpr ht_lt1),hz1_norm,mul_one]
   have h1 : 1 - r_e / 2 ≤ t:=le_trans (le_max_left _ _) (le_max_right _ _)
   linarith only [h1,hr_e]
 ·
  rw [Metric.mem_closure_iff]
  intro r_e hr_e
  let t : ℝ:=max (1 / 2) (1 - r_e / 2)
  have ht_lt1 : t < 1:=max_lt (by norm_num) (by linarith only [hr_e])
  have ht_pos : 0 < t:=lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have h7 : 0 < ‖m‖ ^ 2:=by
   have : m≠0:=div_ne_zero hu_nanti two_ne_zero
   exact sq_pos_of_pos (norm_pos_iff.mpr this)
  refine ⟨(t : ℂ)*z₂,⟨?_,?_⟩,?_⟩
  ·
   rw [mem_ball,dist_zero_right,norm_mul,norm_real,norm_eq_abs,
    abs_of_pos ht_pos,hz2_norm,mul_one];exact ht_lt1
  ·
   rw [mul_assoc,re_ofReal_mul]
   rcases le_or_gt (z₂*starRingEnd ℂ m).re 0 with hle | hpos
   · nlinarith only [ht_pos,hle,h7]
   · nlinarith only [ht_lt1,hpos,h5]
  ·
   rw [dist_eq_norm,show z₂ - (t : ℂ)*z₂=((1 - t : ℝ) : ℂ)*z₂ by push_cast;ring,
    norm_mul,norm_real,norm_eq_abs,abs_of_pos (sub_pos.mpr ht_lt1),hz2_norm,mul_one]
   have h1 : 1 - r_e / 2 ≤ t:=le_max_right _ _
   linarith only [h1,hr_e]
 ·
  intro t ht
  have h1t : 0 ≤ 1 - t:=sub_nonneg.mpr ht.2
  constructor
  ·
   rw [mem_closedBall,dist_zero_right]
   calc
      ‖c_seg t‖ ≤ ‖((1 - t : ℝ) : ℂ)*u₁‖+‖(t : ℂ)*u₂‖:=by
       dsimp [c_seg];push_cast;exact norm_add_le _ _
    _=(1 - t)*1+t*1:=by
       rw [norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,
         norm_eq_abs,abs_of_nonneg h1t,abs_of_nonneg ht.1,hu1_norm,hu2_norm]
    _=1:=by ring
  ·
   rw [mem_closedBall,dist_eq_norm]
   have hr : c_seg t - z₁=((1 - t : ℝ) : ℂ)*(u₁ - z₁)+(t : ℂ)*(u₂ - z₁):=by
    dsimp [c_seg];push_cast;ring
   rw [hr]
   calc
      ‖((1 - t : ℝ) : ℂ)*(u₁ - z₁)+(t : ℂ)*(u₂ - z₁)‖
     ≤ ‖((1 - t : ℝ) : ℂ)*(u₁ - z₁)‖+‖(t : ℂ)*(u₂ - z₁)‖:=norm_add_le _ _
    _=(1 - t)*‖u₁ - z₁‖+t*‖u₂ - z₁‖:=by
       rw [norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,
         norm_eq_abs,abs_of_nonneg h1t,abs_of_nonneg ht.1]
    _ ≤ (1 - t)*(δ / 2)+t*(δ / 2):=by nlinarith only [ht.1,h1t,hu1_dist,hu2_dist]
    _ ≤ δ:=by linarith only [hδ_pos]
 ·
  intro t ht
  have hn : (u₁*starRingEnd ℂ u₂).re < 1:=by
   have hsq : 0 < ‖u₁ - u₂‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))
   have hw : ‖u₁ - u₂‖ ^ 2=2 - 2*(u₁*starRingEnd ℂ u₂).re:=by
    rw [← normSq_eq_norm_sq,normSq_apply]
    have h2:=normSq_eq_norm_sq u₁;rw [hu1_norm,one_pow,normSq_apply] at h2
    have h3:=normSq_eq_norm_sq u₂;rw [hu2_norm,one_pow,normSq_apply] at h3
    simp only [sub_re,sub_im,mul_re,conj_re,conj_im]
    linarith only [h2,h3]
   linarith only [hsq,hw]
  have hsq : ‖c_seg t‖ ^ 2 < 1:=by
   have h1 : ‖c_seg t‖ ^ 2=(1 - t) ^ 2+t ^ 2+2*(1 - t)*t*(u₁*starRingEnd ℂ u₂).re:=by
    dsimp [c_seg];rw [← normSq_eq_norm_sq,normSq_apply]
    have h2:=normSq_eq_norm_sq u₁;rw [hu1_norm,one_pow,normSq_apply] at h2
    have h3:=normSq_eq_norm_sq u₂;rw [hu2_norm,one_pow,normSq_apply] at h3
    simp only [add_re,add_im,mul_re,mul_im,
     sub_re,sub_im,one_re,one_im,ofReal_re,
     ofReal_im,conj_re,conj_im]
    linear_combination (1 - t) ^ 2*h2+t ^ 2*h3
   have ho : 0 < (1 - t)*t:=mul_pos (sub_pos.mpr ht.2) ht.1
   nlinarith only [h1,hn,ho]
  rw [mem_ball,dist_zero_right];nlinarith only [hsq,norm_nonneg (c_seg t)]
private lemma L33 {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G) (eJ : Circle ≃ₜ ↥(frontier G))
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  (F : ↥(closedBall (0 : ℂ) 1)→↥(closure G)) (hF_cont : Continuous F)
  (hF_ball : ∀ (z : ℂ) (hz : z∈ball (0 : ℂ) 1),(F ⟨z,ball_subset_closedBall hz⟩ : X)=f z)
  (φ : HoloChart X) (C : LocalCollar eJ) (hC_φ : C.φ=φ) (hC_c0 : C.c=0)
  {W : Set X} (hG_one_side : Disjoint G (C.Spos∩W)∨Disjoint G (C.Sneg∩W))
  {z₁ z₂ u₁ u₂ : ℂ} (hz₁ : z₁∈closedBall (0 : ℂ) 1) (hz₂ : z₂∈closedBall (0 : ℂ) 1)
  {q : X} (hq_fr : q∈frontier G) (hq_0 : φ.e q=0) (hq_src : q∈φ.source)
  (hFz1_q : (F ⟨z₁,hz₁⟩ : X)=q) (hFz2_q : (F ⟨z₂,hz₂⟩ : X)=q)
  (hu₁_sph : u₁∈sphere (0 : ℂ) 1) (hu₂_sph : u₂∈sphere (0 : ℂ) 1)
  (hu_ne : u₁≠u₂) (hu_nanti : u₁+u₂≠0)
  (hu₁_ne_q : (F ⟨u₁,sphere_subset_closedBall hu₁_sph⟩ : X)≠q)
  (hu₂_ne_q : (F ⟨u₂,sphere_subset_closedBall hu₂_sph⟩ : X)≠q)
  {ρ_q ρ_sm s_q η_α s₁ s₂ : ℝ}
  (hρq_pos : 0 < ρ_q) (hρq_lt_4 : ρ_q < 1 / 4) (hρq_lt_r2 : ρ_q < C.r₂)
  (hρsm_le_q : ρ_sm ≤ ρ_q)
  (hball_ρq_sub_1 : ball (0 : ℂ) ρ_q⊆ball (0 : ℂ) 1)
  (hball_ρq_sub_W : φ.e.symm '' ball (0 : ℂ) ρ_q⊆W)
  (hf0_out : f 0 ∉ φ.e.symm '' ball (0 : ℂ) ρ_q)
  (hsq_Ioo : s_q∈Ioo (0 : ℝ) 1) (hsq_0 : C.α s_q=0)
  (hηα_sub_Ioo : Icc (s_q - η_α) (s_q+η_α)⊆Ioo (0 : ℝ) 1)
  (hηα_in_ρq : ∀ s∈Icc (s_q - η_α) (s_q+η_α),C.α s∈ball (0 : ℂ) ρ_q)
  (hs1_Ioo : s₁∈Ioo (0 : ℝ) 1) (hs2_Ioo : s₂∈Ioo (0 : ℝ) 1) (hs_ne : s₁≠s₂)
  (hs1_near : s₁∈Icc (s_q - η_α) (s_q+η_α)) (hs2_near : s₂∈Icc (s_q - η_α) (s_q+η_α))
  (hz1_cl_D : z₁∈closure {z∈ball (0 : ℂ) 1 | ‖(u₁+u₂) / 2‖ ^ 2 < (z*starRingEnd ℂ ((u₁+u₂) / 2)).re})
  (hz2_cl_E : z₂∈closure {z∈ball (0 : ℂ) 1 | (z*starRingEnd ℂ ((u₁+u₂) / 2)).re < ‖(u₁+u₂) / 2‖ ^ 2})
  {β_seg : ℝ→ℂ}
  (hβ_mem_sm : ∀ t∈Icc (0 : ℝ) 1,β_seg t∈ball (0 : ℂ) ρ_sm)
  (hβ_cont : ContinuousOn β_seg (Icc 0 1))
  (hβ_Ioo_eq : ∀ t∈Ioo (0 : ℝ) 1,β_seg t=φ.e (f ((1 - (t : ℂ))*u₁+(t : ℂ)*u₂)))
  (hβ_inj : InjOn β_seg (Ioo 0 1))
  (hβ_symm_G : ∀ t∈Ioo (0 : ℝ) 1,φ.e.symm (β_seg t)∈G ∧
    φ.e.symm (β_seg t)=f ((1 - (t : ℂ))*u₁+(t : ℂ)*u₂))
  (hm_src : f ((u₁+u₂) / 2)∈φ.source)
  (hβ_sd : HasStrictDerivAt β_seg (deriv (φ.e ∘ f) ((u₁+u₂) / 2)*(u₂ - u₁)) (1 / 2))
  (ha1_fr : (F ⟨u₁,sphere_subset_closedBall hu₁_sph⟩ : X)∈frontier G)
  (hb1_fr : (F ⟨u₂,sphere_subset_closedBall hu₂_sph⟩ : X)∈frontier G)
  (ha1_src : (F ⟨u₁,sphere_subset_closedBall hu₁_sph⟩ : X)∈φ.source)
  (hb1_src : (F ⟨u₂,sphere_subset_closedBall hu₂_sph⟩ : X)∈φ.source)
  (hβ0_eq : β_seg 0=φ.e (F ⟨u₁,sphere_subset_closedBall hu₁_sph⟩ : X))
  (hβ1_eq : β_seg 1=φ.e (F ⟨u₂,sphere_subset_closedBall hu₂_sph⟩ : X))
  (hs1_eq : C.α s₁=φ.e (F ⟨u₁,sphere_subset_closedBall hu₁_sph⟩ : X))
  (hs2_eq : C.α s₂=φ.e (F ⟨u₂,sphere_subset_closedBall hu₂_sph⟩ : X))
  (h0_in_cl_not_open : ∀ {U_in : Set ℂ},IsOpen U_in→U_in⊆ball (0 : ℂ) ρ_q →
    f '' {z∈ball (0 : ℂ) 1 | ‖(u₁+u₂) / 2‖ ^ 2 < (z*starRingEnd ℂ ((u₁+u₂) / 2)).re} ⊆
     φ.e.symm '' U_in →
    Disjoint (f '' {z∈ball (0 : ℂ) 1 | (z*starRingEnd ℂ ((u₁+u₂) / 2)).re < ‖(u₁+u₂) / 2‖ ^ 2})
     (φ.e.symm '' U_in) →
    (0 : ℂ)∈closure U_in∧(0 : ℂ) ∉ U_in) : False:=by
 let m : ℂ:=(u₁+u₂) / 2
 let v3 : ℝ→ℂ:=fun t => (1 - (t : ℂ))*u₁+(t : ℂ)*u₂
 have h9 : v3 (1 / 2)=m:=by dsimp [v3,m];push_cast;ring
 let Γ : ℝ→ℂ:=fun t =>
  if t ≤ 1 / 2 then β_seg (2*t) else C.α (s₂+(2*t - 1)*(s₁ - s₂))
 have hp : ∀ t∈Icc (1 / 2 : ℝ) 1,Γ t=C.α (s₂+(2*t - 1)*(s₁ - s₂)):=fun t ht' => by
  dsimp [Γ]
  split_ifs with hle
  ·
    have hteq : t=1 / 2:=le_antisymm hle ht'.1
    subst hteq
    rw [show (2 : ℝ)*(1 / 2)=1 by norm_num,hβ1_eq,← hs2_eq]
    congr 1;ring
  · rfl
 have hq : ContinuousOn Γ (Icc 0 1):=by
  have hU : Icc (0 : ℝ) 1=Icc 0 (1 / 2)∪Icc (1 / 2) 1:=by
    ext t;simp only [mem_Icc,mem_union];constructor <;> intro h
    ·
     rcases le_total t (1 / 2) with hle | hge
     · exact Or.inl ⟨h.1,hle⟩
     · exact Or.inr ⟨hge,h.2⟩
    · rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
  rw [hU]
  have hm : ContinuousOn (fun t : ℝ => 2*t) (Icc 0 (1 / 2)) :=
    (continuous_const.mul continuous_id).continuousOn
  have h1 : ContinuousOn Γ (Icc 0 (1 / 2)) :=
    (hβ_cont.comp hm
     fun t ht' => ⟨by linarith only [ht'.1],by linarith only [ht'.2]⟩).congr fun t ht' => by
       dsimp [Γ];rw [if_pos ht'.2]
  have hk : ContinuousOn (fun t : ℝ => s₂+(2*t - 1)*(s₁ - s₂)) (Icc (1 / 2) 1) :=
    (continuous_const.add (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)).continuousOn
  have h2 : ContinuousOn Γ (Icc (1 / 2) 1) :=
    (C.α_cont.comp hk
     fun t ht' => by
       have h2t0 : 0 ≤ 2*t - 1:=by linarith only [ht'.1]
       have h2t1 : 2*t - 1 ≤ 1:=by linarith only [ht'.2]
       exact ⟨by nlinarith only [h2t0,h2t1,hs1_Ioo.1,hs2_Ioo.1],
         by nlinarith only [h2t0,h2t1,hs1_Ioo.2,hs2_Ioo.2]⟩).congr
     fun t ht' => hp t ht'
  exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
 have ho : Γ 0=Γ 1:=by
  dsimp [Γ];rw [if_pos (by norm_num),if_neg (by norm_num),mul_zero,hβ0_eq,← hs1_eq]
  congr 1;ring
 have h6 : ∀ s∈Icc (s_q - η_α) (s_q+η_α),
    φ.e.symm (C.α s)∈frontier G:=by
  intro s hs'
  have hM:=hηα_sub_Ioo hs'
  have hsrc:=hC_φ ▸ C.harc_src (C.a+s*(C.b - C.a))
    ⟨by nlinarith only [hM.1,C.hab],by nlinarith only [hM.2,C.hab]⟩
  dsimp [LocalCollar.α];rw [hC_φ,φ.left_inv hsrc];exact (eJ _).2
 have hv : InjOn Γ (Ico 0 1):=by
  have hQ : ∀ t₁∈Ioo (0 : ℝ) (1 / 2),∀ s∈Icc (s_q - η_α) (s_q+η_α),β_seg (2*t₁)≠C.α s:=by
    intro t₁ ht₁ s hs' heq
    have hG1:=(hβ_symm_G (2*t₁) ⟨by linarith only [ht₁.1],by linarith only [ht₁.2]⟩).1
    rw [heq] at hG1
    exact (hG.frontier_eq ▸ h6 s hs').2 hG1
  intro t₁ ht₁ t₂ ht₂ heq
  by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
  ·
    dsimp [Γ] at heq;rw [if_pos h1,if_pos h2] at heq
    by_cases h10 : t₁=0
    ·
     subst h10;rw [mul_zero,hβ0_eq,← hs1_eq] at heq
     by_cases h20 : t₂=0
     · exact h20.symm
     ·
       by_cases h2h : t₂=1 / 2
       ·
         subst h2h;rw [show (2 : ℝ)*(1 / 2)=1 by norm_num,hβ1_eq,← hs2_eq] at heq
         exact absurd (C.α_inj (Ioo_subset_Icc_self hs1_Ioo) (Ioo_subset_Icc_self hs2_Ioo) heq) hs_ne
       · exact absurd heq.symm (hQ t₂ ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),lt_of_le_of_ne h2 h2h⟩ s₁ hs1_near)
    ·
     by_cases h1h : t₁=1 / 2
     ·
       subst h1h;rw [show (2 : ℝ)*(1 / 2)=1 by norm_num,hβ1_eq,← hs2_eq] at heq
       by_cases h20 : t₂=0
       ·
         subst h20;rw [mul_zero,hβ0_eq,← hs1_eq] at heq
         exact absurd (C.α_inj (Ioo_subset_Icc_self hs2_Ioo) (Ioo_subset_Icc_self hs1_Ioo) heq).symm hs_ne
       ·
         by_cases h2h : t₂=1 / 2
         · exact h2h.symm
         · exact absurd heq.symm (hQ t₂ ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),lt_of_le_of_ne h2 h2h⟩ s₂ hs2_near)
     ·
       by_cases h20 : t₂=0
       ·
         subst h20;rw [mul_zero,hβ0_eq,← hs1_eq] at heq
         exact absurd heq (hQ t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),lt_of_le_of_ne h1 h1h⟩ s₁ hs1_near)
       ·
         by_cases h2h : t₂=1 / 2
         ·
          subst h2h;rw [show (2 : ℝ)*(1 / 2)=1 by norm_num,hβ1_eq,← hs2_eq] at heq
          exact absurd heq (hQ t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),lt_of_le_of_ne h1 h1h⟩ s₂ hs2_near)
         ·
          have h1p:=lt_of_le_of_ne ht₁.1 (Ne.symm h10)
          have h1q:=lt_of_le_of_ne h1 h1h
          have h2p:=lt_of_le_of_ne ht₂.1 (Ne.symm h20)
          have h2q:=lt_of_le_of_ne h2 h2h
          have h13:=hβ_inj ⟨by linarith only [h1p],by linarith only [h1q]⟩
            ⟨by linarith only [h2p],by linarith only [h2q]⟩ heq
          linarith only [h13]
  ·
    dsimp [Γ] at heq;rw [if_pos h1,if_neg h2] at heq
    have h2t0 : 0 < 2*t₂ - 1:=by linarith only [not_le.mp h2]
    have h2t1 : 2*t₂ - 1 < 1:=by linarith only [ht₂.2]
    have harg_near : s₂+(2*t₂ - 1)*(s₁ - s₂)∈Icc (s_q - η_α) (s_q+η_α) :=
     ⟨by nlinarith only [h2t0,h2t1,hs1_near.1,hs2_near.1],
      by nlinarith only [h2t0,h2t1,hs1_near.2,hs2_near.2]⟩
    by_cases h10 : t₁=0
    ·
     subst h10;rw [mul_zero,hβ0_eq,← hs1_eq] at heq
     have harg_Icc:=Ioo_subset_Icc_self (hηα_sub_Ioo harg_near)
     have hse:=C.α_inj (Ioo_subset_Icc_self hs1_Ioo) harg_Icc heq
     have hmul : (2 - 2*t₂)*(s₁ - s₂)=0:=by linarith only [hse]
     rcases mul_eq_zero.mp hmul with h | h
     · linarith only [h,h2t1]
     · exact absurd (sub_eq_zero.mp h) hs_ne
    ·
     by_cases h1h : t₁=1 / 2
     ·
       subst h1h;rw [show (2 : ℝ)*(1 / 2)=1 by norm_num,hβ1_eq,← hs2_eq] at heq
       have harg_Icc:=Ioo_subset_Icc_self (hηα_sub_Ioo harg_near)
       have hse:=C.α_inj (Ioo_subset_Icc_self hs2_Ioo) harg_Icc heq
       have hmul : (2*t₂ - 1)*(s₁ - s₂)=0:=by linarith only [hse]
       rcases mul_eq_zero.mp hmul with h | h
       · linarith only [h,h2t0]
       · exact absurd (sub_eq_zero.mp h) hs_ne
     · exact absurd heq (hQ t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),lt_of_le_of_ne h1 h1h⟩ _ harg_near)
  ·
    dsimp [Γ] at heq;rw [if_neg h1,if_pos h2] at heq
    have h2t0 : 0 < 2*t₁ - 1:=by linarith only [not_le.mp h1]
    have h2t1 : 2*t₁ - 1 < 1:=by linarith only [ht₁.2]
    have harg_near : s₂+(2*t₁ - 1)*(s₁ - s₂)∈Icc (s_q - η_α) (s_q+η_α) :=
     ⟨by nlinarith only [h2t0,h2t1,hs1_near.1,hs2_near.1],
      by nlinarith only [h2t0,h2t1,hs1_near.2,hs2_near.2]⟩
    by_cases h20 : t₂=0
    ·
     subst h20;rw [mul_zero,hβ0_eq,← hs1_eq] at heq
     have harg_Icc:=Ioo_subset_Icc_self (hηα_sub_Ioo harg_near)
     have hse:=C.α_inj harg_Icc (Ioo_subset_Icc_self hs1_Ioo) heq
     have hmul : (2 - 2*t₁)*(s₁ - s₂)=0:=by linarith only [hse]
     rcases mul_eq_zero.mp hmul with h | h
     · linarith only [h,h2t1]
     · exact absurd (sub_eq_zero.mp h) hs_ne
    ·
     by_cases h2h : t₂=1 / 2
     ·
       subst h2h;rw [show (2 : ℝ)*(1 / 2)=1 by norm_num,hβ1_eq,← hs2_eq] at heq
       have harg_Icc:=Ioo_subset_Icc_self (hηα_sub_Ioo harg_near)
       have hse:=C.α_inj harg_Icc (Ioo_subset_Icc_self hs2_Ioo) heq
       have hmul : (2*t₁ - 1)*(s₁ - s₂)=0:=by linarith only [hse]
       rcases mul_eq_zero.mp hmul with h | h
       · linarith only [h,h2t0]
       · exact absurd (sub_eq_zero.mp h) hs_ne
     · exact absurd heq.symm (hQ t₂ ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),lt_of_le_of_ne h2 h2h⟩ _ harg_near)
  ·
    dsimp [Γ] at heq;rw [if_neg h1,if_neg h2] at heq
    have hF : s₂+(2*t₁ - 1)*(s₁ - s₂)∈Icc (0 : ℝ) 1:=by
     have ha : 0 < 2*t₁ - 1:=by linarith only [not_le.mp h1]
     have hb : 2*t₁ - 1 < 1:=by linarith only [ht₁.2]
     exact ⟨by nlinarith only [ha,hb,hs1_Ioo.1,hs2_Ioo.1],by nlinarith only [ha,hb,hs1_Ioo.2,hs2_Ioo.2]⟩
    have hN : s₂+(2*t₂ - 1)*(s₁ - s₂)∈Icc (0 : ℝ) 1:=by
     have ha : 0 < 2*t₂ - 1:=by linarith only [not_le.mp h2]
     have hb : 2*t₂ - 1 < 1:=by linarith only [ht₂.2]
     exact ⟨by nlinarith only [ha,hb,hs1_Ioo.1,hs2_Ioo.1],by nlinarith only [ha,hb,hs1_Ioo.2,hs2_Ioo.2]⟩
    have hse:=C.α_inj hF hN heq
    have hmul : 2*(t₁ - t₂)*(s₁ - s₂)=0:=by linarith only [hse]
    rcases mul_eq_zero.mp hmul with h | h
    · linarith only [h]
    · exact absurd (sub_eq_zero.mp h) hs_ne
 have hD : HasStrictDerivAt Γ (deriv (φ.e ∘ f) m*(u₂ - u₁)*((2 : ℝ) : ℂ)) (1 / 4):=by
  have h16 : HasStrictDerivAt (fun t : ℝ => 2*t) 2 (1 / 4):=by
    simpa using (hasStrictDerivAt_id (1 / 4 : ℝ)).const_mul (2 : ℝ)
  have h12 : (2 : ℝ)*(1 / 4)=1 / 2:=by norm_num
  have hu : HasStrictDerivAt β_seg (deriv (φ.e ∘ f) m*(u₂ - u₁)) (2*(1 / 4 : ℝ)):=by
    rwa [h12]
  have hS:=hu.scomp (1 / 4 : ℝ) h16
  have hC : (2 : ℝ) • (deriv (φ.e ∘ f) m*(u₂ - u₁)) =
     deriv (φ.e ∘ f) m*(u₂ - u₁)*((2 : ℝ) : ℂ):=by
    rw [real_smul];ring
  rw [hC] at hS
  refine hS.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with t ht'
  dsimp [Γ];rw [if_pos (mem_Iio.mp ht').le]
 obtain ⟨ε₀,hε₀,hw_vals,hUin_sub,hUin_open,hD_sub,hE_disj⟩ :=
  L80 hG f hs ht hf hi φ hu₁_sph hu₂_sph hu_ne hu_nanti hρq_pos hρq_lt_4
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 / 4 : ℝ)∈Ioo 0 1) hq ho hv
    (by
     rintro _ ⟨t,ht',rfl⟩;dsimp [Γ];split_ifs with hle
     · exact ball_subset_ball hρsm_le_q (hβ_mem_sm (2*t) ⟨by linarith only [ht'.1],by linarith only [hle]⟩)
     ·
       have h2t0 : 0 < 2*t - 1:=by linarith only [not_le.mp hle]
       have h2t1 : 2*t - 1 ≤ 1:=by linarith only [ht'.2]
       exact hηα_in_ρq _ ⟨by nlinarith only [h2t0,h2t1,hs1_near.1,hs2_near.1],
         by nlinarith only [h2t0,h2t1,hs1_near.2,hs2_near.2]⟩)
    (by
     rintro _ ⟨_,⟨t,ht',rfl⟩,rfl⟩;dsimp [Γ];split_ifs with hle
     ·
       by_cases h0 : t=0
       · right;subst h0;rw [mul_zero,hβ0_eq,φ.left_inv ha1_src];exact ha1_fr
       ·
         by_cases hh : t=1 / 2
         · right;subst hh;rw [show (2 : ℝ)*(1 / 2)=1 by norm_num,hβ1_eq,φ.left_inv hb1_src];exact hb1_fr
         ·
          left;have ht_Ioo : 2*t∈Ioo (0 : ℝ) 1 :=
            ⟨by linarith only [lt_of_le_of_ne ht'.1 (Ne.symm h0)],by linarith only [lt_of_le_of_ne hle hh]⟩
          rw [(hβ_symm_G (2*t) ht_Ioo).2];exact ⟨v3 (2*t),⟨2*t,ht_Ioo,rfl⟩,rfl⟩
     ·
       right
       have h2t0 : 0 < 2*t - 1:=by linarith only [not_le.mp hle]
       have h2t1 : 2*t - 1 ≤ 1:=by linarith only [ht'.2]
       exact h6 _ ⟨by nlinarith only [h2t0,h2t1,hs1_near.1,hs2_near.1],
         by nlinarith only [h2t0,h2t1,hs1_near.2,hs2_near.2]⟩)
    hm_src (by dsimp [Γ];rw [if_pos (by norm_num),show (2 : ℝ)*(1 / 4)=1 / 2 by norm_num,
     hβ_Ioo_eq (1 / 2) (by norm_num)];exact congrArg (fun z => φ.e (f z)) (by push_cast;ring))
    hD hf0_out
 obtain ⟨h0_cl,h0_nUin⟩:=h0_in_cl_not_open hUin_open hUin_sub hD_sub hE_disj
 have hl : (0 : ℂ)∈Γ '' Icc 0 1:=by
  by_contra h0_nK
  have hV : L89 (fun t => Γ t - 0) 0 1=0 :=
    (hw_vals 0 h0_nK).resolve_right fun he => h0_nUin ⟨h0_nK,he⟩
  have h17:=L21 hq ho h0_nK
  rw [hV] at h17
  obtain ⟨δ₀,hδ0_pos,hδ0_sub⟩:=Metric.mem_nhds_iff.mp h17
  obtain ⟨w,hw_in,hw_dist⟩:=Metric.mem_closure_iff.mp h0_cl δ₀ hδ0_pos
  have hw0 : L89 (fun t => Γ t - w) 0 1=0 :=
    hδ0_sub (by rw [mem_ball,dist_comm];exact hw_dist)
  have hwe:=hw_in.2;rw [hw0] at hwe;rcases hε₀ with rfl | rfl <;> omega
 have hL : (0 : ℂ) ∉ β_seg '' Icc 0 1:=by
  rintro ⟨t,ht',ht0⟩
  by_cases h0 : t=0
  ·
    subst h0;rw [hβ0_eq] at ht0;apply hu₁_ne_q
    have:=congrArg φ.e.symm (ht0.trans hq_0.symm)
    rwa [φ.left_inv ha1_src,φ.left_inv hq_src] at this
  ·
    by_cases h1 : t=1
    ·
     subst h1;rw [hβ1_eq] at ht0;apply hu₂_ne_q
     have:=congrArg φ.e.symm (ht0.trans hq_0.symm)
     rwa [φ.left_inv hb1_src,φ.left_inv hq_src] at this
    ·
     have ht_Ioo : t∈Ioo (0 : ℝ) 1:=⟨lt_of_le_of_ne ht'.1 (Ne.symm h0),lt_of_le_of_ne ht'.2 h1⟩
     have h11:=(hβ_symm_G t ht_Ioo).1
     rw [ht0,← hq_0,φ.left_inv hq_src] at h11
     exact (hG.frontier_eq ▸ hq_fr).2 h11
 have hx : s_q∈Ioo (min s₁ s₂) (max s₁ s₂):=by
  obtain ⟨t,ht',ht0⟩:=hl
  have hO : 1 / 2 < t:=by
    by_contra hle;push Not at hle
    dsimp [Γ] at ht0;rw [if_pos hle] at ht0
    exact hL ⟨2*t,⟨by linarith only [ht'.1],by linarith only [hle]⟩,ht0⟩
  have hT : t < 1:=lt_of_le_of_ne ht'.2 fun h1 => by
    rw [h1,← ho] at ht0;dsimp [Γ] at ht0;rw [if_pos (by norm_num),mul_zero] at ht0
    exact hL ⟨0,left_mem_Icc.mpr zero_le_one,ht0⟩
  rw [hp t ⟨hO.le,ht'.2⟩] at ht0
  have h2t0 : 0 < 2*t - 1:=by linarith only [hO]
  have h2t1 : 2*t - 1 < 1:=by linarith only [hT]
  have harg_Icc : s₂+(2*t - 1)*(s₁ - s₂)∈Icc (0 : ℝ) 1 :=
    ⟨by nlinarith only [h2t0,h2t1,hs1_Ioo.1,hs2_Ioo.1],by nlinarith only [h2t0,h2t1,hs1_Ioo.2,hs2_Ioo.2]⟩
  have hse:=C.α_inj harg_Icc (Ioo_subset_Icc_self hsq_Ioo) (ht0.trans hsq_0.symm)
  rw [← hse]
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  ·
    rw [min_eq_left hlt.le,max_eq_right hlt.le]
    exact ⟨by nlinarith only [h2t0,h2t1,hlt],by nlinarith only [h2t0,h2t1,hlt]⟩
  ·
    rw [min_eq_right hgt.le,max_eq_left hgt.le]
    exact ⟨by nlinarith only [h2t0,h2t1,hgt],by nlinarith only [h2t0,h2t1,hgt]⟩
 have hc : IsClosed (β_seg '' Icc 0 1):=(isCompact_Icc.image_of_continuousOn hβ_cont).isClosed
 obtain ⟨δ_β,hδβ_pos,hδβ_sub⟩:=Metric.isOpen_iff.mp hc.isOpen_compl 0 hL
 let v0 : Set ℂ:=C.α '' (Icc 0 (min s₁ s₂)∪Icc (max s₁ s₂) 1)
 have h4 : IsClosed v0 :=
  ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    (C.α_cont.mono (union_subset (Icc_subset_Icc_right (le_trans (min_le_left _ _) hs1_Ioo.2.le))
     (Icc_subset_Icc_left (le_trans hs1_Ioo.1.le (le_max_left _ _)))))).isClosed
 have hj : (0 : ℂ) ∉ v0:=by
  rintro ⟨s,hs',hs0⟩
  have hI : s∈Icc (0 : ℝ) 1:=by
    rcases hs' with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨h1,le_trans h2 (le_trans (min_le_left _ _) hs1_Ioo.2.le)⟩
    · exact ⟨le_trans (le_trans hs1_Ioo.1.le (le_max_left _ _)) h1,h2⟩
  have heq:=C.α_inj hI (Ioo_subset_Icc_self hsq_Ioo) (hs0.trans hsq_0.symm)
  rcases hs' with ⟨_,h2⟩ | ⟨h1,_⟩
  · linarith only [heq,h2,hx.1]
  · linarith only [heq,h1,hx.2]
 obtain ⟨δ_k2,hδk2_pos,hδk2_sub⟩:=Metric.isOpen_iff.mp h4.isOpen_compl 0 hj
 let v1 : ℝ:=min ρ_q (min δ_β δ_k2)
 have h8 : 0 < v1:=lt_min hρq_pos (lt_min hδβ_pos hδk2_pos)
 have h3 : v1 ≤ ρ_q:=min_le_left _ _
 have hR:=L11 C hC_c0 hq ho hε₀ hw_vals
  hs1_Ioo hs2_Ioo hs_ne hx hsq_0 h8 (le_trans h3 hρq_lt_r2.le)
  hp
  (fun t ht' hmem => by
    dsimp [Γ] at hmem;rw [if_pos ht'.2] at hmem
    exact hδβ_sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hmem)
     ⟨2*t,⟨by linarith only [ht'.1],by linarith only [ht'.2]⟩,rfl⟩)
  (fun s hs' hmem => hδk2_sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hmem)
    ⟨s,hs',rfl⟩)
 let v2 : Set X:=φ.e.symm '' ball (0 : ℂ) v1
 have h7 : IsOpen v2:=by
  have:=C.isOpen_symm_image isOpen_ball ((ball_subset_ball h3).trans hball_ρq_sub_1)
  rwa [hC_φ] at this
 have h5 : v2⊆W:=(image_mono (ball_subset_ball h3)).trans hball_ρq_sub_W
 have hn : q∈v2:=⟨0,mem_ball_self h8,by rw [← hq_0,φ.left_inv hq_src]⟩
 have hK : ∃ wD∈ball (0 : ℂ) v1 \ (C.α '' Icc 0 1),
    φ.e.symm wD∈G ∧
    wD∈{w∈(Γ '' Icc 0 1)ᶜ | L89 (fun t => Γ t - w) 0 1=ε₀}:=by
  have hpre : IsOpen ((fun z : ↥(closedBall (0 : ℂ) 1) => (F z : X)) ⁻¹' v2) :=
    h7.preimage (continuous_subtype_val.comp hF_cont)
  obtain ⟨r_v,hrv_pos,hrv_sub⟩:=Metric.isOpen_iff.mp hpre ⟨z₁,hz₁⟩ (by rw [mem_preimage,hFz1_q];exact hn)
  obtain ⟨zD,hzD,hzd⟩:=Metric.mem_closure_iff.mp hz1_cl_D r_v hrv_pos
  have hH : f zD∈v2:=by
    have:=hrv_sub (a:=⟨zD,ball_subset_closedBall hzD.1⟩) (by change dist zD z₁ < r_v;rwa [dist_comm])
    rwa [mem_preimage,hF_ball zD hzD.1] at this
  obtain ⟨wD,hwD_b,hwD_eq⟩:=hH
  obtain ⟨wD',hwD'_in,hwD'_eq⟩:=hD_sub ⟨zD,hzD,rfl⟩
  have hB : wD=wD':=by
    have:=congrArg φ.e (hwD_eq.trans hwD'_eq.symm)
    rwa [φ.right_inv (hball_ρq_sub_1 (ball_subset_ball h3 hwD_b)),
        φ.right_inv (hball_ρq_sub_1 (hUin_sub hwD'_in))] at this
  have hX : φ.e.symm wD∈G:=by
    rw [hwD_eq,← ht];exact f.map_source (by rw [hs];exact hzD.1)
  have hA : wD ∉ C.α '' Icc 0 1:=by
    rintro ⟨s,hs',rfl⟩
    have hsrc:=hC_φ ▸ C.harc_src (C.a+s*(C.b - C.a))
     ⟨by nlinarith only [hs'.1,C.hab],by nlinarith only [hs'.2,C.hab]⟩
    dsimp [LocalCollar.α] at hX;rw [hC_φ,φ.left_inv hsrc] at hX
    exact (hG.frontier_eq.subset (eJ (Circle.exp (C.a+s*(C.b - C.a)))).2).2 hX
  exact ⟨wD,⟨hwD_b,hA⟩,hX,hB ▸ hwD'_in⟩
 have hJ : ∃ wE∈ball (0 : ℂ) v1 \ (C.α '' Icc 0 1),
    φ.e.symm wE∈G ∧
    wE∈{w∈(Γ '' Icc 0 1)ᶜ | L89 (fun t => Γ t - w) 0 1=0}:=by
  have hpre : IsOpen ((fun z : ↥(closedBall (0 : ℂ) 1) => (F z : X)) ⁻¹' v2) :=
    h7.preimage (continuous_subtype_val.comp hF_cont)
  obtain ⟨r_v,hrv_pos,hrv_sub⟩:=Metric.isOpen_iff.mp hpre ⟨z₂,hz₂⟩ (by rw [mem_preimage,hFz2_q];exact hn)
  obtain ⟨zE,hzE,hzd⟩:=Metric.mem_closure_iff.mp hz2_cl_E r_v hrv_pos
  have hE : f zE∈v2:=by
    have:=hrv_sub (a:=⟨zE,ball_subset_closedBall hzE.1⟩) (by change dist zE z₂ < r_v;rwa [dist_comm])
    rwa [mem_preimage,hF_ball zE hzE.1] at this
  obtain ⟨wE,hwE_b,hwE_eq⟩:=hE
  have hW : φ.e.symm wE∈G:=by
    rw [hwE_eq,← ht];exact f.map_source (by rw [hs];exact hzE.1)
  have hy : wE ∉ C.α '' Icc 0 1:=by
    rintro ⟨s,hs',rfl⟩
    have hsrc:=hC_φ ▸ C.harc_src (C.a+s*(C.b - C.a))
     ⟨by nlinarith only [hs'.1,C.hab],by nlinarith only [hs'.2,C.hab]⟩
    dsimp [LocalCollar.α] at hW;rw [hC_φ,φ.left_inv hsrc] at hW
    exact (hG.frontier_eq.subset (eJ (Circle.exp (C.a+s*(C.b - C.a)))).2).2 hW
  have hr : wE ∉ Γ '' Icc 0 1:=by
    rintro ⟨t,ht',hteq⟩
    by_cases hle : t ≤ 1 / 2
    ·
     dsimp [Γ] at hteq;rw [if_pos hle] at hteq
     exact hδβ_sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hwE_b)
       ⟨2*t,⟨by linarith only [ht'.1],by linarith only [hle]⟩,hteq⟩
    ·
     push Not at hle;rw [hp t ⟨hle.le,ht'.2⟩] at hteq
     have h2t0 : 0 < 2*t - 1:=by linarith only [hle]
     have h2t1 : 2*t - 1 ≤ 1:=by linarith only [ht'.2]
     exact hy ⟨s₂+(2*t - 1)*(s₁ - s₂),
       ⟨by nlinarith only [h2t0,h2t1,hs1_Ioo.1,hs2_Ioo.1],
        by nlinarith only [h2t0,h2t1,hs1_Ioo.2,hs2_Ioo.2]⟩,hteq⟩
  have hw : wE ∉ {w∈(Γ '' Icc 0 1)ᶜ | L89 (fun t => Γ t - w) 0 1=ε₀}:=fun hwIn =>
    Set.disjoint_left.mp hE_disj ⟨zE,hzE,hwE_eq.symm⟩ ⟨wE,hwIn,rfl⟩
  have hP : L89 (fun t => Γ t - wE) 0 1=0 :=
    (hw_vals wE hr).resolve_right fun he => hw ⟨hr,he⟩
  exact ⟨wE,⟨hwE_b,hy⟩,hW,⟨hr,hP⟩⟩
 obtain ⟨wD,hwD_d,hwD_G,hwD_in⟩:=hK
 obtain ⟨wE,hwE_d,hwE_G,hwE_out⟩:=hJ
 have hd : ∀ w∈ball (0 : ℂ) v1,w∈L95 0 C.r₁ C.α →
    φ.e.symm w∈C.Spos∩W:=fun w hwb hwL =>
  ⟨by dsimp [LocalCollar.Spos];rw [hC_φ,hC_c0];exact ⟨w,⟨hwL,ball_subset_ball (le_trans h3 hρq_lt_r2.le) hwb⟩,rfl⟩,
   h5 ⟨w,hwb,rfl⟩⟩
 have hg : ∀ w∈ball (0 : ℂ) v1,w∈L91 0 C.r₁ C.α →
    φ.e.symm w∈C.Sneg∩W:=fun w hwb hwR =>
  ⟨by dsimp [LocalCollar.Sneg];rw [hC_φ,hC_c0];exact ⟨w,⟨hwR,ball_subset_ball (le_trans h3 hρq_lt_r2.le) hwb⟩,rfl⟩,
   h5 ⟨w,hwb,rfl⟩⟩
 rcases hR with hsame | hflip
 ·
  have hZ : wD∈L95 0 C.r₁ C.α:=(hsame wD hwD_d).1.mp hwD_in
  have hY : wE∈L91 0 C.r₁ C.α:=(hsame wE hwE_d).2.mp hwE_out
  rcases hG_one_side with hdp | hdn
  · exact Set.disjoint_left.mp hdp hwD_G (hd wD hwD_d.1 hZ)
  · exact Set.disjoint_left.mp hdn hwE_G (hg wE hwE_d.1 hY)
 ·
  have h14 : wD∈L91 0 C.r₁ C.α:=(hflip wD hwD_d).1.mp hwD_in
  have h15 : wE∈L95 0 C.r₁ C.α:=(hflip wE hwE_d).2.mp hwE_out
  rcases hG_one_side with hdp | hdn
  · exact Set.disjoint_left.mp hdp hwE_G (hd wE hwE_d.1 h15)
  · exact Set.disjoint_left.mp hdn hwD_G (hg wD hwD_d.1 h14)
theorem L58 {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G) (eJ : Circle ≃ₜ ↥(frontier G))
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
  (F : ↥(closedBall (0 : ℂ) 1)→↥(closure G))
  (hF_cont : Continuous F)
  (hF_ball : ∀ (z : ℂ) (hz : z∈ball (0 : ℂ) 1),(F ⟨z,ball_subset_closedBall hz⟩ : X)=f z)
  (hF_sph : ∀ (ζ : ℂ) (hζ : ζ∈sphere (0 : ℂ) 1),(F ⟨ζ,sphere_subset_closedBall hζ⟩ : X)∈frontier G) :
  Function.Injective F:=by
 intro ⟨z₁,hz₁⟩ ⟨z₂,hz₂⟩ hFeq
 apply Subtype.ext;dsimp only
 by_contra hne
 by_cases h1B : z₁∈ball (0 : ℂ) 1
 ·
  by_cases h2B : z₂∈ball (0 : ℂ) 1
  ·
   have h49 : f z₁=f z₂:=by
    have h:=congrArg Subtype.val hFeq
    rwa [hF_ball z₁ h1B,hF_ball z₂ h2B] at h
   exact hne (f.injOn (by rw [hs];exact h1B) (by rw [hs];exact h2B) h49)
  ·
   have h2S : z₂∈sphere (0 : ℂ) 1:=by
    rw [mem_closedBall] at hz₂;rw [mem_ball,not_lt] at h2B;rw [mem_sphere];linarith
   have hG1 : (F ⟨z₁,hz₁⟩ : X)∈G:=by
    rw [hF_ball z₁ h1B,← ht];exact f.map_source (by rw [hs];exact h1B)
   have h62 : (F ⟨z₂,hz₂⟩ : X)∈frontier G:=hF_sph z₂ h2S
   rw [hFeq] at hG1;exact (hG.frontier_eq ▸ h62).2 hG1
 ·
  by_cases h2B : z₂∈ball (0 : ℂ) 1
  ·
   have h1S : z₁∈sphere (0 : ℂ) 1:=by
    rw [mem_closedBall] at hz₁;rw [mem_ball,not_lt] at h1B;rw [mem_sphere];linarith
   have hG2 : (F ⟨z₂,hz₂⟩ : X)∈G:=by
    rw [hF_ball z₂ h2B,← ht];exact f.map_source (by rw [hs];exact h2B)
   have h65 : (F ⟨z₁,hz₁⟩ : X)∈frontier G:=hF_sph z₁ h1S
   rw [← hFeq] at hG2;exact (hG.frontier_eq ▸ h65).2 hG2
  ·
   have h1S : z₁∈sphere (0 : ℂ) 1:=by
    rw [mem_closedBall] at hz₁;rw [mem_ball,not_lt] at h1B;rw [mem_sphere];linarith
   have h2S : z₂∈sphere (0 : ℂ) 1:=by
    rw [mem_closedBall] at hz₂;rw [mem_ball,not_lt] at h2B;rw [mem_sphere];linarith
   have hz1_norm : ‖z₁‖=1:=by simpa [mem_sphere,dist_zero_right] using h1S
   have hH : ‖z₂‖=1:=by simpa [mem_sphere,dist_zero_right] using h2S
   let q : X:=(F ⟨z₁,hz₁⟩ : X)
   have h56 : q∈frontier G:=hF_sph z₁ h1S
   have h32 : (F ⟨z₂,hz₂⟩ : X)=q:=(congrArg Subtype.val hFeq).symm
   obtain ⟨φ,hq_q,hq_0⟩:=L59 q
   have h34 : q∈φ.source:=φ.halfSource_subset_source (φ.quarterSource_subset_halfSource hq_q)
   have h35 : closedBall (φ.e q) (1 / 2)⊆ball (0 : ℂ) 1:=by
    rw [hq_0];exact Metric.closedBall_subset_ball (by norm_num)
   obtain ⟨C,W,hC_φ,hC_c,_,hW_open,hqW,hW_sub,hG_one_side⟩ :=
    L19 hG eJ f hs ht F hF_cont hF_ball hF_sph h56 φ h34
     (by norm_num) h35
   have h48 : C.c=0:=hC_c.trans hq_0
   have h11 : IsOpen (ball (0 : ℂ) 1∩φ.e.symm ⁻¹' W) :=
    (φ.e.continuousOn_invFun.mono (by rw [φ.target_eq])).isOpen_inter_preimage
     isOpen_ball hW_open
   have h66 : (0 : ℂ)∈ball (0 : ℂ) 1∩φ.e.symm ⁻¹' W :=
    ⟨by simp,by rw [mem_preimage,← hq_0,φ.left_inv h34];exact hqW⟩
   obtain ⟨δ_W,hδW_pos,hδW_sub⟩:=Metric.isOpen_iff.mp h11 0 h66
   have hT : f 0≠q:=fun heq => by
    have hG0 : f 0∈G:=by rw [← ht];exact f.map_source (by rw [hs];simp)
    rw [heq] at hG0;exact (hG.frontier_eq ▸ h56).2 hG0
   have ho : IsOpen (ball (0 : ℂ) 1∩φ.e.symm ⁻¹' ({f 0}ᶜ : Set X)) :=
    (φ.e.continuousOn_invFun.mono (by rw [φ.target_eq])).isOpen_inter_preimage
     isOpen_ball isClosed_singleton.isOpen_compl
   have h40 : (0 : ℂ)∈ball (0 : ℂ) 1∩φ.e.symm ⁻¹' ({f 0}ᶜ : Set X) :=
    ⟨by simp,by
     change φ.e.symm 0≠f 0
     rw [show φ.e.symm 0=q by rw [← hq_0,φ.left_inv h34]]
     exact Ne.symm hT⟩
   obtain ⟨δ_f0,hδf0_pos,hδf0_sub⟩:=Metric.isOpen_iff.mp ho 0 h40
   let v9 : ℝ:=min (min (C.r₂ / 2) (1 / 8)) (min δ_W δ_f0)
   have hD : 0 < v9:=lt_min (lt_min (half_pos C.hr₂) (by norm_num)) (lt_min hδW_pos hδf0_pos)
   have hp : v9 < 1 / 4:=lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
   have hg : v9 < C.r₂:=lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self C.hr₂)
   have h5 : ball (0 : ℂ) v9⊆ball (0 : ℂ) 1:=ball_subset_ball (by linarith)
   have h4 : φ.e.symm '' ball (0 : ℂ) v9⊆W:=by
    rintro _ ⟨w,hw,rfl⟩
    exact (hδW_sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hw)).2
   have h25 : f 0 ∉ φ.e.symm '' ball (0 : ℂ) v9:=by
    rintro ⟨w,hw,hweq⟩
    have h64:=(hδf0_sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hw)).2
    exact h64 hweq
   obtain ⟨θ_q,hθq_Ioo,hθq_eq⟩:=C.hc_on
   have hba : 0 < C.b - C.a:=sub_pos.mpr C.hab
   let s_q : ℝ:=(θ_q - C.a) / (C.b - C.a)
   have h21 : s_q∈Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hθq_Ioo.1) hba,(div_lt_one hba).mpr (by linarith [hθq_Ioo.2])⟩
   have h52 : C.α s_q=0:=by
    dsimp [LocalCollar.α,s_q];rw [div_mul_cancel₀ _ hba.ne',add_sub_cancel,hθq_eq,h48]
   have hj : ContinuousAt C.α s_q :=
    C.α_cont.continuousAt (Icc_mem_nhds h21.1 h21.2)
   obtain ⟨δ_α,hδα_pos,hδα_sub⟩:=Metric.mem_nhds_iff.mp
    (hj.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [h52];exact mem_ball_self hD)))
   let v4 : ℝ:=min (δ_α / 2) (min s_q (1 - s_q) / 2)
   have hu : 0 < v4:=lt_min (half_pos hδα_pos) (half_pos (lt_min h21.1 (sub_pos.mpr h21.2)))
   have h6 : Icc (s_q - v4) (s_q+v4)⊆Ioo (0 : ℝ) 1:=by
    intro s hs
    have h1 : v4 ≤ s_q / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h2 : v4 ≤ (1 - s_q) / 2:=le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    exact ⟨by linarith [hs.1,h21.1],by linarith [hs.2,h21.2]⟩
   have h7 : ∀ s∈Icc (s_q - v4) (s_q+v4),C.α s∈ball (0 : ℂ) v9:=by
    intro s hs
    apply hδα_sub
    rw [mem_ball,dist_eq,abs_lt]
    have : v4 ≤ δ_α / 2:=min_le_left _ _
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
   let v0 : Set ℂ:=C.α '' (Icc 0 (s_q - v4)∪Icc (s_q+v4) 1)
   have h9 : IsClosed v0 :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
     (C.α_cont.mono (union_subset (Icc_subset_Icc_right (h6 (left_mem_Icc.mpr (by linarith))).2.le)
      (Icc_subset_Icc_left (h6 (right_mem_Icc.mpr (by linarith))).1.le)))).isClosed
   have h18 : (0 : ℂ) ∉ v0:=by
    rintro ⟨s,hs,hs0⟩
    have h38 : s∈Icc (0 : ℝ) 1:=by
     rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact ⟨h1,le_trans h2 (h6 (left_mem_Icc.mpr (by linarith))).2.le⟩
     · exact ⟨le_trans (h6 (right_mem_Icc.mpr (by linarith))).1.le h1,h2⟩
    have heq:=C.α_inj h38 (Ioo_subset_Icc_self h21) (hs0.trans h52.symm)
    rcases hs with ⟨_,h2⟩ | ⟨h1,_⟩ <;> linarith
   obtain ⟨δ_sm,hδsm_pos,hδsm_sub⟩:=Metric.isOpen_iff.mp h9.isOpen_compl 0 h18
   let v5 : ℝ:=min v9 δ_sm
   have hr : 0 < v5:=lt_min hD hδsm_pos
   have hρsm_le_q : v5 ≤ v9:=min_le_left _ _
   let vd : Set X:=φ.e.symm '' ball (0 : ℂ) v5
   have hv : IsOpen vd:=by
    have:=C.isOpen_symm_image isOpen_ball
     ((ball_subset_ball (le_trans hρsm_le_q (le_trans hg.le C.hr₂_lt.le))).trans
      (h48 ▸ C.ball_sub_one))
    rwa [hC_φ] at this
   have h33 : q∈vd:=⟨0,mem_ball_self hr,by rw [← hq_0,φ.left_inv h34]⟩
   have hE : IsOpen ((fun z : ↥(closedBall (0 : ℂ) 1) => (F z : X)) ⁻¹' vd) :=
    hv.preimage (continuous_subtype_val.comp hF_cont)
   obtain ⟨δ_F,hδF_pos,hδF_sub⟩:=Metric.isOpen_iff.mp hE ⟨z₁,hz₁⟩ h33
   let δ : ℝ:=min (min (1 / 4) (‖z₁ - z₂‖ / 4)) (δ_F / 2)
   have h12 : 0 < δ:=lt_min (lt_min (by norm_num) (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)))
    (half_pos hδF_pos)
   have hx : ∀ (z : ℂ) (hz : z∈closedBall (0 : ℂ) 1),z∈closedBall z₁ δ →
     (F ⟨z,hz⟩ : X)∈vd:=by
    intro z hz hzd
    apply hδF_sub
    change dist z z₁ < δ_F
    rw [mem_closedBall] at hzd
    have : δ ≤ δ_F / 2:=min_le_right _ _
    linarith
   let θ₁ : ℝ:=Complex.arg z₁
   have h24 : exp ((θ₁ : ℂ)*I)=z₁:=by
    have h:=Complex.norm_mul_exp_arg_mul_I z₁
    rwa [hz1_norm,ofReal_one,one_mul] at h
   let v1 : ℝ:=min (δ / 8) (1 / 8)
   have ha : 0 < v1:=lt_min (by positivity) (by norm_num)
   let va : ℂ:=exp (((θ₁ - v1 : ℝ) : ℂ)*I)
   let vb : ℂ:=exp (((θ₁+v1 : ℝ) : ℂ)*I)
   have hC : va∈sphere (0 : ℂ) 1:=by
    rw [mem_sphere_zero_iff_norm];exact norm_exp_ofReal_mul_I _
   have hB : vb∈sphere (0 : ℂ) 1:=by
    rw [mem_sphere_zero_iff_norm];exact norm_exp_ofReal_mul_I _
   obtain ⟨u₁,hu₁_sph,hu₁_near,hu₁_ne_q⟩ :=
    L44 hG f hs ht hf hi F hF_cont hF_ball hC (half_pos ha) h56
   obtain ⟨u₂,hu₂_sph,hu₂_near,hu₂_ne_q⟩ :=
    L44 hG f hs ht hf hi F hF_cont hF_ball hB (half_pos ha) h56
   have hW : ‖u₁‖=1:=by simpa [mem_sphere,dist_zero_right] using hu₁_sph
   have hK : ‖u₂‖=1:=by simpa [mem_sphere,dist_zero_right] using hu₂_sph
   have hq : ∀ (ζ u : ℂ) (φ₀ : ℝ),
     ζ=exp (((θ₁+φ₀ : ℝ) : ℂ)*I) →
     u∈sphere (0 : ℂ) 1→u∈ball ζ (v1 / 2)→|φ₀|=v1 →
     ∃ α : ℝ,|α - φ₀| < (Real.pi / 2)*(v1 / 2) ∧
      u=z₁*exp ((α : ℂ)*I):=by
    intro ζ u φ₀ hζ_eq hu_sph hu_b hφ0
    have h69 : ‖u‖=1:=by simpa [mem_sphere,dist_zero_right] using hu_sph
    let v7 : ℂ:=u / ζ
    have h46 : ‖v7‖=1:=by
     rw [norm_div,h69,hζ_eq,norm_exp_ofReal_mul_I,div_one]
    let vc:=Complex.arg v7
    have h14 : vc∈Ioc (-Real.pi) Real.pi:=Complex.arg_mem_Ioc v7
    have hO : exp ((vc : ℂ)*I)=v7:=by
     have h:=Complex.norm_mul_exp_arg_mul_I v7
     rwa [h46,ofReal_one,one_mul] at h
    have hn : ‖exp ((vc : ℂ)*I) - 1‖ < v1 / 2:=by
     rw [hO];dsimp [v7]
     have h44 : ζ≠0:=by rw [hζ_eq];exact exp_ne_zero _
     have hJ : ‖ζ‖=1:=by rw [hζ_eq];exact norm_exp_ofReal_mul_I _
     have h1 : u / ζ - 1=(u - ζ) / ζ:=by field_simp [h44]
     rw [h1,norm_div,hJ,div_one]
     rw [mem_ball,dist_eq_norm] at hu_b;exact hu_b
    have h36 : |vc| < (Real.pi / 2)*(v1 / 2):=by
     have hb:=(L24 vc).1
     rw [hb] at hn
     have h26 : |sin (vc / 2)|=sin (|vc| / 2):=by
      rcases le_or_gt 0 vc with hge | hlt
      · rw [abs_of_nonneg hge,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [h14.2]))]
      ·
       rw [abs_of_neg hlt,neg_div,sin_neg,
         abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [h14.1]))]
     rw [h26] at hn
     have hm:=Real.mul_le_sin (by positivity : 0 ≤ |vc| / 2)
      (by have:=abs_le.mpr ⟨h14.1.le,h14.2⟩;linarith)
     have hY : (Real.pi / 2)*(2*((2 / Real.pi)*(|vc| / 2)))=|vc|:=by
      field_simp [pi_pos.ne']
     have h63:=mul_lt_mul_of_pos_left (lt_of_le_of_lt (by linarith : 2*((2 / Real.pi)*(|vc| / 2)) ≤ 2*sin (|vc| / 2)) hn)
      (by positivity : 0 < Real.pi / 2)
     linarith
    refine ⟨φ₀+vc,by simpa [add_sub_cancel_left] using h36,?_⟩
    rw [← h24,← exp_add]
    have h2 : (θ₁ : ℂ)*I+((φ₀+vc : ℝ) : ℂ)*I =
      ((θ₁+φ₀ : ℝ) : ℂ)*I+(vc : ℂ)*I:=by push_cast;ring
    rw [h2,exp_add,← hζ_eq,hO]
    dsimp [v7];field_simp [show ζ≠0 by rw [hζ_eq];exact exp_ne_zero _]
   obtain ⟨β₁,hβ1_near,hu1_eq⟩:=hq va u₁ (-v1) (by simp [va,sub_eq_add_neg])
    hu₁_sph hu₁_near (by rw [abs_neg,abs_of_pos ha])
   obtain ⟨β₂,hβ2_near,hu2_eq⟩:=hq vb u₂ v1 rfl
    hu₂_sph hu₂_near (abs_of_pos ha)
   have hZ : Real.pi < 4:=pi_lt_four
   have hU : β₁ < 0:=by
    have h1:=(abs_lt.mp hβ1_near).2;nlinarith [ha]
   have h13 : -2*v1 < β₁:=by
    have h1:=(abs_lt.mp hβ1_near).1;nlinarith [ha]
   have hN : 0 < β₂:=by
    have h1:=(abs_lt.mp hβ2_near).1;nlinarith [ha]
   have h23 : β₂ < 2*v1:=by
    have h1:=(abs_lt.mp hβ2_near).2;nlinarith [ha]
   have hP : v1 ≤ δ / 8:=min_le_left _ _
   have hQ : v1 ≤ 1 / 8:=min_le_right _ _
   have hA : ‖u₁ - z₁‖ < δ / 2:=by
    rw [hu1_eq]
    have h1 : z₁*exp ((β₁ : ℂ)*I) - z₁=z₁*(exp ((β₁ : ℂ)*I) - 1):=by ring
    rw [h1,norm_mul,hz1_norm,one_mul]
    have h2:=(L24 β₁).2
    rw [abs_of_neg hU] at h2;linarith
   have hF : ‖u₂ - z₁‖ < δ / 2:=by
    rw [hu2_eq]
    have h1 : z₁*exp ((β₂ : ℂ)*I) - z₁=z₁*(exp ((β₂ : ℂ)*I) - 1):=by ring
    rw [h1,norm_mul,hz1_norm,one_mul]
    have h2:=(L24 β₂).2
    rw [abs_of_pos hN] at h2;linarith
   have h50 : u₁≠u₂:=by
    intro heq
    rw [hu1_eq,hu2_eq] at heq
    have h30 : z₁≠0:=by intro h;rw [h,norm_zero] at hz1_norm;norm_num at hz1_norm
    have hce:=mul_left_cancel₀ h30 heq
    have hlt : |β₁ - β₂| < 2*Real.pi:=abs_lt.mpr ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
    have:=L17 hce hlt
    linarith
   have hS : u₁+u₂≠0:=by
    intro h0
    have h2 : ‖u₁ - u₂‖=2:=by
     have : u₂=-u₁:=eq_neg_of_add_eq_zero_right h0
     rw [this,sub_neg_eq_add,show u₁+u₁=(2 : ℂ)*u₁ by ring,norm_mul,norm_ofNat,hW,mul_one]
    have hle : ‖u₁ - u₂‖ ≤ ‖u₁ - z₁‖+‖u₂ - z₁‖:=by
     calc
        ‖u₁ - u₂‖=‖(u₁ - z₁) - (u₂ - z₁)‖:=by ring_nf
      _ ≤ ‖u₁ - z₁‖+‖u₂ - z₁‖:=norm_sub_le _ _
    have h59 : δ ≤ 1 / 4:=le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
   let m : ℂ:=(u₁+u₂) / 2
   let v6 : Set ℂ:={z∈ball (0 : ℂ) 1 | ‖m‖ ^ 2 < (z*starRingEnd ℂ m).re}
   let v3 : Set ℂ:={z∈ball (0 : ℂ) 1 | (z*starRingEnd ℂ m).re < ‖m‖ ^ 2}
   let v8 : ℝ→ℂ:=fun t => (1 - (t : ℂ))*u₁+(t : ℂ)*u₂
   obtain ⟨hz1_cl_D,hz2_cl_E,hcseg_cb,hcseg_Ioo_ball⟩ :=
    L38 hz1_norm hH hW hK hu1_eq hu2_eq
     hU h13 hN h23 hQ hA hF
     (le_trans (min_le_left _ _) (min_le_right _ _)) h12 h50 hS
   let v2 : ℝ→ℂ:=fun t =>
    if h : v8 t∈closedBall (0 : ℂ) 1 then φ.e (F ⟨v8 t,h⟩ : X) else 0
   have hβ_mem_sm : ∀ (t : ℝ) (ht' : t∈Icc (0 : ℝ) 1),(F ⟨v8 t,(hcseg_cb t ht').1⟩ : X)∈φ.source ∧
     v2 t∈ball (0 : ℂ) v5:=by
    intro t ht'
    obtain ⟨w,hw_sm,hweq⟩:=hx (v8 t) (hcseg_cb t ht').1 (hcseg_cb t ht').2
    have hw1 : w∈ball (0 : ℂ) 1:=h5 (ball_subset_ball hρsm_le_q hw_sm)
    refine ⟨hweq ▸ φ.symm_mem_source hw1,?_⟩
    dsimp [v2];rw [dif_pos (hcseg_cb t ht').1,← hweq,φ.right_inv hw1];exact hw_sm
   have hR : ContinuousOn v2 (Icc 0 1):=by
    let gF : ℝ→↥(closedBall (0 : ℂ) 1):=fun t =>
     ⟨v8 (max 0 (min 1 t)),(hcseg_cb _ ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩).1⟩
    have hh : Continuous v8 :=
     ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
    have hL : Continuous gF:=Continuous.subtype_mk
     (hh.comp (continuous_const.max (continuous_const.min continuous_id))) _
    have hcomp : ContinuousOn (fun t => φ.e (F (gF t) : X)) (Icc 0 1) :=
     φ.e.continuousOn_toFun.comp (continuous_subtype_val.comp (hF_cont.comp hL)).continuousOn
      fun t ht => by
       have hcl : max 0 (min 1 t)=t:=by simp [min_eq_right ht.2,max_eq_right ht.1]
       have h1 : gF t=⟨v8 t,(hcseg_cb t ht).1⟩:=Subtype.ext (by dsimp [gF];rw [hcl])
       rw [h1];exact (hβ_mem_sm t ht).1
    refine hcomp.congr fun t ht => ?_
    have hcl : max 0 (min 1 t)=t:=by simp [min_eq_right ht.2,max_eq_right ht.1]
    dsimp [v2,gF];rw [dif_pos (hcseg_cb t ht).1];simp [hcl]
   have hc : ∀ t∈Ioo (0 : ℝ) 1,v2 t=φ.e (f (v8 t)):=fun t ht => by
    dsimp [v2];rw [dif_pos (hcseg_cb t (Ioo_subset_Icc_self ht)).1,hF_ball _ (hcseg_Ioo_ball t ht)]
   have h22 : InjOn v2 (Ioo 0 1):=by
    have hgb:=HoloChart.comp_biholo hG f hs ht hf hi φ
    intro t₁ ht₁ t₂ ht₂ heq
    rw [hc t₁ ht₁,hc t₂ ht₂] at heq
    have h1 : v8 t₁=v8 t₂:=hgb.2.2.2.1
     ⟨hcseg_Ioo_ball t₁ ht₁,by rw [mem_preimage,← hF_ball _ (hcseg_Ioo_ball t₁ ht₁)];exact (hβ_mem_sm t₁ (Ioo_subset_Icc_self ht₁)).1⟩
     ⟨hcseg_Ioo_ball t₂ ht₂,by rw [mem_preimage,← hF_ball _ (hcseg_Ioo_ball t₂ ht₂)];exact (hβ_mem_sm t₂ (Ioo_subset_Icc_self ht₂)).1⟩
     heq
    have h2 : ((t₁ - t₂ : ℝ) : ℂ)*(u₂ - u₁)=0:=by dsimp [v8] at h1;push_cast;linear_combination h1
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact sub_eq_zero.mp (ofReal_eq_zero.mp h0)
    · exact absurd (sub_eq_zero.mp h0).symm h50
   have hk : ∀ t∈Ioo (0 : ℝ) 1,φ.e.symm (v2 t)∈G ∧
     φ.e.symm (v2 t)=f (v8 t):=by
    intro t ht'
    have h70 : f (v8 t)∈φ.source:=by
     rw [← hF_ball _ (hcseg_Ioo_ball t ht')];exact (hβ_mem_sm t (Ioo_subset_Icc_self ht')).1
    rw [hc t ht',φ.left_inv h70]
    exact ⟨by rw [← ht];exact f.map_source (by rw [hs];exact hcseg_Ioo_ball t ht'),rfl⟩
   have hl : v8 (1 / 2)=m:=by dsimp [v8,m];push_cast;ring
   have h41 : f m∈φ.source:=by
    rw [← hl,← hF_ball _ (hcseg_Ioo_ball (1 / 2) (by norm_num))]
    exact (hβ_mem_sm (1 / 2) (by norm_num)).1
   have h45 : HasStrictDerivAt v2 (deriv (φ.e ∘ f) m*(u₂ - u₁)) (1 / 2):=by
    have hgb:=HoloChart.comp_biholo hG f hs ht hf hi φ
    have hgd:=(hgb.2.2.2.2 m ⟨hl ▸ hcseg_Ioo_ball (1 / 2) (by norm_num),h41⟩).1
    have h54 : HasStrictDerivAt v8 (u₂ - u₁) (1 / 2):=by
     have h1 : HasStrictDerivAt (fun t : ℝ => (t : ℂ)) 1 (1 / 2):=by
      have h:=Complex.ofRealCLM.hasStrictFDerivAt (x:=(1 / 2 : ℝ))
      rw [hasStrictDerivAt_iff_hasStrictFDerivAt]
      have h60 : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ)=Complex.ofRealCLM:=by
       ext;simp
      rwa [h60]
     have h2 : HasStrictDerivAt (fun t : ℝ => (1 - (t : ℂ))*u₁+(t : ℂ)*u₂)
       ((0 - 1)*u₁+1*u₂) (1 / 2) :=
      (((hasStrictDerivAt_const (1 / 2 : ℝ) (1 : ℂ)).sub h1).mul_const u₁).add (h1.mul_const u₂)
     have heq : (0 - 1 : ℂ)*u₁+1*u₂=u₂ - u₁:=by ring
     rwa [heq] at h2
    have hcomp : HasStrictDerivAt ((φ.e ∘ f) ∘ v8)
      (deriv (φ.e ∘ f) m*(u₂ - u₁)) (1 / 2):=by
     have h:=(hl ▸ hgd).comp (1 / 2 : ℝ) h54
     rwa [hl] at h
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (1 / 2 : ℝ)∈Ioo 0 1)] with t ht'
    exact (hc t ht').symm
   let a₁ : X:=(F ⟨u₁,sphere_subset_closedBall hu₁_sph⟩ : X)
   let b₁ : X:=(F ⟨u₂,sphere_subset_closedBall hu₂_sph⟩ : X)
   have h43 : a₁∈frontier G:=hF_sph u₁ hu₁_sph
   have h42 : b₁∈frontier G:=hF_sph u₂ hu₂_sph
   have h16 : v2 0=φ.e a₁:=by
    dsimp [v2,a₁];have hc0 : v8 0=u₁:=by simp [v8]
    rw [dif_pos (hcseg_cb 0 (left_mem_Icc.mpr zero_le_one)).1]
    exact congrArg (fun z : ↥(closedBall (0 : ℂ) 1) => φ.e (F z : X)) (Subtype.ext hc0)
   have h29 : v2 1=φ.e b₁:=by
    dsimp [v2,b₁];have hc1 : v8 1=u₂:=by simp [v8]
    rw [dif_pos (hcseg_cb 1 (right_mem_Icc.mpr zero_le_one)).1]
    exact congrArg (fun z : ↥(closedBall (0 : ℂ) 1) => φ.e (F z : X)) (Subtype.ext hc1)
   have h19 : a₁∈φ.source:=by
    have:=(hβ_mem_sm 0 (left_mem_Icc.mpr zero_le_one)).1
    have hc0 : v8 0=u₁:=by simp [v8]
    rwa [show (⟨v8 0,(hcseg_cb 0 (left_mem_Icc.mpr zero_le_one)).1⟩ : ↥(closedBall (0 : ℂ) 1)) =
     ⟨u₁,sphere_subset_closedBall hu₁_sph⟩ from Subtype.ext hc0] at this
   have h28 : b₁∈φ.source:=by
    have:=(hβ_mem_sm 1 (right_mem_Icc.mpr zero_le_one)).1
    have hc1 : v8 1=u₂:=by simp [v8]
    rwa [show (⟨v8 1,(hcseg_cb 1 (right_mem_Icc.mpr zero_le_one)).1⟩ : ↥(closedBall (0 : ℂ) 1)) =
     ⟨u₂,sphere_subset_closedBall hu₂_sph⟩ from Subtype.ext hc1] at this
   have h3 : ∀ {U_in : Set ℂ},IsOpen U_in→U_in⊆ball (0 : ℂ) v9 →
     f '' v6⊆φ.e.symm '' U_in →
     Disjoint (f '' v3) (φ.e.symm '' U_in) →
     (0 : ℂ)∈closure U_in∧(0 : ℂ) ∉ U_in:=by
    intro U_in hU_open hU_sub hD_sub hE_disj
    have hX : q∈closure (f '' v6):=by
     rw [_root_.mem_closure_iff]
     intro V hV hqV
     have hpre : IsOpen ((fun z : ↥(closedBall (0 : ℂ) 1) => (F z : X)) ⁻¹' V) :=
      hV.preimage (continuous_subtype_val.comp hF_cont)
     obtain ⟨r_v,hrv_pos,hrv_sub⟩:=Metric.isOpen_iff.mp hpre ⟨z₁,hz₁⟩ hqV
     obtain ⟨w,hwD,hwd⟩:=Metric.mem_closure_iff.mp hz1_cl_D r_v hrv_pos
     have hwV : f w∈V:=by
      have:=hrv_sub (a:=⟨w,ball_subset_closedBall hwD.1⟩) (by change dist w z₁ < r_v;rwa [dist_comm])
      rwa [mem_preimage,hF_ball w hwD.1] at this
     exact ⟨f w,hwV,w,hwD,rfl⟩
    have h27 : q∈closure (f '' v3):=by
     rw [_root_.mem_closure_iff]
     intro V hV hqV
     have hpre : IsOpen ((fun z : ↥(closedBall (0 : ℂ) 1) => (F z : X)) ⁻¹' V) :=
      hV.preimage (continuous_subtype_val.comp hF_cont)
     obtain ⟨r_v,hrv_pos,hrv_sub⟩:=Metric.isOpen_iff.mp hpre ⟨z₂,hz₂⟩ (by rw [mem_preimage,h32];exact hqV)
     obtain ⟨w,hwE,hwd⟩:=Metric.mem_closure_iff.mp hz2_cl_E r_v hrv_pos
     have hwV : f w∈V:=by
      have:=hrv_sub (a:=⟨w,ball_subset_closedBall hwE.1⟩) (by change dist w z₂ < r_v;rwa [dist_comm])
      rwa [mem_preimage,hF_ball w hwE.1] at this
     exact ⟨f w,hwV,w,hwE,rfl⟩
    have hd : IsOpen (φ.e.symm '' U_in):=by
     have:=C.isOpen_symm_image hU_open (hU_sub.trans h5)
     rwa [hC_φ] at this
    refine ⟨?_,fun h0U => ?_⟩
    ·
     rw [_root_.mem_closure_iff]
     intro V hV h0V
     have h51 : IsOpen (φ.source∩φ.e ⁻¹' V) :=
      φ.e.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source hV
     have hqV : q∈φ.source∩φ.e ⁻¹' V :=
      ⟨h34,by rw [mem_preimage,hq_0];exact h0V⟩
     obtain ⟨x,⟨hxS,hxV⟩,hxD⟩:=_root_.mem_closure_iff.mp hX _ h51 hqV
     obtain ⟨w,hwU,hwx⟩:=hD_sub hxD
     have hweq : w=φ.e x:=by
      rw [← hwx,φ.right_inv (h5 (hU_sub hwU))]
     exact ⟨w,hweq ▸ hxV,hwU⟩
    ·
     have hqU : q∈φ.e.symm '' U_in :=
      ⟨0,h0U,by rw [← hq_0,φ.left_inv h34]⟩
     obtain ⟨x,hxU,hxE⟩:=_root_.mem_closure_iff.mp h27 _ hd hqU
     exact Set.disjoint_left.mp hE_disj hxE hxU
   by_cases hab : a₁=b₁
   ·
    have hy : v2 0=v2 1:=by rw [h16,h29,hab]
    have h8 : InjOn v2 (Ico 0 1):=by
     intro t₁ ht₁ t₂ ht₂ heq
     by_cases h10 : t₁=0
     ·
      by_cases h20 : t₂=0
      · rw [h10,h20]
      ·
       exfalso
       have h47 : t₂∈Ioo (0 : ℝ) 1:=⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),ht₂.2⟩
       have hG2:=(hk t₂ h47).1
       have h68 : v2 t₁=φ.e a₁:=by rw [h10,h16]
       rw [h68] at heq
       have haG : a₁∈G:=by
         have:=congrArg φ.e.symm heq
         rw [φ.left_inv h19] at this;rwa [this]
       exact (hG.frontier_eq ▸ h43).2 haG
     ·
      by_cases h20 : t₂=0
      ·
       exfalso
       have h31 : t₁∈Ioo (0 : ℝ) 1:=⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),ht₁.2⟩
       have hG1:=(hk t₁ h31).1
       have h61 : v2 t₂=φ.e a₁:=by rw [h20,h16]
       rw [h61] at heq
       have haG : a₁∈G:=by
         have:=congrArg φ.e.symm heq
         rw [φ.left_inv h19] at this;rwa [← this]
       exact (hG.frontier_eq ▸ h43).2 haG
      ·
       exact h22 ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h10),ht₁.2⟩
         ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20),ht₂.2⟩ heq
    obtain ⟨ε₀,hε₀,hw_vals,hUin_sub,hUin_open,hD_sub,hE_disj⟩ :=
     L80 hG f hs ht hf hi φ hu₁_sph hu₂_sph h50 hS hD hp
      zero_lt_one (by norm_num : (1 / 2 : ℝ)∈Ioo 0 1) hR hy h8
      (by rintro _ ⟨t,ht,rfl⟩;exact ball_subset_ball hρsm_le_q (hβ_mem_sm t ht).2)
      (by
       rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
       by_cases h0 : t=0
       · right;subst h0;rw [h16,φ.left_inv h19];exact h43
       ·
         by_cases h1 : t=1
         · right;subst h1;rw [h29,φ.left_inv h28];exact h42
         ·
          left;have ht_Ioo : t∈Ioo (0 : ℝ) 1:=⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
          rw [(hk t ht_Ioo).2];exact ⟨v8 t,⟨t,ht_Ioo,rfl⟩,rfl⟩)
      h41 (by rw [hc (1 / 2) (by norm_num),hl])
      (by simpa using h45) h25
    obtain ⟨h0_cl,h0_nUin⟩:=h3 hUin_open hUin_sub hD_sub hE_disj
    have h57 : (0 : ℂ) ∉ v2 '' Icc 0 1:=by
     rintro ⟨t,ht,ht0⟩
     by_cases h0 : t=0
     ·
      subst h0;rw [h16] at ht0
      apply hu₁_ne_q
      have:=congrArg φ.e.symm (ht0.trans hq_0.symm)
      rwa [φ.left_inv h19,φ.left_inv h34] at this
     ·
      by_cases h1 : t=1
      ·
       subst h1;rw [h29] at ht0
       apply hu₂_ne_q
       have:=congrArg φ.e.symm (ht0.trans hq_0.symm)
       rwa [φ.left_inv h28,φ.left_inv h34] at this
      ·
       have ht_Ioo : t∈Ioo (0 : ℝ) 1:=⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
       have h58:=(hk t ht_Ioo).1
       rw [ht0,← hq_0,φ.left_inv h34] at h58
       exact (hG.frontier_eq ▸ h56).2 h58
    have h55 : L89 (fun t => v2 t - 0) 0 1=0 :=
     (hw_vals 0 h57).resolve_right fun he => h0_nUin ⟨h57,he⟩
    have h67:=L21 hR hy h57
    rw [h55] at h67
    obtain ⟨δ₀,hδ0_pos,hδ0_sub⟩:=Metric.mem_nhds_iff.mp h67
    obtain ⟨w,hw_in,hw_dist⟩:=Metric.mem_closure_iff.mp h0_cl δ₀ hδ0_pos
    have hw0 : L89 (fun t => v2 t - w) 0 1=0 :=
     hδ0_sub (by rw [mem_ball,dist_comm];exact hw_dist)
    have hwe:=hw_in.2;rw [hw0] at hwe;rcases hε₀ with rfl | rfl <;> omega
   ·
    have h17 : a₁∈frontier G∩C.B:=by
     refine ⟨h43,?_⟩
     dsimp [LocalCollar.B];rw [hC_φ,h48]
     exact ⟨φ.e a₁,
      ball_subset_ball (le_trans hρsm_le_q hg.le) (h16 ▸ (hβ_mem_sm 0 (left_mem_Icc.mpr zero_le_one)).2),
      φ.left_inv h19⟩
    have h15 : b₁∈frontier G∩C.B:=by
     refine ⟨h42,?_⟩
     dsimp [LocalCollar.B];rw [hC_φ,h48]
     exact ⟨φ.e b₁,
      ball_subset_ball (le_trans hρsm_le_q hg.le) (h29 ▸ (hβ_mem_sm 1 (right_mem_Icc.mpr zero_le_one)).2),
      φ.left_inv h28⟩
    rw [C.frontier_inter_B] at h17 h15
    obtain ⟨w₁,⟨⟨s₁,hs1_Ioo,rfl⟩,hw1_2⟩,hw1_eq⟩:=h17
    obtain ⟨w₂,⟨⟨s₂,hs2_Ioo,rfl⟩,hw2_2⟩,hw2_eq⟩:=h15
    have h39 : C.α s₁=φ.e a₁:=by
     rw [← hw1_eq,hC_φ,φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw1_2))]
    have h37 : C.α s₂=φ.e b₁:=by
     rw [← hw2_eq,hC_φ,φ.right_inv (C.ball_sub_one (C.ball2_sub_ball1 hw2_2))]
    have h53 : s₁≠s₂:=fun h => hab (by
     have h1 : φ.e a₁=φ.e b₁:=by rw [← h39,← h37,h]
     have:=congrArg φ.e.symm h1
     rwa [φ.left_inv h19,φ.left_inv h28] at this)
    have hM : s₁∈Icc (s_q - v4) (s_q+v4):=by
     by_contra h64
     have hsm : C.α s₁∈ball (0 : ℂ) v5:=by
      rw [h39,← h16];exact (hβ_mem_sm 0 (left_mem_Icc.mpr zero_le_one)).2
     have hnotK:=hδsm_sub (ball_subset_ball (min_le_right _ _) hsm)
     apply hnotK;refine ⟨s₁,?_,rfl⟩
     simp only [mem_Icc,not_and_or,not_le] at h64
     rcases h64 with hlt | hgt
     · exact Or.inl ⟨hs1_Ioo.1.le,hlt.le⟩
     · exact Or.inr ⟨hgt.le,hs1_Ioo.2.le⟩
    have hI : s₂∈Icc (s_q - v4) (s_q+v4):=by
     by_contra h64
     have hsm : C.α s₂∈ball (0 : ℂ) v5:=by
      rw [h37,← h29];exact (hβ_mem_sm 1 (right_mem_Icc.mpr zero_le_one)).2
     have hnotK:=hδsm_sub (ball_subset_ball (min_le_right _ _) hsm)
     apply hnotK;refine ⟨s₂,?_,rfl⟩
     simp only [mem_Icc,not_and_or,not_le] at h64
     rcases h64 with hlt | hgt
     · exact Or.inl ⟨hs2_Ioo.1.le,hlt.le⟩
     · exact Or.inr ⟨hgt.le,hs2_Ioo.2.le⟩
    exact L33 hG eJ f hs ht hf hi F hF_cont hF_ball φ C hC_φ h48
     hG_one_side hz₁ hz₂ h56 hq_0 h34 rfl h32 hu₁_sph hu₂_sph h50 hS
     hu₁_ne_q hu₂_ne_q hD hp hg hρsm_le_q h5 h4
     h25 h21 h52 h6 h7 hs1_Ioo hs2_Ioo h53 hM hI
     hz1_cl_D hz2_cl_E (fun t ht' => (hβ_mem_sm t ht').2) hR hc h22 hk
     h41 h45 h43 h42 h19 h28 h16 h29 h39 h37 h3
theorem caratheodory_riemann_surface {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Set X} (hG : IsOpen G) (hJordan : Nonempty (Circle ≃ₜ ↥(frontier G)))
  (f : OpenPartialHomeomorph ℂ X) (hs : f.source=ball 0 1) (ht : f.target=G)
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
  (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target) :
  ∃ F : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closure G),
   ∀ (z : ℂ) (hz : z∈ball (0 : ℂ) 1),
    (F ⟨z,ball_subset_closedBall hz⟩ : X)=f z:=by
 obtain ⟨eJ⟩:=hJordan
 obtain ⟨F,hF_cont,hF_surj,hF_ball,hF_sph⟩ :=
  L1 hG eJ f hs ht hf hi
 have h0 : Function.Injective F :=
  L58 hG eJ f hs ht hf hi F hF_cont hF_ball hF_sph
 have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
 refine ⟨hF_cont.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective F ⟨h0,hF_surj⟩),?_⟩
 intro z hz
 exact hF_ball z hz
end
end MO350793
theorem OMA.solution : type_of% @OMA.S_mo_350793.main := by
 intro X _ _ _ _ _ _ _ G hG _ hJ f hs ht hf hi
 exact MO350793.caratheodory_riemann_surface hG hJ f hs ht hf hi

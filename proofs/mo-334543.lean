import OMAStatements.S_mo_334543

namespace OMA.P_mo_334543

open OMA.S_mo_334543 Finset Filter Set
open scoped Topology

noncomputable section

private abbrev W := walkWeight

private lemma nn {a : ℕ → ℝ} (ha : ∀ h, 0 ≤ a h) (h : ℕ) (t : Walk) : 0 ≤ W a h t := by
  induction t generalizing h with
  | nil => exact zero_le_one
  | node _ l r hl hr => exact mul_nonneg (mul_nonneg (ha h) (hl _)) (hr _)

private lemma monoW {a b : ℕ → ℝ} {h j : ℕ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hh : ∀ k, a (h+k) ≤ b (j+k)) (t : Walk) : W a h t ≤ W b j t := by
  induction t generalizing h j with
  | nil => exact le_rfl
  | node _ l r hl hr =>
    change a h * _ * _ ≤ b j * _ * _
    apply mul_le_mul _ (hr hh) (nn ha _ _) (mul_nonneg (hb _) (nn hb _ _))
    apply mul_le_mul (by simpa only [Nat.add_zero] using hh 0) _ (nn ha _ _) (hb _)
    apply hl
    intro k
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using hh (k+1)

private lemma scaleW (q : ℝ) (a : ℕ → ℝ) (h : ℕ) (t : Walk) :
    W (fun i => q*a i) h t = q^t.numNodes * W a h t := by
  induction t generalizing h with
  | nil => simp [W,walkWeight]
  | node _ l r hl hr => simp only [W,walkWeight,BinaryTree.numNodes,pow_succ,pow_add] at *; rw [hl,hr]; ring

private def box : ℕ → Finset Walk
  | 0 => ∅
  | n+1 => insert .nil (BinaryTree.pairwiseNode (box n) (box n))

private lemma mem_box (t : Walk) (n : ℕ) : t ∈ box n ↔ t.height < n := by
  induction n generalizing t with
  | zero => simp [box]
  | succ n ih =>
    cases t with
    | nil => simp [box,BinaryTree.height]
    | node v l r =>
      cases v
      simp [box,BinaryTree.pairwiseNode,BinaryTree.height,ih]
      change (∃ a b : Walk, (a.height < n ∧ b.height < n) ∧ BinaryTree.node () a b = BinaryTree.node () l r) ↔ _
      simp

private lemma boxes : Tendsto box atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup BinaryTree.height + 1)] with n hn
  intro t ht
  apply (mem_box t n).2
  have := Finset.le_sup (f := BinaryTree.height) ht
  omega

private def stage (a : ℕ → ℝ) (h n : ℕ) := ∑ t ∈ box n, W a h t

private lemma stage_succ (a : ℕ → ℝ) (h n : ℕ) :
    stage a h (n+1) = 1+a h*stage a (h+1) n*stage a h n := by
  classical
  have hnil : (BinaryTree.nil : Walk) ∉ BinaryTree.pairwiseNode (box n) (box n) := by
    simp [BinaryTree.pairwiseNode,Function.Embedding.coeFn_mk]
  simp only [stage,box,sum_insert hnil]
  rw [Finset.sum_map]
  change 1 + (∑ p ∈ box n ×ˢ box n, a h * W a (h+1) p.1 * W a h p.2) = _
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← Finset.mul_sum]

private lemma of_stage {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {h : ℕ} {B : ℝ}
    (hh : ∀ n, stage a h n ≤ B) : Summable (W a h) := by
  apply summable_of_sum_le (nn ha h)
  intro s
  obtain ⟨n,hn⟩ := (tendsto_atTop.mp boxes s).exists
  exact (sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => nn ha _ i)).trans (hh n)

private def total (a : ℕ → ℝ) (h : ℕ) := ∑' t, W a h t

private lemma equation {a : ℕ → ℝ} {h : ℕ} (hh : Summable (W a h)) (hn : Summable (W a (h+1))) :
    total a h = 1+a h*total a (h+1)*total a h := by
  have f : Tendsto (stage a h) atTop (𝓝 (total a h)) := hh.hasSum.comp boxes
  have g : Tendsto (stage a (h+1)) atTop (𝓝 (total a (h+1))) := hn.hasSum.comp boxes
  have he := f.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,stage_succ] at he
  exact tendsto_nhds_unique he (tendsto_const_nhds.add ((tendsto_const_nhds.mul g).mul f))

private lemma tail_sum {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {H : ℕ} (hs : ∀ h ≥ H, a h ≤ 1/4) :
    ∀ h ≥ H, Summable (W a h) := by
  have hb (n : ℕ) : ∀ h ≥ H, stage a h n ≤ 2 := by
    induction n with
    | zero => simp [stage,box]
    | succ n ih =>
      intro h hh
      rw [stage_succ]
      have ht : a h*stage a (h+1) n*stage a h n ≤ (1/4:ℝ)*2*2 := by
        gcongr
        · exact sum_nonneg fun t _ => nn ha _ t
        · exact sum_nonneg fun t _ => nn ha _ t
        · exact hs _ hh
        · exact ih _ (by omega)
        · exact ih _ hh
      linarith
  exact fun h hh => of_stage ha (fun n => hb n h hh)

private lemma extend_one {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {h : ℕ}
    (hh : Summable (W a h)) (hn : Summable (W a (h+1)))
    {Q : ℝ} (hQ : 1<Q) (hs : Summable (W (fun i => Q*a i) (h+1))) :
    ∃ q > (1:ℝ), Summable (W (fun i => q*a i) h) := by
  let q (n : ℕ) := 1+(Q-1)*(1/((n:ℝ)+1))
  have hq (n : ℕ) : 1 < q n := by dsimp [q]; linarith [mul_pos (sub_pos.mpr hQ) (by positivity : 0 < 1/((n:ℝ)+1))]
  have hb (n : ℕ) : q n ≤ Q := by
    have hn' : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [q]; nlinarith [mul_nonneg (sub_nonneg.mpr hQ.le) (sub_nonneg.mpr hn')]
  have hlim : Tendsto q atTop (𝓝 1) := by
    simpa [q] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Q-1))
  have cmp (n : ℕ) (t : Walk) : W (fun i => q n*a i) (h+1) t ≤ W (fun i => Q*a i) (h+1) t := by
    simp only [scaleW]
    gcongr <;> first | exact nn ha _ _ | exact (hq n).le.trans' zero_le_one | exact hb n
  have hnq (n : ℕ) : Summable (W (fun i => q n*a i) (h+1)) :=
    hs.of_nonneg_of_le (nn (fun i => mul_nonneg ((hq n).le.trans' zero_le_one) (ha i)) _) (cmp n)
  have ht : Tendsto (fun n => total (fun i => q n*a i) (h+1)) atTop (𝓝 (total a (h+1))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro t
      simp only [scaleW]
      simpa using (hlim.pow t.numNodes).mul_const (W a (h+1) t)
    · exact Eventually.of_forall fun n t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (nn (fun i => mul_nonneg ((hq n).le.trans' zero_le_one) (ha i)) _ _)]
        exact cmp n t
  have eqn := equation hh hn
  have hv : 0 ≤ total a h := tsum_nonneg (nn ha h)
  have hlt : a h*total a (h+1) < 1 := by
    by_contra! hh'
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') hv]
  have ht' : Tendsto (fun n => q n*a h*total (fun i => q n*a i) (h+1)) atTop (𝓝 (a h*total a (h+1))) := by
    simpa using (hlim.mul_const (a h)).mul ht
  obtain ⟨n,hn'⟩ := (ht'.eventually (gt_mem_nhds hlt)).exists
  let a' (i : ℕ) := q n*a i
  have ha' (i : ℕ) : 0 ≤ a' i := mul_nonneg ((hq n).le.trans' zero_le_one) (ha i)
  let B := (1-a' h*total a' (h+1))⁻¹
  have hp : 0 < 1-a' h*total a' (h+1) := sub_pos.mpr hn'
  have hB : 0 ≤ B := (inv_pos.mpr hp).le
  have be : 1+a' h*total a' (h+1)*B = B := by dsimp [B]; field_simp; ring
  refine ⟨q n,hq n,of_stage ha' (B := B) ?_⟩
  intro j
  induction j with
  | zero => simpa [stage,box] using hB
  | succ j ih =>
    rw [stage_succ,← be]
    apply add_le_add_right
    apply mul_le_mul _ ih (sum_nonneg fun t _ => nn ha' _ _) (mul_nonneg (ha' _) (tsum_nonneg (nn ha' _)))
    apply mul_le_mul_of_nonneg_left _ (ha' _)
    exact (hnq n).sum_le_tsum _ (fun t _ => nn ha' _ _)

private def v (ρ : ℝ) (i : ℕ) : ℝ := (2+i*ρ)⁻¹
private def edge (d : ℕ) (ρ : ℝ) (i : ℕ) : ℝ := d*v ρ i*v ρ (i+1)
private def capped (d : ℕ) (ρ : ℝ) (k i : ℕ) : ℝ := d*visit ρ k i*visit ρ k (i+1)

private lemma vpos {ρ : ℝ} (hr : 0 ≤ ρ) (i : ℕ) : 0 < v ρ i := by unfold v; positivity
private lemma vle {ρ : ℝ} (hr : 0 ≤ ρ) (i : ℕ) : v ρ i ≤ 1 := by
  unfold v
  rw [inv_le_one₀ (by positivity)]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hr]

private lemma visit_bds {ρ : ℝ} (hr : 0 ≤ ρ) (k i : ℕ) :
    v ρ i ≤ visit ρ k i ∧ visit ρ k i ≤ 1 := by
  by_cases h : i ≤ k
  · simpa only [visit,if_pos h,v] using And.intro (le_refl (v ρ i)) (vle hr i)
  · simpa only [visit,if_neg h] using And.intro (vle hr i) (le_refl (1:ℝ))

private lemma en {ρ : ℝ} (hr : 0 ≤ ρ) (d i : ℕ) : 0 ≤ edge d ρ i :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (vpos hr _).le) (vpos hr _).le

private lemma cn {ρ : ℝ} (hr : 0 ≤ ρ) (d k i : ℕ) : 0 ≤ capped d ρ k i :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((vpos hr _).le.trans (visit_bds hr k i).1))
    ((vpos hr _).le.trans (visit_bds hr k (i+1)).1)

private lemma edge_anti {ρ : ℝ} (hr : 0 ≤ ρ) (d : ℕ) : Antitone (edge d ρ) := by
  have hv : Antitone (v ρ) := by
    intro i j hij
    apply inv_anti₀ (by positivity : 0 < 2+(i:ℝ)*ρ)
    gcongr
  intro i j hij
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hv hij) (Nat.cast_nonneg d)) (hv (Nat.succ_le_succ hij))
    (vpos hr _).le (mul_nonneg (Nat.cast_nonneg _) (vpos hr _).le)

private lemma from_prime {d : ℕ} (hd : 0<d) {ρ : ℝ} (hr : 0 ≤ ρ) (hs : Summable (primeWeight d ρ)) :
    Summable (W (edge d ρ) 2) := by
  let c := (d:ℝ)*v ρ 1*v ρ 1*v ρ 2
  have hc : 0<c := mul_pos (mul_pos (mul_pos (by exact_mod_cast hd) (vpos hr 1)) (vpos hr 1)) (vpos hr 2)
  have hh : Summable (fun t => c*W (edge d ρ) 2 t) := by
    apply hs.of_nonneg_of_le (fun t => mul_nonneg hc.le (nn (en hr d) _ t))
    intro t
    let k := t.numNodes+1
    change c*_ ≤ ((d:ℝ)*visit ρ k 1*visit ρ k 1*visit ρ k 2)*W (capped d ρ k) 2 t
    apply mul_le_mul _ (monoW (en hr d) (cn hr d k) ?_ t) (nn (en hr d) _ _) (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((vpos hr _).le.trans (visit_bds hr _ _).1))
        ((vpos hr _).le.trans (visit_bds hr _ _).1)) ((vpos hr _).le.trans (visit_bds hr _ _).1))
    · have h₁ := (vpos hr 1).le.trans (visit_bds hr k 1).1
      have h₂ := (vpos hr 2).le.trans (visit_bds hr k 2).1
      have hpre : 0 ≤ (d:ℝ)*visit ρ k 1*visit ρ k 1 := by positivity
      dsimp only [c]
      gcongr <;> first | exact (visit_bds hr _ _).1 | exact (vpos hr _).le | exact (vpos hr _).le.trans (visit_bds hr _ _).1 | (repeat' apply mul_nonneg <;> first | exact (vpos hr _).le | exact (vpos hr _).le.trans (visit_bds hr _ _).1 | positivity)
      all_goals exact hpre
    · intro j
      unfold edge capped
      gcongr <;> first | exact (visit_bds hr _ _).1 | exact (vpos hr _).le | exact (vpos hr _).le.trans (visit_bds hr _ _).1 | (repeat' apply mul_nonneg <;> first | exact (vpos hr _).le | exact (vpos hr _).le.trans (visit_bds hr _ _).1 | positivity)
  simpa [← mul_assoc,hc.ne'] using hh.mul_left c⁻¹

private lemma below_cap (d : ℕ) (ρ : ℝ) (k h : ℕ) (t : Walk) (H : h+t.numNodes ≤ k) :
    W (capped d ρ k) h t = W (edge d ρ) h t := by
  induction t generalizing h with
  | nil => rfl
  | node _ l r hl hr =>
    simp only [BinaryTree.numNodes] at H
    simp only [W,walkWeight]
    rw [show walkWeight (capped d ρ k) (h+1) l = _ from hl _ (by omega),
      show walkWeight (capped d ρ k) h r = _ from hr _ (by omega)]
    simp [capped,edge,visit,v,show h≤k by omega,show h+1≤k by omega]

private lemma cap_loss (d : ℕ) {ρ : ℝ} (hr : 0≤ρ) (k h : ℕ) (t : Walk) (H : h+t.numNodes ≤ k+1) :
    W (capped d ρ k) h t ≤ (2+(k+1:ℕ)*ρ)*W (edge d ρ) h t := by
  have hfac : 1 ≤ 2+((k+1:ℕ):ℝ)*ρ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k+1)) hr]
  induction t generalizing h with
  | nil => simpa [W,walkWeight] using hfac
  | node _ l r hl ihr =>
    simp only [BinaryTree.numNodes] at H
    by_cases hij : h+1 ≤ k
    · have ha : capped d ρ k h = edge d ρ h := by simp [capped,edge,v,visit,hij,show h≤k by omega]
      have hL := hl (h+1) (by omega)
      simp only [W,walkWeight,ha,below_cap d ρ k h r (by omega)]
      calc _ ≤ edge d ρ h*((2+((k+1:ℕ):ℝ)*ρ)*W (edge d ρ) (h+1) l)*W (edge d ρ) h r := by
                gcongr <;> first | exact nn (en hr d) _ _ | exact en hr d _ | exact hL
           _ = _ := by ring
    · have he : h=k := by omega
      subst h
      have hn₁ : l.numNodes = 0 := by omega
      have hn₂ : r.numNodes = 0 := by omega
      have nil_of_zero (s : Walk) (hs : s.numNodes=0) : s = .nil := by
        cases s <;> simp_all
      rw [nil_of_zero l hn₁,nil_of_zero r hn₂]
      simp [W,walkWeight,capped,edge,visit,v]
      have h₀ : (2+((k:ℝ)+1)*ρ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp [h₀]
      <;> ring

private lemma prime_nn (d : ℕ) {ρ : ℝ} (hr : 0≤ρ) (t : Walk) : 0 ≤ primeWeight d ρ t := by
  let k := t.numNodes+1
  have hV (i : ℕ) := (vpos hr i).le.trans (visit_bds hr k i).1
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (hV 1)) (hV 1)) (hV 2))
    (nn (cn hr d k) 2 t)

private lemma prime_upper (d : ℕ) {ρ : ℝ} (hr : 0≤ρ) (t : Walk) :
    primeWeight d ρ t ≤ (d:ℝ)*(2+((t.numNodes:ℝ)+2)*ρ)*W (edge d ρ) 2 t := by
  let k := t.numNodes+1
  change (d:ℝ)*visit ρ k 1*visit ρ k 1*visit ρ k 2*W (capped d ρ k) 2 t ≤ _
  have hpre : (d:ℝ)*visit ρ k 1*visit ρ k 1*visit ρ k 2 ≤ d := calc
    _ ≤ (d:ℝ)*1*1*1 := by gcongr <;> first | exact (visit_bds hr _ _).2 | exact (vpos hr _).le.trans (visit_bds hr _ _).1 | norm_num
    _ = _ := by ring
  have hc := cap_loss d hr k 2 t (by dsimp [k]; omega)
  have hb := mul_le_mul hpre hc (nn (cn hr d k) _ _) (Nat.cast_nonneg d)
  apply hb.trans_eq
  dsimp only [k]
  push_cast
  ring

private lemma stable {d : ℕ} {ρ : ℝ} (hr : 0<ρ) (hs : Summable (W (edge d ρ) 2)) :
    ∃ q > (1:ℝ), Summable (W (fun i => q*edge d ρ i) 2) := by
  let a := edge d ρ
  have ha := en hr.le d
  have allSum (h : ℕ) (hh : 2≤h) : Summable (W a h) := by
    apply hs.of_nonneg_of_le (nn ha h)
    exact monoW ha ha (fun k => edge_anti hr.le d (by omega))
  obtain ⟨H,hH⟩ := exists_nat_ge ((8*(d:ℝ))/ρ)
  have tail (h : ℕ) (hh : H ≤ h) : 2*a h ≤ 1/4 := by
    have hh' : (H:ℝ) ≤ h := by exact_mod_cast hh
    have h₀ := (div_le_iff₀ hr).mp (hH.trans hh')
    calc 2*a h ≤ 2*((d:ℝ)*v ρ h*1) := by
           unfold a edge
           gcongr <;> first | exact vle hr.le _ | (repeat' apply mul_nonneg <;> first | exact (vpos hr.le _).le | positivity)
         _ ≤ _ := by
           unfold v
           have hp : 0 < 2+(h:ℝ)*ρ := by positivity
           field_simp
           linarith
  have aux (j : ℕ) : ∀ h ≥ 2, H ≤ h+j →
      ∃ q > (1:ℝ), Summable (W (fun i => q*a i) h) := by
    induction j with
    | zero => exact fun h _ hh => ⟨2,by norm_num,tail_sum (fun i => mul_nonneg (by norm_num) (ha i)) tail h (by omega)⟩
    | succ j ih =>
      intro h hh hle
      obtain ⟨Q,hQ,hq⟩ := ih (h+1) (by omega) (by omega)
      exact extend_one ha (allSum h hh) (allSum _ (by omega)) hQ hq
  exact aux H 2 le_rfl (by omega)

private lemma shrink {d : ℕ} {ρ : ℝ} (hr : 0 < ρ) {q : ℝ} (hq : 1<q)
    (hs : Summable (W (fun i => q*edge d ρ i) 2)) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < ρ ∧ Summable (primeWeight d ρ') := by
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, s^3 < q :=
    ((continuousAt_id.pow 3).eventually (gt_mem_nhds (by simpa using hq))).filter_mono nhdsWithin_le_nhds
  have hv : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s,hs₁,hsq⟩ := (hv.and hev).exists
  change 1<s at hs₁
  have hsp := zero_lt_one.trans hs₁
  let r := ρ/s
  have hpos : 0<r := div_pos hr hsp
  have hsm : r<ρ := div_lt_self hr hs₁
  have hvi (i : ℕ) : v r i ≤ s*v ρ i := by
    have h₁ : 0<2+(i:ℝ)*r := by positivity
    have h₂ : 0<2+(i:ℝ)*ρ := by positivity
    have he : s*r=ρ := by dsimp [r]; field_simp
    unfold v
    field_simp
    nlinarith [congrArg (fun z : ℝ => (i:ℝ)*z) he]
  have he (i : ℕ) : edge d r i ≤ s^2 * edge d ρ i := by
    calc _ ≤ (d:ℝ)*(s*v ρ i)*(s*v ρ (i+1)) := by
           unfold edge
           exact mul_le_mul (mul_le_mul_of_nonneg_left (hvi i) (Nat.cast_nonneg d)) (hvi (i+1))
             (vpos hpos.le _).le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hsp.le (vpos hr.le _).le))
         _ = _ := by unfold edge; ring
  let C := 2+2*r + r/(s-1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have poly (n : ℕ) : 2+((n:ℝ)+2)*r ≤ C*s^n := by
    have hber := one_add_mul_le_pow (a := s-1) (by linarith) n
    rw [show 1+(s-1)=s by ring] at hber
    have hpow : 1 ≤ s^n := one_le_pow₀ hs₁.le
    have hdiv := (div_mul_cancel₀ r (sub_ne_zero.mpr hs₁.ne'))
    have hm := mul_le_mul_of_nonneg_right hber (div_nonneg hpos.le (sub_nonneg.mpr hs₁.le))
    dsimp [C]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (show 0≤2+2*r by positivity),
      congrArg (fun z : ℝ => (n:ℝ)*z) hdiv, div_nonneg hpos.le (sub_nonneg.mpr hs₁.le)]
  refine ⟨r,hpos,hsm,(hs.mul_left ((d:ℝ)*C)).of_nonneg_of_le (prime_nn d hpos.le) ?_⟩
  intro t
  have hm := monoW (en hpos.le d) (fun i => mul_nonneg (sq_nonneg s) (en hr.le d i))
    (h := 2) (j := 2) (fun k => he (2+k)) t
  rw [scaleW] at hm
  have hp := prime_upper d hpos.le t
  apply hp.trans
  calc
    _ ≤ (d:ℝ)*(C*s^t.numNodes)*((s^2)^t.numNodes*W (edge d ρ) 2 t) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (poly _) (Nat.cast_nonneg d)) hm (nn (en hpos.le d) _ _) _
      positivity
    _ = (d:ℝ)*C*((s^3)^t.numNodes * W (edge d ρ) 2 t) := by rw [← pow_mul,← pow_mul]; ring
    _ ≤ _ := by
      rw [scaleW]
      gcongr <;> first | exact nn (en hr.le d) _ _ | positivity | exact hsq.le

private lemma zero_diverges {d : ℕ} (hd : 2≤d) : ¬ Summable (primeWeight d 0) := by
  intro h
  have hs := from_prime (by omega : 0<d) le_rfl h
  have ha (i : ℕ) : edge d 0 i = (d:ℝ)/4 := by simp [edge,v]; ring
  have he : W (edge d 0) 2 = W (edge d 0) 3 := by
    ext t
    apply le_antisymm <;> apply monoW (en le_rfl d) (en le_rfl d) <;> simp [ha]
  have h₃ := hs
  rw [he] at h₃
  have hEq := equation hs h₃
  have htot : total (edge d 0) 2 = total (edge d 0) 3 := congrArg tsum he
  rw [← htot,ha] at hEq
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [sq_nonneg (total (edge d 0) 2-1),mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg (total (edge d 0) 2))]

private lemma divergent_critical {d : ℕ} (hd : 2≤d) : ¬ Summable (primeWeight d (critical d)) := by
  intro hs
  let S := {ρ : ℝ | 0 ≤ ρ ∧ Summable (primeWeight d ρ)}
  have hbd : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hn : S.Nonempty := by
    let r : ℝ := 8*d+1
    have hr : 0<r := by dsimp [r]; positivity
    have hh : 2*edge d r 2 ≤ 1/4 := by
      unfold edge v
      push_cast
      have h₁ : 0 < 2+2*r := by positivity
      have h₂ : 0 < 2+(2+1)*r := by positivity
      field_simp
      dsimp [r]
      nlinarith [sq_nonneg (d:ℝ),Nat.cast_nonneg (α := ℝ) d]
    have ht : ∀ h ≥ 2, 2*edge d r h ≤ 1/4 := fun h h₂ =>
      (mul_le_mul_of_nonneg_left (edge_anti hr.le d h₂) (by norm_num)).trans hh
    obtain ⟨z,hz,-,hS⟩ := shrink hr (by norm_num : (1:ℝ)<2)
      (tail_sum (fun i => mul_nonneg (by norm_num) (en hr.le d i)) ht 2 le_rfl)
    exact ⟨z,hz.le,hS⟩
  have hc : 0 ≤ critical d := le_csInf hn (fun _ h => h.1)
  rcases hc.eq_or_lt with h₀ | hp
  · rw [← h₀] at hs
    exact zero_diverges hd hs
  · obtain ⟨q,hq,hS⟩ := stable hp (from_prime (by omega) hp.le hs)
    obtain ⟨r,hr,hlt,hrs⟩ := shrink hp hq hS
    exact hlt.not_ge (csInf_le hbd (show r∈S from ⟨hr.le,hrs⟩))

end

end OMA.P_mo_334543

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334543.main) := by
  intro h
  exact OMA.P_mo_334543.divergent_critical (d := 2) le_rfl (h 2 le_rfl)


import OMAReductions.R_oeis_a188342_R1_H2_R1

open Finset Real

private noncomputable def f (x : ℝ) := log (x+1) - log x

private theorem fd {x : ℝ} (hx : 0 < x) :
    HasDerivAt f (-1/(x*(x+1))) x := by
  have h := (((hasDerivAt_id' x).add_const 1).log (by simp; positivity)).sub
    ((hasDerivAt_id' x).log hx.ne')
  convert h using 1 <;> first | rfl | (field_simp; ring)

private theorem fa {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : f b ≤ f a := by
  have hb := ha.trans_le hab
  unfold f
  rw [← log_div (by positivity) hb.ne', ← log_div (by positivity) ha.ne']
  exact log_le_log (by positivity) (by field_simp; linarith)

private noncomputable def w (t x : ℝ) := log x + (t+1) * f x

private theorem wd {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (w t) ((x-t)/(x*(x+1))) x := by
  convert ((hasDerivAt_id' x).log hx.ne').add ((fd hx).const_mul (t+1)) using 1 <;> first | rfl | (field_simp; ring)

private theorem wc {t a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ≤ a ∧ a ≤ t ∨ t ≤ a ∧ a ≤ b) : w t a ≤ w t b := by
  rcases h with ⟨le,at'⟩|⟨ta,le⟩
  · have d : DifferentiableOn ℝ (w t) (Set.Icc b a) :=
      fun x hx => (wd (t:=t) (hb.trans_le hx.1)).differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc b a) d.continuousOn
      (d.mono interior_subset) ?_ (Set.left_mem_Icc.mpr le) (Set.right_mem_Icc.mpr le) le
    intro x hx
    have e : x ∈ Set.Icc b a := interior_subset hx
    have xp := hb.trans_le e.1
    rw [(wd (t:=t) xp).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (e.2.trans at')) (by positivity)
  · have d : DifferentiableOn ℝ (w t) (Set.Icc a b) :=
      fun x hx => (wd (t:=t) (ha.trans_le hx.1)).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) d.continuousOn
      (d.mono interior_subset) ?_ (Set.left_mem_Icc.mpr le) (Set.right_mem_Icc.mpr le) le
    intro x hx
    have e : x ∈ Set.Icc a b := interior_subset hx
    have xp := ha.trans_le e.1
    rw [(wd (t:=t) xp).deriv]
    exact div_nonneg (sub_nonneg.mpr (ta.trans e.1)) (by positivity)

private theorem f2 {x : ℝ} (hx : 2 ≤ x) : 2 * f 2 ≤ x * f x := by
  have der : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun z => z * f z) (f y - 1/(y+1)) y := by
    intro y hp
    convert (hasDerivAt_id' y).mul (fd hp) using 1 <;> first | rfl | (field_simp; ring)
  have d : DifferentiableOn ℝ (fun z => z * f z) (Set.Ici 2) :=
    fun y hy => (der y (lt_of_lt_of_le (by norm_num) hy)).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 2) d.continuousOn
    (d.mono interior_subset) ?_ (Set.mem_Ici.mpr (le_refl (2:ℝ))) hx hx
  intro y hy
  have e : y ∈ Set.Ici (2 : ℝ) := interior_subset hy
  have hp : 0 < y := lt_of_lt_of_le (by norm_num) e
  rw [(der y hp).deriv]
  have h := log_le_sub_one_of_pos (show 0 < y / (y+1) by positivity)
  rw [log_div hp.ne' (by positivity)] at h
  unfold f
  have : y / (y+1) + 1/(y+1) = 1 := by field_simp
  linarith

private theorem cost {p q : ℝ} (hp : 3 ≤ p) (hq : 0 < q) :
    log 9 - log 16 + 2 * log p ≤ log q + w p q - (p+1) * f p := by
  let a := (p-1)/2
  have ha : 0 < a := by unfold a; linarith
  have hm : w a a ≤ w a q :=
    wc ha hq (by rcases le_total a q with e|e;exact Or.inr ⟨le_rfl,e⟩;exact Or.inl ⟨e,le_rfl⟩)
  have he : 2 * w a q = log q + w p q := by unfold w a; ring
  rw [← he]
  suffices hh : log 9 - log 16 + 2 * log p ≤ 2 * w a a - (p+1)*f p by linarith
  have hp0 : 0 < p := by linarith
  have hs : 0 < p-1 := by linarith
  have H := f2 (x:=p-1) (by linarith)
  unfold w a
  unfold f at *
  rw [show (p-1)/2+1 = (p+1)/2 by ring, log_div hs.ne' (by norm_num),
    log_div (by positivity) (by norm_num)]
  rw [sub_add_cancel,show (2:ℝ)+1=3 by norm_num] at H
  rw [show (9:ℝ)=3^2 by norm_num,show (16:ℝ)=2^4 by norm_num,log_pow,log_pow]
  push_cast
  linarith

private theorem cross {n : ℕ} {S D : Finset ℕ} {h : ℕ}
    (cs : S.card = n) (cd : D.card = n)
    (block : ∀ a ∈ S, ∀ b ∈ S, ∀ r : ℕ, Nat.Prime r → a < r → r < b → r ≠ h → r ∈ S)
    (prime : ∀ r ∈ D, Nat.Prime r)
    {i j : Fin n} (ij : i ≤ j) (inc : S.orderEmbOfFin cs i < D.orderEmbOfFin cd i) :
    S.orderEmbOfFin cs j ≤ D.orderEmbOfFin cd j := by
  let s := S.orderEmbOfFin cs
  let d := D.orderEmbOfFin cd
  by_contra! dec
  have sub : (Icc i j).image d ⊆ insert h ((Ioo i j).image s) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    by_cases he : d k = h
    · exact mem_insert.mpr (Or.inl he)
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    have l : s i < d k := lt_of_lt_of_le inc (d.monotone lo)
    have r : d k < s j := lt_of_le_of_lt (d.monotone hi) dec
    have mem : d k ∈ S := block _ (orderEmbOfFin_mem S cs i) _ (orderEmbOfFin_mem S cs j)
      _ (prime _ (orderEmbOfFin_mem D cd k)) l r he
    have rg : d k ∈ Set.range s := by rw [show Set.range s = (S:Set ℕ) from range_orderEmbOfFin S cs];exact mem
    obtain ⟨u,eu⟩ := rg
    rw [← eu] at l r
    exact mem_insert_of_mem (mem_image.mpr ⟨u,mem_Ioo.mpr ⟨s.lt_iff_lt.mp l,s.lt_iff_lt.mp r⟩,eu⟩)
  have size := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ d.injective,card_image_of_injective _ s.injective,
    Fin.card_Icc,Fin.card_Ioo] at size
  have : i ≠ j := by rintro rfl; exact (lt_asymm inc dec)
  omega

private theorem logsort {n : ℕ} {S : Finset ℕ} (cs : S.card = n)
    (p : ∀ r ∈ S, 0 < r) :
    (∑ i, log (S.orderEmbOfFin cs i : ℝ)) = log ((∏ r ∈ S, r : ℕ) : ℝ) ∧
    (∑ i, f (S.orderEmbOfFin cs i : ℝ)) =
      log ((∏ r ∈ S, (r+1) : ℕ) : ℝ) - log ((∏ r ∈ S, r : ℕ) : ℝ) := by
  have aux (g : ℕ → ℝ) : ∑ i, g (S.orderEmbOfFin cs i) = ∑ r ∈ S, g r := by
    refine sum_bij (fun i _ => S.orderEmbOfFin cs i) (fun i _ => orderEmbOfFin_mem _ cs i)
      (fun i _ j _ e => (S.orderEmbOfFin cs).injective e) ?_ (fun _ _ => rfl)
    intro r hr
    have : r ∈ Set.range (S.orderEmbOfFin cs) := by rw [range_orderEmbOfFin];exact hr
    obtain ⟨j,hj⟩ := this
    exact ⟨j,mem_univ _,hj⟩
  rw [aux (fun r => log r),aux (fun r => f r),Nat.cast_prod,Nat.cast_prod,
    log_prod (fun r hr => (Nat.cast_pos.mpr (p r hr)).ne'),
    log_prod (fun r _ => by positivity)]
  simp [f,sum_sub_distrib]

private theorem sortedCost {n : ℕ} (a : Fin n) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hp : 3 ≤ x a)
    (mx : Monotone x) (lo : ∀ i, a ≤ i)
    (one : ∀ i j, i ≤ j → x i < y i → x j ≤ y j)
    (h : ∑ i, f (y i) < ∑ i, f (x i)) :
    (∑ i, log (x i)) < (∑ i, log (y i)) ∧
    log 9 + log (x a) + (∑ i, log (x i)) < log 16 + log (y a) + ∑ i, log (y i) := by
  let A := univ.filter (fun i => x i < y i)
  have ne : A.Nonempty := by
    by_contra e
    apply h.not_ge
    apply sum_le_sum
    intro i _
    exact fa (hy i) (le_of_not_gt (fun z => e ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩))
  let k := A.min' ne
  have inc : x k < y k := (mem_filter.mp (A.min'_mem ne)).2
  have pos : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ w (x k) (y i) - w (x k) (x i) := by
    intro i _
    apply sub_nonneg.mpr
    apply wc (hx i) (hy i)
    rcases lt_or_ge i k with l|l
    · exact Or.inl ⟨le_of_not_gt (fun z => l.not_ge (min'_le A i (mem_filter.mpr
        ⟨mem_univ _,z⟩))),mx l.le⟩
    exact Or.inr ⟨mx l,one _ _ l inc⟩
  have total := single_le_sum pos (mem_univ a)
  unfold w at total
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at total
  have strict := mul_lt_mul_of_pos_left h (show 0 < x k + 1 by linarith [hx k])
  have e := pos a (mem_univ a)
  unfold w at e
  have main : (∑ i, log (x i)) < (∑ i, log (y i)) := by linarith
  refine ⟨main,?_⟩
  rcases le_total (y a) (x a) with l|l
  · have u := mul_nonneg (sub_nonneg.mpr (mx (lo k))) (sub_nonneg.mpr (fa (hy a) l))
    have c := cost hp (hy a)
    unfold w at c
    linarith
  · linarith [log_le_log (hx a) l,log_lt_log (by norm_num : (0:ℝ)<9) (by norm_num : (9:ℝ)<16)]

theorem OMA.solution : OMA.R_oeis_a188342_R1_H2_R1.H1 := by
  intro S p h ps mi hp sp block ab D cd dp defic q dq
  let a : Fin S.card := ⟨0,card_pos.mpr ⟨p,ps⟩⟩
  let x (i : Fin S.card) : ℝ := S.orderEmbOfFin rfl i
  let y (i : Fin S.card) : ℝ := D.orderEmbOfFin cd i
  have xa : x a = p := by
    unfold x a
    rw [orderEmbOfFin_zero]
    exact congrArg Nat.cast (le_antisymm (min'_le _ _ ps) (mi _ (min'_mem _ _)))
  have ya : y a ≤ q := by
    unfold y a
    rw [orderEmbOfFin_zero]
    exact Nat.cast_le.mpr (min'_le _ _ dq)
  have xp : ∀ i, 0 < x i := fun i =>
    Nat.cast_pos.mpr (sp _ (orderEmbOfFin_mem S rfl i)).pos
  have yp : ∀ i, 0 < y i := fun i =>
    Nat.cast_pos.mpr (dp _ (orderEmbOfFin_mem D cd i)).pos
  have mx : Monotone x := fun _ _ le =>
    Nat.cast_le.mpr ((S.orderEmbOfFin rfl).monotone le)
  have one : ∀ i j, i ≤ j → x i < y i → x j ≤ y j := by
    intro i j ij e
    exact Nat.cast_le.mpr (cross rfl cd block dp ij (Nat.cast_lt.mp e))
  have s0 : 0 < (∏ r ∈ S, r : ℕ) := prod_pos (fun r hr => (sp r hr).pos)
  have d0 : 0 < (∏ r ∈ D, r : ℕ) := prod_pos (fun r hr => (dp r hr).pos)
  have sd : 0 < (∏ r ∈ D, (r+1) : ℕ) := prod_pos (fun _ _ => by omega)
  obtain ⟨sx,fx⟩ := logsort (S:=S) rfl (fun r hr => (sp r hr).pos)
  obtain ⟨sy,fy⟩ := logsort cd (fun r hr => (dp r hr).pos)
  have hsum : ∑ i, f (y i) < ∑ i, f (x i) := by
    unfold y x
    rw [fy,fx]
    have l := log_lt_log (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.mul_pos (by decide : 0 < 2) s0))
      (Nat.cast_lt.mpr ab)
    have r := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr sd) (Nat.cast_le.mpr defic)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at l r
    linarith
  obtain ⟨l,r⟩ := sortedCost a x y xp yp (by rw [xa];exact_mod_cast hp)
    mx (fun i => Fin.mk_le_mk.mpr (Nat.zero_le _)) one hsum
  rw [xa] at r
  have le := log_le_log (yp a) ya
  unfold x y at l r
  rw [sx,sy] at l r
  refine ⟨Nat.cast_lt (α:=ℝ) |>.mp ((log_lt_log_iff (by positivity) (by positivity)).mp l),?_⟩
  have qp := (dp q dq).pos
  apply (Nat.cast_lt (α:=ℝ)).mp
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  linarith

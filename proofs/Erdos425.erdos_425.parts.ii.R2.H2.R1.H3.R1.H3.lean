import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1

/-! Square divisors give summable bounds for the cofactor vertices in dyadic prime ranges. -/
open Finset Erdos425 Erdos425.H2Transfer OMA.R_Erdos425_erdos_425_parts_ii_R4
namespace SquareBands

lemma graph {r : ℕ} (hr : 4 ≤ r) {A : Finset ℕ} (hR : RProductsDistinct r A)
    (hc : 2*r ≤ A.card) (f : ℕ → ℕ) (hf : ∀ a ∈ A, f a ∣ a)
    (B : Finset ℕ) (hb : B ⊆ A) (hn : B.Nonempty) :
    let X := B.image (fun a => a / f a)
    let Y := B.image f
    (B.card : ℝ) ≤ 2 * ((X.card : ℝ) * Y.card) ^ (H2Transfer.alpha r) + X.card + Y.card := by
  intro X Y
  let S := B.image (fun a => (a / f a, f a))
  have sc : S.card = B.card := by
    apply card_image_of_injOn
    intro a ha b hb' e
    simp only [Prod.mk.injEq] at e
    rw [← Nat.div_mul_cancel (hf a (hb ha)), ← Nat.div_mul_cancel (hf b (hb hb')), e.1, e.2]
  let x : ℝ := X.card
  let y : ℝ := Y.card
  have hx : 0 < x := by unfold x X; exact_mod_cast card_pos.mpr (hn.image _)
  have hy : 0 < y := by unfold y Y; exact_mod_cast card_pos.mpr (hn.image _)
  let E := (x*y) ^ (H2Transfer.alpha r)
  have he : 0 < E := by unfold E; positivity
  let a := ⌊E/x⌋₊ + 1
  let b := ⌊E/y⌋₊ + 1
  have bound : S.card ≤ a * X.card + b * Y.card := by
    by_contra! h
    have xy : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y := by
      intro e he'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he'
      exact ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
    have cyc := rpd_image_noCyc (by omega : 2 ≤ r) hc hR hf
    obtain ⟨u,v⟩ := unbalanced_moore (by omega : 1 ≤ r) xy (by
      intro k hk kl i j hi hj hmem
      exact cyc k hk kl i j hi hj fun l =>
        ⟨image_mono _ hb (hmem l).1, image_mono _ hb (hmem l).2⟩) h
    have uv := Nat.mul_le_mul u v
    rw [mul_comm b a, mul_mul_mul_comm, ← mul_pow a b, ← pow_add, ← pow_add,
      show r/2 + r/2 + r%2 = r by omega] at uv
    have uv' : (a*b)^r ≤ X.card * Y.card := by split at uv <;> nlinarith
    have ax : E < (a:ℝ)*x := (div_lt_iff₀ hx).mp (by unfold a; push_cast; exact Nat.lt_floor_add_one _)
    have by' : E < (b:ℝ)*y := (div_lt_iff₀ hy).mp (by unfold b; push_cast; exact Nat.lt_floor_add_one _)
    have z := mul_lt_mul ax by'.le he (he.trans ax).le
    rw [mul_mul_mul_comm] at z
    have eq : E * E = (x*y) ^ (1/(r:ℝ)) * (x*y) := by
      unfold E H2Transfer.alpha
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add_one (by positivity)]
      congr 1
      have : (r:ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [eq] at z
    have l := pow_lt_pow_left₀ (lt_of_mul_lt_mul_right z (by positivity)) (by positivity) (show r ≠ 0 by omega)
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at l
    exact l.not_ge (by unfold x y; exact_mod_cast uv')
  rw [sc] at bound
  have br : (B.card:ℝ) ≤ (a:ℝ)*x + (b:ℝ)*y := by unfold x y; exact_mod_cast bound
  have ax := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity : 0 ≤ E/x))
  have by' := (le_div_iff₀ hy).mp (Nat.floor_le (by positivity : 0 ≤ E/y))
  change (B.card:ℝ) ≤ 2*E+x+y
  unfold a b at br
  push_cast at br
  linarith

lemma countX (B : Finset ℕ) (f : ℕ → ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) (M : ℝ) (hm : 0 ≤ M)
    (spec : ∀ a ∈ B, ∃ p ∈ P, ∃ t : ℕ, 0 < t ∧ a / f a = p^2*t ∧ (t:ℝ) ≤ w p * M) :
    ((B.image (fun a => a / f a)).card:ℝ) ≤ (∑ p ∈ P, w p) * M := by
  let F := fun p => (Icc 1 ⌊w p * M⌋₊).image (fun t => p^2*t)
  have sub : B.image (fun a => a / f a) ⊆ P.biUnion F := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,t,ht,e,l⟩ := spec a ha
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨t,mem_Icc.mpr ⟨ht,Nat.le_floor l⟩,e.symm⟩⟩
  apply le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le))
  rw [Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro p _
  have h : (F p).card ≤ ⌊w p * M⌋₊ := card_image_le.trans (by simp)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (mul_nonneg (hw p) hm))

lemma weights {n p t q s d u : ℝ} (hp : 1 ≤ p) (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hs : 1 ≤ 2*s) (hs' : s ≤ 1) (hd : 0 < d)
    (h : p^2*t*q ≤ n) (big : (n/p^2)^s < q) (lo : n^s*u/2 < q) (hi : q ≤ n^s*u) :
    t ≤ 1 / p^(2*s-2*d) * (n^s * u^d) ∧
    t ≤ 1 / p^(2*s-2*d) * (2*n*u^d / (n^s*u)) := by
  have pp : 0 < p := by linarith
  have tp : 0 < t := by linarith
  have qp : 0 < q := by linarith
  have np : 0 < n := lt_of_lt_of_le (by positivity) h
  have sp : 0 < s := by linarith
  have prod : t*q ≤ n/p^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have one : 1 ≤ n/p^2 := (one_le_mul_of_one_le_of_one_le ht hq).trans prod
  have ts : t ≤ (n/p^2)^s := by
    apply le_of_mul_le_mul_right _ qp
    refine prod.trans ?_
    calc
      _ = (n/p^2)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (n/p^2)^(s+s) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
      _ ≤ _ := by rw [Real.rpow_add (by positivity)]; gcongr
  rw [Real.div_rpow np.le (by positivity), ← Real.rpow_two, ← Real.rpow_mul pp.le] at ts big
  have ps : p^(2*s) ≤ p^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have du : 1 / p^(2*d) ≤ u^d := by
    have h1 : 1 / p^2 ≤ u := by
      apply le_of_mul_le_mul_left _ (show 0 < n^s by positivity)
      rw [← mul_div_assoc, mul_one]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) ps).trans (big.le.trans hi)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hd.le
    rwa [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, ← Real.rpow_two,
      ← Real.rpow_mul pp.le] at h2
  have up : 0 < u := pos_of_mul_pos_right (qp.trans_le hi) (by positivity)
  have w : 1 / p^(2*s) ≤ 1 / p^(2*s-2*d) * u^d := by
    rw [Real.rpow_sub pp]
    apply le_trans _ (mul_le_mul_of_nonneg_left du (by positivity : 0 ≤ 1 / (p^(2*s) / p^(2*d))))
    exact le_of_eq (by field_simp)
  constructor
  · apply ts.trans
    rw [mul_left_comm, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left w (by positivity)
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (n/p^2)*2 := by nlinarith [mul_lt_mul_of_pos_left lo tp]
      _ = 2*n*(1/p^2) := by ring
      _ ≤ 2*n*(1/p^(2*s)) := by gcongr
      _ ≤ 2*n*(1/p^(2*s-2*d)*u^d) := by gcongr
      _ = _ := by ring

lemma combine (A : Finset ℕ) (f : ℕ → ℕ) (M K e : ℝ)
    (hm : 0 < M) (hk : 0 < K) (he : 0 < e)
    (hf : ∀ a ∈ A, 0 < f a ∧ (f a:ℝ) ≤ M)
    (band : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ B : Finset ℕ, B ⊆ A → B.Nonempty →
      (∀ a ∈ B, M*u/2 < (f a:ℝ) ∧ (f a:ℝ) ≤ M*u) →
      (B.card:ℝ) ≤ K*M*u^e) :
    (A.card:ℝ) ≤ K / (1 - (1/2:ℝ)^e) * M := by
  classical
  have h1 : (1/2:ℝ)^e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  let C := K / (1 - (1/2:ℝ)^e)
  have cp : 0 < C := div_pos hk (by linarith)
  suffices aux : ∀ n : ℕ, ∀ u : ℝ, 0 < u → u ≤ 1 → M*u < n →
      ∀ B : Finset ℕ, B ⊆ A → (∀ a ∈ B, (f a:ℝ) ≤ M*u) →
      (B.card:ℝ) ≤ C*M*u^e by
    obtain ⟨n,hn⟩ := exists_nat_gt M
    simpa [C] using aux n 1 one_pos le_rfl (by simpa) A Subset.rfl (fun a ha => by simpa using (hf a ha).2)
  intro n
  induction n with
  | zero =>
    intro u hu _ h
    norm_num at h
    exact absurd h (by positivity : 0 ≤ M*u).not_gt
  | succ n ih =>
    intro u hu h1u hn B hb top
    push_cast at hn
    by_cases small : M*u < 1
    · have emp : B = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        (show (1:ℝ) ≤ f a by exact_mod_cast (hf a (hb ha)).1).not_gt ((top a ha).trans_lt small)
      rw [emp, card_empty, Nat.cast_zero]
      positivity
    have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.one_le_iff_ne_zero.mpr (by
      intro hz; subst n; norm_num at hn; linarith))
    let T := B.filter fun a => M*u/2 < (f a:ℝ)
    have th : (T.card:ℝ) ≤ K*M*u^e := by
      rcases T.eq_empty_or_nonempty with h|h
      · rw [h, card_empty, Nat.cast_zero]; positivity
      exact band u hu h1u T ((filter_subset _ _).trans hb) h fun a ha =>
        ⟨(mem_filter.mp ha).2, top a (mem_filter.mp ha).1⟩
    have rest := ih (u*(1/2)) (by positivity) (by linarith) (by nlinarith) (B \ T)
      (sdiff_subset.trans hb) (by
        intro a ha
        obtain ⟨h,h'⟩ := mem_sdiff.mp ha
        have l := le_of_not_gt (fun l => h' (mem_filter.mpr ⟨h,l⟩))
        linarith)
    rw [Real.mul_rpow hu.le (by norm_num)] at rest
    have eq : C * (1 - (1/2:ℝ)^e) = K := div_mul_cancel₀ _ (by linarith)
    have cards : ((B \ T).card:ℝ) + T.card = B.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show T ⊆ B from filter_subset _ _)
    linarith [congrArg (fun x : ℝ => x*M*u^e) eq]

end SquareBands
open SquareBands

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1.H3 := by
  classical
  intro r hr i
  let s := H2Transfer.alpha r
  have rp : (0:ℝ) < r := by positivity
  have hs : 1 < 2*s := by
    unfold s H2Transfer.alpha
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  have sl : s ≤ 1 := by
    unfold s H2Transfer.alpha
    rw [div_le_iff₀ (by positivity)]
    linarith [show (4:ℝ) ≤ r by exact_mod_cast hr]
  have sp : 0 < s := by linarith
  let d := (2*s-1)/4
  have dp : 0 < d := by unfold d; linarith
  have dl : d ≤ 1 := by unfold d; linarith
  let e := d*s
  have ep : 0 < e := by unfold e; positivity
  have ed : e ≤ d := mul_le_of_le_one_right dp.le sl
  let w : ℕ → ℝ := fun p => 1 / (p:ℝ)^(2*s-2*d)
  have hw : ∀ p, 0 ≤ w p := by intro p; unfold w; positivity
  have summ : Summable w := Real.summable_one_div_nat_rpow.mpr (by unfold d; linarith)
  let D := (∑' p, w p) + 1
  have Dp : 0 < D := add_pos_of_nonneg_of_pos (tsum_nonneg hw) one_pos
  let K := 2*(2*D)^s + D + 1
  have kp : 0 < K := by unfold K; positivity
  let C := K / (1 - (1/2:ℝ)^e)
  have cp : 0 < C := div_pos kp (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ep))
  refine ⟨C + 2*r, by positivity, ?_⟩
  intro N A sub hR spec
  rcases A.eq_empty_or_nonempty with emp|ne
  · rw [emp, card_empty, Nat.cast_zero]; positivity
  obtain ⟨z,hz⟩ := ne
  have np : 1 ≤ N := (mem_Icc.mp (sub hz)).1.trans (mem_Icc.mp (sub hz)).2
  let M := (N:ℝ)^s
  have m1 : 1 ≤ M := Real.one_le_rpow (by exact_mod_cast np) sp.le
  have mp : 0 < M := by linarith
  change (A.card:ℝ) ≤ (C+2*r)*M
  by_cases hc : 2*r ≤ A.card
  swap
  · have h : (A.card:ℝ) < 2*r := by exact_mod_cast (Nat.lt_of_not_ge hc)
    nlinarith
  have witness : ∀ a ∈ A, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ M ∧ q ∣ a ∧
      ∃ p ∈ Icc 1 N, ∃ t : ℕ, 0 < t ∧ a = p^2*t*q ∧ ((N:ℝ)/(p:ℝ)^2)^s < q := by
    intro a ha
    obtain ⟨res,⟨p,hp,m,eq⟩,all⟩ := spec a ha
    obtain ⟨_,q,hq,⟨t,et⟩,big⟩ := all p m hp eq
    have ae : a = p^2*t*q := by rw [eq,et]; ring
    have qa : q ∣ a := ae.symm ▸ dvd_mul_left _ _
    have bounds := mem_Icc.mp (sub ha)
    have tp : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at ae; omega
    have pn : p ≤ N := (Nat.le_of_dvd bounds.1 (show p ∣ a by rw [eq,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans bounds.2
    exact ⟨q,hq.pos,res.2.1 q hq qa,qa,p,mem_Icc.mpr ⟨hp.pos,pn⟩,t,tp,ae,big⟩
  choose! f hf using witness
  apply le_trans _ (mul_le_mul_of_nonneg_right (show C ≤ C+2*r by linarith) mp.le)
  apply combine A f M K e mp kp ep (fun a ha => ⟨(hf a ha).1,(hf a ha).2.1⟩)
  intro u up ul B hb bn band
  let X := B.image (fun a => a / f a)
  let Y := B.image f
  have g := graph hr hR hc f (fun a ha => (hf a ha).2.2.1) B hb bn
  have y : (Y.card:ℝ) ≤ M*u := by
    have ys : Y ⊆ Icc 1 ⌊M*u⌋₊ := by
      intro q hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
      exact mem_Icc.mpr ⟨(hf a (hb ha)).1,Nat.le_floor (band a ha).2⟩
    exact (Nat.cast_le.mpr ((card_le_card ys).trans (by simp : (Icc 1 ⌊M*u⌋₊).card ≤ ⌊M*u⌋₊))).trans (Nat.floor_le (by positivity))
  have dataB : ∀ a ∈ B, ∃ p ∈ Icc 1 N, ∃ t : ℕ, 0 < t ∧ a / f a = p^2*t ∧
      (t:ℝ) ≤ w p * (M*u^d) ∧ (t:ℝ) ≤ w p * (2*N*u^d/(M*u)) := by
    intro a ha
    obtain ⟨fq,_,_,p,hp,t,tp,ae,big⟩ := hf a (hb ha)
    have bound : p^2*t*f a ≤ N := ae ▸ (mem_Icc.mp (sub (hb ha))).2
    refine ⟨p,hp,t,tp,by exact (Nat.div_eq_of_eq_mul_left fq ae),?_⟩
    exact weights (by exact_mod_cast (mem_Icc.mp hp).1) (by exact_mod_cast tp)
      (by exact_mod_cast fq) hs.le sl dp (by exact_mod_cast bound) big (band a ha).1 (band a ha).2
  have sw : (∑ p ∈ Icc 1 N, w p) ≤ D :=
    (summ.sum_le_tsum _ (fun p _ => hw p)).trans (by unfold D; linarith)
  have x : (X.card:ℝ) ≤ D*(M*u^d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right sw (by positivity))
    apply countX B f _ w hw _ (by positivity)
    intro a ha
    obtain ⟨p,hp,t,ht,eq,l,_⟩ := dataB a ha
    exact ⟨p,hp,t,ht,eq,l⟩
  have xy : (X.card:ℝ)*Y.card ≤ (2*D)*N*u^d := by
    apply le_trans (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg X.card))
    rw [← le_div_iff₀ (by positivity), show 2*D*N*u^d/(M*u) = D*(2*N*u^d/(M*u)) by ring]
    apply le_trans _ (mul_le_mul_of_nonneg_right sw (by positivity))
    apply countX B f _ w hw _ (by positivity)
    intro a ha
    obtain ⟨p,hp,t,ht,eq,_,l⟩ := dataB a ha
    exact ⟨p,hp,t,ht,eq,l⟩
  have power := Real.rpow_le_rpow (by positivity) xy sp.le
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*D*N) (by positivity), Real.mul_rpow (by positivity : 0 ≤ 2*D) (by positivity),
    ← Real.rpow_mul up.le] at power
  have ud := Real.rpow_le_rpow_of_exponent_ge up ul ed
  have ue : u ≤ u^e := by
    simpa using Real.rpow_le_rpow_of_exponent_ge up ul (ed.trans dl)
  apply g.trans
  change 2*((X.card:ℝ)*Y.card)^s + X.card + Y.card ≤ K*M*u^e
  calc
    _ ≤ 2*((2*D)^s*M*u^e) + D*(M*u^e) + M*u^e := by
      have xx := x.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ud mp.le) Dp.le)
      have yy := y.trans (mul_le_mul_of_nonneg_left ue mp.le)
      change ((X.card:ℝ)*Y.card)^s ≤ (2*D)^s*M*u^e at power
      linarith
    _ = _ := by unfold K; ring

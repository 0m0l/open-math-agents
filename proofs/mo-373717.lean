import OMAStatements.S_mo_373717
open Set Filter Topology Function
open OMA.S_mo_373717

private theorem translate_iter (F : ℝ → ℝ) (h : ∀ x, F (x+1) = F x+1)
    (n : ℕ) (k : ℤ) (x : ℝ) : F^[n] (x+k) = F^[n] x+k := by
  have hh : ∀ (j : ℕ) (v : ℝ), F (v+j) = F v+j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro v; push_cast; rw [←add_assoc, h, ih]; ring
  have hc : Function.Commute F (fun v : ℝ => v+k) := by
    intro v
    change F (v+k) = F v+k
    cases k with
    | ofNat j => exact hh j v
    | negSucc j =>
      have h' := hh (j+1) (v-(j+1))
      push_cast at h' ⊢
      rw [sub_add_cancel] at h'
      convert (eq_sub_of_add_eq h'.symm) using 2 <;> ring
  exact hc.iterate_left n x

private theorem multi_cover (G : ℝ → ℝ) (J : Set ℝ) (d : ℤ)
    (h : ∀ q ∈ J, ∃ p ∈ J, G p = q+d)
    (ht : ∀ (s : ℤ) (x : ℝ), G (x+s) = G x+s) :
    ∀ (n : ℕ) (q : ℝ), q ∈ J → ∃ p ∈ J, G^[n] p = q+(n:ℝ)*d := by
  intro n
  induction n with
  | zero => intro q hq; exact ⟨q,hq,by simp⟩
  | succ n ih =>
    intro q hq
    obtain ⟨v,hv,hv'⟩ := h q hq
    obtain ⟨p,hp,hp'⟩ := ih v hv
    refine ⟨p,hp,?_⟩
    rw [iterate_succ_apply',hp',show (n:ℝ)*(d:ℝ) = ((n*d:ℤ):ℝ) by push_cast; rfl,ht,hv']
    push_cast
    ring

private theorem divergence_orbit (G : ℝ → ℝ) (hG : Continuous G) (a b : ℝ) (hab : a ≤ b)
    (k : ℤ) (ht : ∀ (n : ℕ) (s : ℤ) (x : ℝ), G^[n] (x+s) = G^[n] x+s)
    (hc : ∀ d ∈ ({k,k+1} : Set ℤ), ∀ q ∈ Icc a b, ∃ p ∈ Icc a b, G p = q+d) :
    ∃ z : ℝ, ∀ j : ℕ, let t : ℕ := 3^j
      (t:ℝ)-2*(b-a) ≤ G^[3*t] z - 2*G^[2*t] z + G^[t] z := by
  let J := Icc a b
  let t (j : ℕ) : ℕ := 3^j
  let s : ℕ → ℤ := Nat.rec k (fun j r => r + t j*k + t j*(k+1))
  let D (j : ℕ) (z : ℝ) := G^[3*t j] z - 2*G^[2*t j] z + G^[t j] z
  let E : ℕ → Set ℝ := Nat.rec J (fun j e => e ∩ {z | (t j:ℝ)-2*(b-a) ≤ D j z})
  have hclosed (j : ℕ) : IsClosed (E j) := by
    induction j with
    | zero => exact isClosed_Icc
    | succ j ih =>
      apply ih.inter
      apply isClosed_le continuous_const
      exact ((hG.iterate _).sub (continuous_const.mul (hG.iterate _))).add (hG.iterate _)
  have hm (d : ℤ) (hd : d ∈ ({k,k+1} : Set ℤ)) :=
    multi_cover G J d (hc d hd) (ht 1)
  have honto (j : ℕ) : ∀ q ∈ J, ∃ p ∈ E j, G^[t j] p = q+Int.cast (R := ℝ) (s j) := by
    induction j with
    | zero => exact hc k (by simp)
    | succ j ih =>
      intro q hq
      obtain ⟨v,hv,hv'⟩ := hm (k+1) (by simp) (t j) q hq
      obtain ⟨u,hu,hu'⟩ := hm k (by simp) (t j) v hv
      obtain ⟨p,hp,hp'⟩ := ih u hu
      have h2 : G^[2*t j] p = v+(s j + (t j:ℤ)*k : ℤ) := by
        rw [show 2*t j=t j+t j by omega,iterate_add_apply,hp',ht,hu']
        push_cast
        ring
      have h3 : G^[3*t j] p = q+Int.cast (R := ℝ) (s (j+1)) := by
        rw [show 3*t j=t j+2*t j by omega,iterate_add_apply,h2,ht,hv']
        change _ = q + ((s j + (t j:ℤ)*k + (t j:ℤ)*(k+1) : ℤ):ℝ)
        push_cast
        ring
      refine ⟨p,⟨hp,?_⟩,?_⟩
      · change (t j : ℝ)-2*(b-a) ≤ D j p
        dsimp only [D]
        rw [h2,h3,hp']
        change _ ≤ q + ((s j + (t j:ℤ)*k + (t j:ℤ)*(k+1) : ℤ):ℝ) - _ + _
        push_cast
        linarith [hu.1, hv.2, hq.1]
      · simpa only [t,pow_succ,mul_comm] using h3
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
    (fun j => inter_subset_left) (fun j => ((honto j a (left_mem_Icc.mpr hab)).imp fun p hp => hp.1))
    isCompact_Icc hclosed
  exact ⟨z,fun j => ((mem_iInter.mp hz (j+1)) : z ∈ E (j+1)).2⟩
private theorem wide_iterate (F : ℝ → ℝ) (r : ℝ → ℝ)
    (hr : ∀ x, Tendsto (displacement F x) atTop (𝓝 (r x))) {x y : ℝ} (hxy : r x < r y)
    (B : ℝ) : ∃ N : ℕ, 0 < N ∧ B < F^[N] y - F^[N] x := by
  let δ := (r y-r x)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h₁ : ∀ᶠ n in atTop, δ < displacement F y n - displacement F x n :=
    ((hr y).sub (hr x)).eventually (Ioi_mem_nhds (show δ < r y-r x by dsimp [δ]; linarith))
  have h₂ : ∀ᶠ n : ℕ in atTop, (B+x-y)/δ < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N,hN,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℕ)).and (h₁.and h₂)).exists
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  unfold displacement at h₁
  rw [←sub_div,lt_div_iff₀ hp] at h₁
  have h₃ := (div_lt_iff₀ hδ).mp h₂
  exact ⟨N,hN,by linarith only [h₁,h₃]⟩

private theorem no_limit (F : ℝ → ℝ) (z a b : ℝ) (N : ℕ) (hN : 0 < N)
    (h : ∀ j : ℕ, let t : ℕ := 3^j
      (t:ℝ)-2*(b-a) ≤ (F^[N])^[3*t] z - 2*(F^[N])^[2*t] z + (F^[N])^[t] z)
    (v : ℝ) (hv : Tendsto (displacement F z) atTop (𝓝 v)) : False := by
  let t (j : ℕ) : ℕ := 3^j
  have ht : Tendsto t atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3:ℕ))
  have hsub (c : ℕ) (hc : 0 < c) :
      Tendsto (fun j => displacement F z (N*(c*t j))) atTop (𝓝 v) := by
    apply hv.comp
    exact (ht.const_mul_atTop' hc).const_mul_atTop' hN
  have H := (((hsub 3 (by decide)).const_mul (3*(N:ℝ))).sub
    ((hsub 2 (by decide)).const_mul (4*(N:ℝ)))).add ((hsub 1 (by decide)).const_mul (N:ℝ))
  have hlim : 3*(N:ℝ)*v-4*N*v+N*v = 0 := by ring
  rw [hlim] at H
  have hsmall := H.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hbig : ∀ᶠ j in atTop, 4*(b-a) < (t j:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_gt_atTop _)
  obtain ⟨j,hj,hb⟩ := (hsmall.and hbig).exists
  have hpos : 0 < t j := by dsimp [t]; positivity
  have hp : (0:ℝ) < t j := by exact_mod_cast hpos
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  change 3*(N:ℝ)*displacement F z (N*(3*t j)) - 4*N*displacement F z (N*(2*t j)) +
    N*displacement F z (N*(1*t j)) < 1/2 at hj
  simp only [displacement,one_mul,Nat.cast_mul,Nat.cast_ofNat,iterate_mul F N] at hj
  have H' := h j
  change (t j:ℝ)-2*(b-a) ≤ (F^[N])^[3*t j] z - 2*(F^[N])^[2*t j] z + (F^[N])^[t j] z at H'
  have he (c : ℝ) (hc : 0 < c) (w : ℝ) :
      (c*N)*(w/(N*(c*t j))) = w/(t j) := by field_simp
  have h2 (w : ℝ) : (4*N)*(w/((N:ℝ)*(2*t j))) = 2*(w/(t j)) := by field_simp; ring
  have h1 (w : ℝ) : (N:ℝ)*(w/(N*t j)) = w/(t j) := by field_simp
  rw [he 3 (by norm_num),h2,h1] at hj
  rw [←mul_div_assoc,←sub_div,←add_div,div_lt_iff₀ hp] at hj
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_373717.main := by
  classical
  intro f F hF _ hdeg ⟨A,B,hAB,hrot⟩
  by_contra hall
  push Not at hall
  choose r hr using hall
  have heq : (fun x => limsup (displacement F x) atTop) = r := funext fun x => (hr x).limsup_eq
  rw [heq] at hrot
  have hdiff : ∃ x y, r x < r y := by
    by_contra h
    push Not at h
    have hc : r = fun _ => r 0 := funext fun x => le_antisymm (h 0 x) (h x 0)
    rw [hc,range_const,closure_singleton] at hrot
    have ha := left_mem_Icc.mpr hAB.le
    have hb := right_mem_Icc.mpr hAB.le
    rw [←hrot] at ha hb
    exact hAB.ne ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)
  obtain ⟨x,y,hxy⟩ := hdiff
  let a := min x y
  let b := max x y
  have hx : x ∈ Icc a b := ⟨min_le_left ..,le_max_left ..⟩
  have hy : y ∈ Icc a b := ⟨min_le_right ..,le_max_right ..⟩
  obtain ⟨N,hN,hgap⟩ := wide_iterate F r hr hxy (b-a+2)
  let G := F^[N]
  let k : ℤ := ⌈G x-a⌉
  have hc : ∀ d ∈ ({k,k+1} : Set ℤ), ∀ q ∈ Icc a b, ∃ p ∈ Icc a b, G p = q+d := by
    intro d hd q hq
    apply isPreconnected_Icc.intermediate_value hx hy (hF.iterate N).continuousOn
    have hkl : G x-a ≤ (k:ℝ) := Int.le_ceil _
    have hku : (k:ℝ) < G x-a+1 := Int.ceil_lt_add_one _
    change b-a+2 < G y-G x at hgap
    simp only [mem_insert_iff,mem_singleton_iff] at hd
    rcases hd with rfl|rfl <;> constructor <;> push_cast <;> linarith [hq.1,hq.2]
  have ht (n : ℕ) (s : ℤ) (p : ℝ) : G^[n] (p+s) = G^[n] p+s := by
    simpa only [G,←iterate_mul] using translate_iter F hdeg (N*n) s p
  obtain ⟨z,hz⟩ := divergence_orbit G (hF.iterate N) a b (hx.1.trans hx.2) k ht hc
  exact no_limit F z a b N hN hz (r z) (hr z)

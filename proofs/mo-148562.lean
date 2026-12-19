import OMAStatements.S_mo_148562

open OMA.S_mo_148562
open scoped BigOperators

namespace OMA.P_mo_148562

noncomputable def coeff {l : ℕ} (n : Fin (l+1) → ℕ) (a : Fin (l+1) → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else ∑ j, if k = n j then a j else 0

def freq (p k : ℕ) : ℕ := if k = 0 then p else k

noncomputable def ev (p D : ℕ) (c : ℕ → ℝ) (r x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (D+1), c k * r^k * Real.sin ((freq p k : ℝ)*x)

noncomputable def rev (p D : ℕ) (c : ℕ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range (D+1), c k * z.1^(D-k) * Real.sin ((freq p k : ℝ)*z.2)

lemma revcont (p D : ℕ) (c : ℕ → ℝ) : Continuous (rev p D c) := by
  unfold rev
  fun_prop

lemma revzero (p D : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    rev p D c (0,x) = c D * Real.sin ((freq p D : ℝ)*x) := by
  unfold rev
  rw [Finset.sum_eq_single D]
  · simp
  · intro k hk hne
    have : 0 < D-k := by have := Finset.mem_range.mp hk; omega
    simp [zero_pow this.ne']
  · simp

lemma scale (p D : ℕ) (c : ℕ → ℝ) (t x : ℝ) (ht : t ≠ 0) :
    rev p D c (t,x) = t^D * ev p D c t⁻¹ x := by
  unfold rev ev
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ D := by have := Finset.mem_range.mp hk; omega
  simp only [inv_pow, pow_sub₀ t ht hle]
  ring

lemma embedding {l p D : ℕ} (n : Fin (l+1) → ℕ) (a : Fin (l+1) → ℝ)
    (hn : ∀ j, 0 < n j) (hD : ∀ j, n j ≤ D) (r x : ℝ) :
    ev p D (coeff n a) r x = trig p n a r x := by
  unfold ev coeff trig
  have he (k : ℕ) : (if k = 0 then 1 else ∑ j, if k = n j then a j else 0) =
      (if k = 0 then 1 else 0) + ∑ j, if k = n j then a j else 0 := by
    split <;> simp_all [Ne.symm (hn _).ne']
  simp_rw [he, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (D+1))]
  simp_rw [ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq']
  simp [freq, hn, hD, Nat.lt_succ_iff, (show ∀ j, n j ≠ 0 from fun j => (hn j).ne')]
  
lemma nonnegcoeff {l : ℕ} (n : Fin (l+1) → ℕ) (a : Fin (l+1) → ℝ)
    (ha : ∀ j, 0 ≤ a j) (k : ℕ) : 0 ≤ coeff n a k := by
  unfold coeff
  split
  · norm_num
  · exact Finset.sum_nonneg fun j _ => by split <;> simp_all

lemma poscoeff {l : ℕ} (n : Fin (l+1) → ℕ) (a : Fin (l+1) → ℝ)
    (ha : ∀ j, 0 ≤ a j) (j : Fin (l+1)) (hj : 0 < a j) :
    0 < coeff n a (n j) := by
  unfold coeff
  split
  · norm_num
  · exact lt_of_lt_of_le (show 0 < (if n j = n j then a j else 0) by simpa)
      (Finset.single_le_sum (f := fun i => if n j = n i then a i else 0) (fun i _ => by split <;> simp_all) (Finset.mem_univ j))

lemma evadd (p D : ℕ) (a b : ℕ → ℝ) (r x : ℝ) :
    ev p D (fun k => a k + b k) r x = ev p D a r x + ev p D b r x := by
  simp [ev, add_mul, Finset.sum_add_distrib]

lemma evdiff (p D : ℕ) (a b : ℕ → ℝ) (r x u v : ℝ) :
    ev p D (fun k => u*a k - v*b k) r x = u * ev p D a r x - v * ev p D b r x := by
  simp [ev, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

lemma restrict_ev (p D K : ℕ) (c : ℕ → ℝ) (hKD : K ≤ D)
    (hc : ∀ k, K < k → k ≤ D → c k = 0) (r x : ℝ) :
    ev p D c r x = ev p K c r x := by
  unfold ev
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_range] at *
    omega
  · intro k hk hk'
    simp only [Finset.mem_range] at *
    rw [hc k (by omega) (by omega)]
    simp

lemma nearzero (p D K : ℕ) (c h : ℕ → ℝ) (hp : 0 < p) (hpD : p < D)
    (hKD : K < D) (hc : 0 < c D) (hh : h K ≠ 0) :
    ∃ t > 0, ∃ x, rev p D c (t,x) = 0 ∧ rev p K h (t,x) ≠ 0 := by
  let y : ℝ := Real.pi / D
  have dpos : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hy : 0 < y := div_pos Real.pi_pos dpos
  have hDy : (D : ℝ)*y = Real.pi := by dsimp [y]; field_simp
  have hf : 0 < freq p K ∧ freq p K < D := by unfold freq; split <;> omega
  have hsin : 0 < Real.sin ((freq p K : ℝ)*y) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by exact_mod_cast hf.1) hy
    · rw [← hDy]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hf.2) hy
  have hnz : rev p K h (0,y) ≠ 0 := by rw [revzero]; exact mul_ne_zero hh hsin.ne'
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp (revcont p K h).continuousAt
    |rev p K h (0,y)| (abs_pos.mpr hnz)
  let e := min (δ/2) (y/2)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have heδ : e < δ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hey : e < y := lt_of_le_of_lt (min_le_right ..) (by linarith)
  have hleft : 0 < rev p D c (0,y-e) := by
    rw [revzero, freq, if_neg (show D ≠ 0 by omega)]
    apply mul_pos hc
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos dpos (by linarith)
    · nlinarith
  have hright : rev p D c (0,y+e) < 0 := by
    rw [revzero, freq, if_neg (show D ≠ 0 by omega)]
    apply mul_neg_of_pos_of_neg hc
    have hs : 0 < Real.sin ((D : ℝ)*e) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos dpos he) (by rw [← hDy]; exact mul_lt_mul_of_pos_left hey dpos)
    rw [mul_add, hDy, add_comm, Real.sin_add_pi]
    linarith
  obtain ⟨δ1,hδ1,hb1⟩ := Metric.continuousAt_iff.mp (revcont p D c).continuousAt _ hleft
  obtain ⟨δ2,hδ2,hb2⟩ := Metric.continuousAt_iff.mp (revcont p D c).continuousAt _ (neg_pos.mpr hright)
  let t := min (δ/2) (min (δ1/2) (δ2/2))
  have ht : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have htδ : t < δ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have ht1 : t < δ1 := lt_of_le_of_lt ((min_le_right ..).trans (min_le_left ..)) (by linarith)
  have ht2 : t < δ2 := lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..)) (by linarith)
  have hl := hb1 (show dist (t,y-e) (0,y-e) < δ1 by simpa [dist_prod_same_right, Real.dist_eq, abs_of_pos ht])
  have hr := hb2 (show dist (t,y+e) (0,y+e) < δ2 by simpa [dist_prod_same_right, Real.dist_eq, abs_of_pos ht])
  rw [Real.dist_eq, abs_lt] at hl hr
  have hcon : Continuous (fun x => rev p D c (t,x)) := (revcont p D c).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc' (show y-e ≤ y+e by linarith) hcon.continuousOn
    (show (0:ℝ) ∈ Set.Icc (rev p D c (t,y+e)) (rev p D c (t,y-e)) from ⟨by linarith [hr.2],by linarith [hl.1]⟩)
  refine ⟨t,ht,x,hx0,?_⟩
  intro hz
  have hdist : dist (t,x) (0,y) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_of_pos ht, htδ, true_and]
    rw [abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have := hball hdist
  rw [Real.dist_eq, hz, zero_sub, abs_neg] at this
  exact (lt_irrefl _ this)

end OMA.P_mo_148562

open OMA.P_mo_148562

theorem OMA.solution : type_of% @OMA.S_mo_148562.main := by
  classical
  intro l p n m a b hp hn hm hpn hpm ha hb hal hbl hdiff
  by_contra! h
  let D := max (n (Fin.last l)) (m (Fin.last l))
  let A := coeff n a
  let B := coeff m b
  have hnd (j : Fin (l+1)) : n j ≤ D := (hn.monotone (Fin.le_last j)).trans (le_max_left ..)
  have hmd (j : Fin (l+1)) : m j ≤ D := (hm.monotone (Fin.le_last j)).trans (le_max_right ..)
  have hpD : p < D := (hpn (Fin.last l)).trans_le (hnd (Fin.last l))
  have ea (r x : ℝ) := embedding (p := p) n a (fun j => by have := hpn j; omega) hnd r x
  have eb (r x : ℝ) := embedding (p := p) m b (fun j => by have := hpm j; omega) hmd r x
  let C := fun k => A k + B k
  let H := fun k => B D * A k - A D * B k
  have hc : 0 < C D := by
    have h1 := poscoeff n a ha (Fin.last l) hal
    have h2 := poscoeff m b hb (Fin.last l) hbl
    have h3 := nonnegcoeff n a ha D
    have h4 := nonnegcoeff m b hb D
    dsimp [D] at *
    rcases le_total (n (Fin.last l)) (m (Fin.last l)) with hnm | hmn
    · rw [max_eq_right hnm] at *
      exact add_pos_of_nonneg_of_pos h3 h2
    · rw [max_eq_left hmn] at *
      exact add_pos_of_pos_of_nonneg h1 h4
  have htop : H D = 0 := by dsimp [H]; ring
  let s := (Finset.range (D+1)).filter (fun k => H k ≠ 0)
  have hs : s.Nonempty := by
    by_contra! hz
    have hzero (k : ℕ) (hk : k ≤ D) : H k = 0 := by
      by_contra hh
      have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩
      simpa [hz] using hmem
    have heq : B D = A D := by
      have := hzero 0 (Nat.zero_le D)
      apply sub_eq_zero.mp
      simpa [H,A,B,coeff] using this
    have hpos : 0 < A D := by dsimp [C] at hc; linarith
    have heq' (k : ℕ) (hk : k ≤ D) : A k = B k := by
      have hh := hzero k hk
      dsimp [H] at hh
      rw [heq, ← mul_sub] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hpos.ne')
    obtain ⟨r,hr,x,hx⟩ := hdiff
    apply hx
    rw [← ea r x, ← eb r x]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show coeff n a k = coeff m b k from heq' k (by have := Finset.mem_range.mp hk; omega)]
  let K := s.max' hs
  have hk := Finset.mem_filter.mp (Finset.max'_mem s hs)
  have hKD : K < D := by
    have := Finset.mem_range.mp hk.1
    by_contra! hge
    have he : K = D := by omega
    have hK0 : H K = 0 := by rw [he, htop]
    exact hk.2 hK0
  have hz (k : ℕ) (hK : K < k) (hd : k ≤ D) : H k = 0 := by
    by_contra hh
    have := Finset.le_max' s k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩)
    omega
  obtain ⟨t,ht,x,hc0,hh0⟩ := nearzero p D K C H (by omega) hpD hKD hc hk.2
  rw [scale p D C t x ht.ne', evadd, ea, eb] at hc0
  have hsum := (mul_eq_zero.mp hc0).resolve_left (pow_ne_zero _ ht.ne')
  have hp' := h t⁻¹ (inv_pos.mpr ht) x
  have hza : trig p n a t⁻¹ x = 0 := by nlinarith
  have hzb : trig p m b t⁻¹ x = 0 := by linarith
  apply hh0
  rw [scale p K H t x ht.ne', ← restrict_ev p D K H hKD.le hz, evdiff, ea, eb, hza, hzb]
  ring

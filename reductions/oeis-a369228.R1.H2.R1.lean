import OMAReductions.R_oeis_a369228_R1

/-!
A finite Fourier criterion for exact ties of Big Omega.
H1 controls only the mean absolute deviation of one affine form.
H2 controls the total negative part of the real Fourier transform of
the difference vector. The modulus can vary with the sample size.
In particular no local limit theorem or simultaneous primes are assumed
in the Fourier argument itself. The two analytic estimates remain open here.
-/
namespace OMA.R_oeis_a369228_R1_H2_R1
open Finset

private lemma vanish {K M : ℕ} [NeZero M] (d : Fin K → ℤ)
    (bound : ∀ i, (d i).natAbs < M) (i : Fin K) (hi : d i ≠ 0) :
    (∑ w : Fin K → ZMod M, ZMod.stdAddChar (∑ j, w j * (d j : ZMod M))) = 0 := by
  let e : Fin K → ZMod M := fun j => if i = j then 1 else 0
  let f := fun w : Fin K → ZMod M => ZMod.stdAddChar (∑ j, w j * (d j : ZMod M))
  have ne : ZMod.stdAddChar (d i : ZMod M) ≠ 1 := by
    intro h
    have hz : (d i : ZMod M) = 0 := ZMod.injective_stdAddChar (by simpa using h)
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hi) (bound i))
      (by simpa using Int.natAbs_dvd_natAbs.mpr dvd)
  have he (w) : f (w+e) = f w * ZMod.stdAddChar (d i : ZMod M) := by
    simp [f,e,add_mul,sum_add_distrib,AddChar.map_add_eq_mul,ite_mul]
  have eq : (∑ w, f w) * ZMod.stdAddChar (d i : ZMod M) = ∑ w, f w := by
    rw [sum_mul]
    simp_rw [← he]
    exact Equiv.sum_comp (Equiv.addRight e) f
  by_contra hn
  exact ne (mul_left_cancel₀ hn (eq.trans (mul_one _).symm))

private lemma angle {K M : ℕ} [NeZero M] (d : Fin K → ℤ) (w : Fin K → ZMod M)
    (L : ℝ) (pos : 0 < L) (low : ∀ i, 4*Real.pi*L*(w i).val ≤ (M:ℝ)) :
    2*L*(1-(ZMod.stdAddChar (∑ i, w i * (d i : ZMod M))).re) ≤
      ∑ i, |(d i : ℝ)| := by
  let z : ℤ := ∑ i, ((w i).val : ℤ) * d i
  have ez : (z : ZMod M) = ∑ i, w i * (d i : ZMod M) := by simp [z]
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have re : (ZMod.stdAddChar (z : ZMod M)).re = Real.cos (2*Real.pi*z/M) := by
    rw [ZMod.stdAddChar_coe,show 2*(Real.pi:ℂ)*Complex.I*z/M =
      ((2*Real.pi*(z:ℝ)/M:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_ofReal_mul_I_re]
  rw [← ez,re]
  have h := Real.abs_cos_sub_cos_le 0 (2*Real.pi*z/M)
  rw [Real.cos_zero,zero_sub,abs_neg,abs_div,abs_mul,abs_of_pos hm,
    abs_of_pos (show 0 < 2*Real.pi by positivity)] at h
  apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity : 0 ≤ 2*L))
  rw [← mul_div_assoc,div_le_iff₀ hm]
  have hz : |(z:ℝ)| ≤ ∑ i, ((w i).val:ℝ)*|(d i:ℝ)| := by
    unfold z
    push_cast
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul, Nat.abs_cast, le_refl]
  calc
    _ ≤ 4*Real.pi*L*(∑ i, ((w i).val:ℝ)*|(d i:ℝ)|) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4*Real.pi*L))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [mul_sum,sum_mul]
      exact sum_le_sum fun i _ => by
        rw [← mul_assoc,mul_comm _ (M:ℝ)]
        exact mul_le_mul_of_nonneg_right (low i) (abs_nonneg _)

private lemma balance {K M N : ℕ} [NeZero M] (d : ℕ → Fin K → ℤ)
    (bound : ∀ t < N, ∀ i, (d t i).natAbs < M)
    (L : ℝ) (pos : 0 < L)
    (avg : (∑ t ∈ range N, ∑ i, |(d t i:ℝ)|) ≤ N*L)
    (tail :
      let S := univ.filter (fun w : Fin K → ZMod M => ∀ i, 4*Real.pi*L*(w i).val ≤ (M:ℝ))
      let F := fun w : Fin K → ZMod M =>
        ∑ t ∈ range N, (ZMod.stdAddChar (∑ i, w i * (d t i : ZMod M))).re
      (∑ w, max 0 (-F w)) < (S.card:ℝ)*N/2) :
    ∃ t < N, ∀ i, d t i = 0 := by
  let S := univ.filter (fun w : Fin K → ZMod M => ∀ i, 4*Real.pi*L*(w i).val ≤ (M:ℝ))
  let F := fun w : Fin K → ZMod M =>
    ∑ t ∈ range N, (ZMod.stdAddChar (∑ i, w i * (d t i : ZMod M))).re
  change (∑ w, max 0 (-F w)) < (S.card:ℝ)*N/2 at tail
  have major (w) (hw : w ∈ S) : (N:ℝ)/2 ≤ F w := by
    have h := (sum_le_sum (s := range N) fun t _ =>
      angle (d t) w L pos (mem_filter.mp hw).2).trans avg
    rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    apply le_of_mul_le_mul_left _ pos
    unfold F
    linarith
  by_contra! h
  have zero : ∑ w, F w = 0 := by
    unfold F
    rw [sum_comm]
    apply sum_eq_zero
    intro t ht
    obtain ⟨i,hi⟩ := h t (mem_range.mp ht)
    rw [← Complex.re_sum,vanish (d t) (bound t (mem_range.mp ht)) i hi,Complex.zero_re]
  have le : (S.card:ℝ)*N/2 ≤ ∑ w, (F w + max 0 (-F w)) := by
    calc
      _ = ∑ _w ∈ S, (N:ℝ)/2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ w ∈ S, (F w + max 0 (-F w)) :=
        sum_le_sum fun w hw => (major w hw).trans (le_add_of_nonneg_right (le_max_left ..))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun w _ _ =>
        by linarith [le_max_right (0:ℝ) (-F w)]
  rw [sum_add_distrib,zero,zero_add] at le
  exact (not_lt_of_ge le) tail

def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∑ t ∈ range N, |((a*t+b).primeFactorsList.length:ℝ) - Real.log (Real.log N)|) ≤
      N * (2 * (1 + Real.sqrt (Real.log (Real.log N))))

def H2 : Prop := ∀ K : ℕ, 15 ≤ K → ∀ A B : ℕ → ℕ,
  (∀ i ∈ Icc 1 K, 0 < A i ∧ 0 < B i) →
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ∈ Icc 1 K, ¬ p ∣ A i*t+B i) →
  ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ M : ℕ, ∃ _inst : NeZero M,
    let d := fun (t : ℕ) (i : Fin K) =>
      (((A (i.val+1)*t + B (i.val+1)).primeFactorsList.length:ℤ) -
        (A 1*t + B 1).primeFactorsList.length)
    let L := 4*(K:ℝ)*(1 + Real.sqrt (Real.log (Real.log N)))
    let S := univ.filter (fun w : Fin K → ZMod M => ∀ i, 4*Real.pi*L*(w i).val ≤ (M:ℝ))
    let F := fun w : Fin K → ZMod M =>
      ∑ t ∈ range N, (ZMod.stdAddChar (∑ i, w i * (d t i : ZMod M))).re
    (∀ t < N, ∀ i, (d t i).natAbs < M) ∧ (∑ w, max 0 (-F w)) < (S.card:ℝ)*N/2

theorem main : H1 → H2 → OMA.R_oeis_a369228_R1.H2 := by
  intro mean fourier K hK A B pos avoid
  have threshold (i : ℕ) (hi : i ∈ Icc 1 K) := mean (A i) (B i) (pos i hi).1 (pos i hi).2
    (by
      apply Nat.coprime_of_dvd'
      intro p hp ha hb
      obtain ⟨t,ht⟩ := avoid p hp
      exact (ht i hi (dvd_add (dvd_mul_of_dvd_left ha _) hb)).elim)
  choose! R hR using threshold
  obtain ⟨N,hN,M,inst,h⟩ := fourier K hK A B pos avoid ((Icc 1 K).sup R)
  let _ : NeZero M := inst
  let d := fun (t : ℕ) (i : Fin K) =>
    (((A (i.val+1)*t + B (i.val+1)).primeFactorsList.length:ℤ) -
      (A 1*t + B 1).primeFactorsList.length)
  let L := 4*(K:ℝ)*(1 + Real.sqrt (Real.log (Real.log N)))
  have one : 1 ∈ Icc 1 K := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have avg : (∑ t ∈ range N, ∑ i, |(d t i:ℝ)|) ≤ N*L := by
    rw [sum_comm]
    let c := Real.log (Real.log N)
    have per (i : Fin K) : (∑ t ∈ range N, |(d t i:ℝ)|) ≤ N*(4*(1+Real.sqrt c)) := by
      have mem : i.val+1 ∈ Icc 1 K := mem_Icc.mpr ⟨by omega,by omega⟩
      have hi := hR _ mem N ((le_sup mem).trans hN)
      have hj := hR _ one N ((le_sup one).trans hN)
      let X (j t : ℕ) := ((A j*t+B j).primeFactorsList.length:ℝ)
      have ineq (t : ℕ) : |(d t i:ℝ)| ≤ |X (i.val+1) t - c| + |X 1 t - c| := by
        dsimp [d,X]
        push_cast
        rw [abs_sub_comm ((A 1*t+B 1).primeFactorsList.length:ℝ) c]
        exact abs_sub_le _ c _
      apply (sum_le_sum (s := range N) fun t _ => ineq t).trans
      rw [sum_add_distrib]
      dsimp [c,X]
      linarith
    apply (sum_le_sum fun i _ => per i).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold L c
    exact le_of_eq (by ring)
  obtain ⟨t,_,ht⟩ := balance d h.1 L (by unfold L; positivity) avg h.2
  refine ⟨t,(A 1*t+B 1).primeFactorsList.length,fun j hj => ?_⟩
  obtain ⟨lo,up⟩ := mem_Icc.mp hj
  have e := ht ⟨j-1,by omega⟩
  dsimp [d] at e
  rw [Nat.sub_add_cancel lo] at e
  exact_mod_cast sub_eq_zero.mp e

end OMA.R_oeis_a369228_R1_H2_R1

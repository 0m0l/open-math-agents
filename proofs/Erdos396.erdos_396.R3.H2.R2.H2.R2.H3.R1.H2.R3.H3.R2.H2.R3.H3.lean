import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3

/-!
## Simultaneous congruence and carry exceptions

For a fixed p and i the cofactor can occupy at most ((p+1)/2)^d
residue classes modulo p^d where d+1 = floor(log_p X / 2).
The condition Q ∣ n+1 saves a further factor Q by coprimality.

Sum over primes by comparing with the bit length of Y!, where Y is
the largest prime under consideration. Since Y^u ≤ X, the resulting
bound absorbs the factor u from the geometric estimate.

The residue counting adapts the method of DeskOneR39 in
proofs/Erdos396.erdos_396.R2.H2.R4.H2.R2.H1.lean.
-/

open Finset
open scoped Classical

private noncomputable def residues (p d : ℕ) : Finset ℕ :=
  (range (p^d)).filter fun y => ∀ j : ℕ, 1 ≤ j → j ≤ d → 2 * (y % p^j) < p^j

private lemma residue_count {p : ℕ} (hp : 0 < p) (d : ℕ) :
    (residues p d).card ≤ ((p+1)/2)^d := by
  induction d with
  | zero =>
    exact (card_filter_le _ _).trans (by simp)
  | succ d ih =>
    have sub : residues p (d+1) ⊆
        ((residues p d) ×ˢ range ((p+1)/2)).image (fun x => x.1 + p^d*x.2) := by
      intro y hy
      obtain ⟨hl,hr⟩ := mem_filter.mp hy
      have hylt := mem_range.mp hl
      refine mem_image.mpr ⟨(y%p^d,y/p^d),mem_product.mpr ⟨?_,?_⟩,Nat.mod_add_div y (p^d)⟩
      · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp d)),?_⟩
        intro j hj1 hj2
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj2)]
        exact hr j hj1 (by omega)
      · have ht := hr (d+1) (by omega) le_rfl
        rw [Nat.mod_eq_of_lt hylt,pow_succ] at ht
        have h : 2*(y/p^d) < p := by
          apply Nat.lt_of_mul_lt_mul_left (a := p^d)
          rw [mul_left_comm]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)) ht
        exact mem_range.mpr (by omega)
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_product, card_range, pow_succ]
    exact Nat.mul_le_mul_right _ ih

private noncomputable def exceptional (Q X p d i : ℕ) : Finset ℕ :=
  (Icc i X).filter fun n =>
    Q ∣ n+1 ∧ p ∣ n-i ∧ (n-i)/p % p^d ∈ residues p d

private lemma exception_count {Q X p d : ℕ} (hp : 0 < p) (cop : Q.Coprime p) (i : ℕ) :
    (exceptional Q X p d i).card ≤ ((p+1)/2)^d * (X/(Q*p^(d+1))+1) := by
  let D := Q*p^(d+1)
  have hc : (exceptional Q X p d i).card ≤
      ((residues p d) ×ˢ range (X/D+1)).card := by
    apply card_le_card_of_injOn (fun n => ((n-i)/p % p^d, n/D))
    · intro n hn
      obtain ⟨hl,_,_,hr⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨hr,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp hl).2))⟩
    · intro n hn m hm he
      obtain ⟨hl,hq,hp',_⟩ := mem_filter.mp hn
      obtain ⟨hl',hq',hp'',_⟩ := mem_filter.mp hm
      have h : (n-i)/p ≡ (m-i)/p [MOD p^d] := congrArg Prod.fst he
      have h1 := h.mul_left' p
      rw [Nat.mul_div_cancel' hp', Nat.mul_div_cancel' hp'', ← pow_succ'] at h1
      have h2 := h1.add_right i
      rw [Nat.sub_add_cancel (mem_Icc.mp hl).1, Nat.sub_add_cancel (mem_Icc.mp hl').1] at h2
      have h3 : n ≡ m [MOD Q] := Nat.ModEq.add_right_cancel' 1
        ((Nat.modEq_zero_iff_dvd.mpr hq).trans (Nat.modEq_zero_iff_dvd.mpr hq').symm)
      have hd : n % D = m % D :=
        (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right _)).mp ⟨h3,h2⟩
      have he' : n/D = m/D := congrArg Prod.snd he
      exact (Nat.div_add_mod n D).symm.trans (by rw [he',hd,Nat.div_add_mod])
  rw [card_product, card_range] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (residue_count hp d))

private lemma exception_bound {Q X p d : ℕ} (hp : 3 ≤ p) (hq : 0 < Q)
    (cop : Q.Coprime p) (hx : Q^2 ≤ X) (hd : p^(2*(d+1)) ≤ X) (i : ℕ) :
    ((exceptional Q X p d i).card : ℚ) * p ≤ (2/3:ℚ)^d * (2*(X:ℚ)/Q) := by
  have hp0 : 0 < p := by omega
  have hd0 : 0 < Q*p^(d+1) := by positivity
  have hD : Q*p^(d+1) ≤ X := by
    rcases le_total Q (p^(d+1)) with h|h
    · rw [mul_comm 2, pow_mul, pow_two] at hd
      exact (Nat.mul_le_mul_right _ h).trans hd
    · rw [pow_two] at hx
      exact (Nat.mul_le_mul_left _ h).trans hx
  let c := X / (Q*p^(d+1))
  have hc : c+1 ≤ 2*c := by
    have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le hd0).mpr (by rwa [one_mul])
    omega
  have hn : (exceptional Q X p d i).card * p * Q * 3^d ≤ 2^d * (2*X) := by
    calc
      _ ≤ ((p+1)/2)^d * (2*c) * p * Q * 3^d := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((exception_count hp0 cop i).trans
          (Nat.mul_le_mul_left _ hc))))
      _ = (((p+1)/2)*3)^d * (2*c) * p * Q := by rw [mul_pow]; ring
      _ ≤ (2*p)^d * (2*c) * p * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
      _ = 2^d * (2*(c*(Q*p^(d+1)))) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  have hq0 : 0 < (Q:ℚ) := by exact_mod_cast hq
  rw [div_pow, div_mul_div_comm, le_div_iff₀ (by positivity), mul_comm ((3:ℚ)^d),
    ← mul_assoc]
  exact_mod_cast hn
private lemma log_weight {p T : ℕ} (hp : p.Prime) (ht : 0 < T) :
    Nat.log 2 T + 1 ≤ 2 * (Nat.log p T + 1) * Nat.log 2 p := by
  have hp1 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide)
    (by simpa using hp.two_le)
  have h : T < 2 ^ ((Nat.log 2 p + 1) * (Nat.log p T + 1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hp.one_lt T).trans_le
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le _)
  have hlt := Nat.log_lt_of_lt_pow ht.ne' h
  calc
    _ ≤ (Nat.log 2 p + 1) * (Nat.log p T + 1) := hlt
    _ ≤ (2 * Nat.log 2 p) * (Nat.log p T + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private lemma factorial_charge {Y : ℕ} {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ Y) :
    ∑ p ∈ S, Y/p * Nat.log 2 p ≤ Y*(Nat.log 2 Y+1) := by
  have sub : S ⊆ Y.factorial.primeFactors := by
    intro p h
    obtain ⟨hp, ht'⟩ := hs p h
    exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_factorial.mpr ht', Nat.factorial_ne_zero _⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ S, p ^ Y.factorial.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p h
      have hp := (hs p h).1
      have hfac : Y / p ≤ Y.factorial.factorization p := by
        have hmul := (Nat.factorization_le_iff_dvd
          (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero Y)).mpr
          (Nat.factorial_dvd_factorial (Nat.mul_div_le Y p)) p
        rw [Nat.factorization_factorial_mul hp] at hmul
        omega
      rw [mul_comm (Y/p), pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne_zero) _).trans
        (Nat.pow_le_pow_right hp.pos hfac)
    _ ≤ ∏ p ∈ Y.factorial.primeFactors, p ^ Y.factorial.factorization p := by
      apply prod_le_prod_of_subset_of_one_le' sub
      intro p h _
      exact Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp h).1.pos
    _ = Y.factorial := (Nat.prod_primeFactors_pow_factorization
      (Nat.factorial_ne_zero Y)).symm
    _ ≤ Y ^ Y := Nat.factorial_le_pow Y
    _ ≤ (2 ^ (Nat.log 2 Y + 1)) ^ Y :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y).le _
    _ = _ := by rw [← pow_mul, mul_comm]

private lemma combine_logs {p X Y u : ℕ} (hp : p.Prime) (hle : p ≤ Y) (hx : Y^u ≤ X) :
    Y*(Nat.log 2 Y+1)*u ≤ 8*(Y/p*Nat.log 2 p)*(Nat.log p X+1)*p := by
  have hy : 2 ≤ Y := hp.two_le.trans hle
  have hy1 : 1 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by decide) (by simpa using hy)
  have hlo : Nat.log 2 Y * u ≤ Nat.log 2 X :=
    Nat.le_log_of_pow_le (by decide) (by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : Y ≠ 0)) _).trans hx)
  have hdiv : Y ≤ 2*(Y/p)*p := by
    have hh := Nat.lt_mul_div_succ Y hp.pos
    have h1 : 1 ≤ Y/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [one_mul])
    rw [mul_comm _ p]
    exact hh.le.trans (Nat.mul_le_mul_left _ (by omega))
  have hl : (Nat.log 2 Y+1)*u ≤ 4*(Nat.log p X+1)*Nat.log 2 p := by
    have ha := Nat.mul_le_mul_right u (show Nat.log 2 Y + 1 ≤ 2*Nat.log 2 Y by omega)
    rw [mul_assoc 2] at ha
    have hw := log_weight hp ((pow_pos (by omega : 0 < Y) _).trans_le hx)
    linarith
  rw [mul_assoc]
  exact (Nat.mul_le_mul hdiv hl).trans (le_of_eq (by ring))

private lemma decay {t e : ℕ} (ht : 1 ≤ t) (he : t ≤ e) :
    ((e:ℚ)+1)*(2/3:ℚ)^e ≤ ((t:ℚ)+1)*(2/3:ℚ)^t := by
  induction e, he using Nat.le_induction with
  | base => exact le_rfl
  | succ e he ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc, mul_right_comm]
    have h1 : (1:ℚ) ≤ e := by exact_mod_cast ht.trans he
    exact (mul_le_mul_of_nonneg_right (by linarith : ((e:ℚ)+1+1)*(2/3) ≤ e+1)
      (by positivity)).trans ih

private lemma uniform_decay {h u : ℕ} (hu : 4 ≤ u) (hh : u ≤ h) :
    ((h:ℚ)+1)*(2/3:ℚ)^(h/2-1) ≤ 3*u*(2/3:ℚ)^(u/2) := by
  have hl : (h:ℚ)+1 ≤ 2*((↑(h/2:ℕ):ℚ)+1) := by exact_mod_cast (show h+1 ≤ 2*(h/2+1) by omega)
  have hr : (↑(u/2:ℕ):ℚ)+1 ≤ u := by exact_mod_cast (show u/2+1 ≤ u by omega)
  have hd := decay (show 1 ≤ u/2 by omega) (show u/2 ≤ h/2 by omega)
  calc
    _ ≤ 2*((↑(h/2:ℕ):ℚ)+1)*(2/3:ℚ)^(h/2-1) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = 3*(((↑(h/2:ℕ):ℚ)+1)*(2/3:ℚ)^(h/2)) := by
      have hpow : (2/3:ℚ)^(h/2) = (2/3:ℚ)^(h/2-1)*(2/3) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow]; ring
    _ ≤ 3*(((↑(u/2:ℕ):ℚ)+1)*(2/3:ℚ)^(u/2)) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr

private def depth (X p : ℕ) := Nat.log p X / 2 - 1

private lemma scaled_bound {p X Y Q u : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : 4 ≤ u) (hq : 0 < Q) (hx : Q^2 ≤ X) (hle : p ≤ Y) (hy : Y^u ≤ X)
    (cop : Q.Coprime p) (i : ℕ) :
    (↑(Y*(Nat.log 2 Y+1)*u) : ℚ) * (exceptional Q X p (depth X p) i).card ≤
    (48*(2/3:ℚ)^(u/2)*((X:ℚ)/Q)*u) * ↑(Y/p*Nat.log 2 p) := by
  let h := Nat.log p X
  have hh : u ≤ h := Nat.le_log_of_pow_le hp.one_lt ((Nat.pow_le_pow_left hle u).trans hy)
  have hd : p^(2*(depth X p+1)) ≤ X := by
    refine le_trans (Nat.pow_le_pow_right hp.pos ?_) (Nat.pow_log_le_self p ?_)
    · change 2*(h/2-1+1) ≤ h
      omega
    · exact ((pow_pos hq 2).trans_le hx).ne'
  let c : ℚ := (exceptional Q X p (depth X p) i).card
  let b : ℚ := (Y/p*Nat.log 2 p : ℕ)
  have hl : (↑(Y*(Nat.log 2 Y+1)*u):ℚ) ≤ 8*b*((h:ℚ)+1)*p := by
    unfold h b
    exact_mod_cast combine_logs hp hle hy
  have he : c * p ≤ (2/3:ℚ)^(h/2-1) * (2*(X:ℚ)/Q) := exception_bound hp3 hq cop hx hd i
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  calc
    _ ≤ 8*b*((h:ℚ)+1)*p*c := mul_le_mul_of_nonneg_right hl hc
    _ = 8*b*((h:ℚ)+1)*(c*p) := by ring
    _ ≤ 8*b*((h:ℚ)+1)*((2/3:ℚ)^(h/2-1) * (2*(X:ℚ)/Q)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 8*b*((h+1:ℚ)*(2/3:ℚ)^(h/2-1))*(2*(X:ℚ)/Q) := by ring
    _ ≤ 8*b*(3*u*(2/3:ℚ)^(u/2))*(2*(X:ℚ)/Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (uniform_decay hu hh)
        (by positivity)) (by positivity)
    _ = _ := by unfold b; ring

private lemma sum_bound {S : Finset ℕ} {u Q X : ℕ} (hu : 4 ≤ u) (hq : 0 < Q)
    (hx : Q^2 ≤ X) (hs : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ p^u ≤ X ∧ Q.Coprime p) (i : ℕ) :
    (↑(S.biUnion fun p => exceptional Q X p (depth X p) i).card : ℚ) ≤
    48*(2/3:ℚ)^(u/2)*((X:ℚ)/Q) := by
  rcases S.eq_empty_or_nonempty with hempty|h
  · simp [hempty]
    positivity
  let Y := S.max' h
  obtain ⟨_,hy,hyu,_⟩ := hs Y (S.max'_mem h)
  have hl : ∀ p ∈ S, p.Prime ∧ p ≤ Y := fun p hp => ⟨(hs p hp).1, S.le_max' p hp⟩
  let C := 48*(2/3:ℚ)^(u/2)*((X:ℚ)/Q)
  let K : ℚ := ↑(Y*(Nat.log 2 Y+1)*u)
  have hu0 : 0 < u := by omega
  have hy0 : 0 < Y := by omega
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  apply le_of_mul_le_mul_left _ hk
  let F := fun p => exceptional Q X p (depth X p) i
  calc
    _ ≤ K*(↑(∑ p ∈ S, (F p).card):ℚ) := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr card_biUnion_le) hk.le
    _ ≤ ∑ p ∈ S, C * u * (↑(Y/p * Nat.log 2 p) : ℚ) := by
      rw [Nat.cast_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',hp3,_,hcop⟩ := hs p hp
      exact scaled_bound hp' hp3 hu hq hx (hl p hp).2 hyu hcop i
    _ = C*u*(↑(∑ p ∈ S, Y/p * Nat.log 2 p):ℚ) := by rw [Nat.cast_sum, mul_sum]
    _ ≤ C*u*(↑(Y*(Nat.log 2 Y+1)):ℚ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (factorial_charge hl)) (by positivity)
    _ = K*C := by unfold K; push_cast; ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3.H3 := by
  intro k P u Q hP hu hq H δ hδ
  refine ⟨Q^2, ?_⟩
  intro X hx
  let S := (range (X+1)).filter fun p => p.Prime ∧ P < p ∧ p^u ≤ X
  have hs : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ p^u ≤ X ∧ Q.Coprime p := by
    intro p hp
    obtain ⟨_, hp',hpP,hx'⟩ := mem_filter.mp hp
    refine ⟨hp',by omega,hx',?_⟩
    exact (hp'.coprime_iff_not_dvd.mpr fun hd => (not_le_of_gt hpP) (H p hp' hd)).symm
  let F := fun i => S.biUnion fun p => exceptional Q X p (depth X p) i
  have hc : (((range (k+1)).biUnion F).card : ℚ) ≤
      (1000 * ((k:ℚ)+1)*(2/3:ℚ)^(u/2)+δ)*((X:ℚ)/Q) := by
    calc
      _ ≤ (↑(∑ i ∈ range (k+1), (F i).card) : ℚ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _i ∈ range (k+1), 48*(2/3:ℚ)^(u/2)*((X:ℚ)/Q) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun i _ => sum_bound hu hq hx hs i
      _ = 48*((k:ℚ)+1)*(2/3:ℚ)^(u/2)*((X:ℚ)/Q) := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_add_of_le_of_nonneg _ hδ.le
        gcongr
        norm_num
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hc
  intro n hn
  obtain ⟨hl,hd,p,hp,hpP,hpu,i,hi,hpi,ht⟩ := mem_filter.mp hn
  obtain ⟨hkn,hnX⟩ := mem_Ioc.mp hl
  have hle : p ≤ X := by
    calc
      _ = p^1 := (pow_one _).symm
      _ ≤ p^u := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ X := hpu
  have hm : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hp,hpP,hpu⟩
  refine mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi), mem_biUnion.mpr
    ⟨p,hm,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hnX⟩,hd,hpi,mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),?_⟩⟩⟩⟩
  intro j hj hjd
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hjd)]
  have he : 2*(j+1) ≤ Nat.log p X := by unfold depth at hjd; omega
  exact lt_of_not_ge (ht j hj ((Nat.pow_le_pow_right hp.pos he).trans
    (Nat.pow_log_le_self _ (by omega))))

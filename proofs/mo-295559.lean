import OMAStatements.S_mo_295559
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_295559

namespace OMA.P295559

theorem mext {M N : Mat2Z} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c)
    (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

def negM (M : Mat2Z) : Mat2Z := ⟨-M.a, -M.b, -M.c, -M.d⟩

theorem massoc (A B C : Mat2Z) : matMul (matMul A B) C = matMul A (matMul B C) := by
  apply mext <;> simp only [matMul] <;> ring

theorem det_mul (A B : Mat2Z) : matDet (matMul A B) = matDet A * matDet B := by
  simp only [matDet, matMul]; ring

theorem par (X : Mat2Z) (h : InGammaTheta X) :
    (X.a % 2 = 1 ∧ X.d % 2 = 1 ∧ X.b % 2 = 0 ∧ X.c % 2 = 0) ∨
    (X.a % 2 = 0 ∧ X.d % 2 = 0 ∧ X.b % 2 = 1 ∧ X.c % 2 = 1) := by
  obtain ⟨hdet, h1, h2⟩ := h
  have h3 : (X.a * X.d - X.b * X.c) % 2 = 1 := by
    simp only [matDet] at hdet; rw [hdet]; rfl
  rw [Int.sub_emod, Int.mul_emod X.a, Int.mul_emod X.b, ← h1, ← h2] at h3
  rcases Int.emod_two_eq_zero_or_one X.a with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one X.b with hb | hb <;>
  simp [ha, hb] at h3 <;> omega

theorem psi_odd (M : Mat2Z) (h : M.a % 2 = 1) (e : ℤ) (he : M.c - M.b = 2 * e) :
    weberPsi M = (e * M.a) % 8 := by
  rw [weberPsi, if_pos h, he, Int.mul_ediv_cancel_left _ two_ne_zero]

theorem psi_even (M : Mat2Z) (h : M.a % 2 = 0) (f : ℤ) (hf : M.a + M.d = 2 * f) :
    weberPsi M = (f * M.b) % 8 := by
  rw [weberPsi, if_neg (by omega), hf, Int.mul_ediv_cancel_left _ two_ne_zero]

theorem psi_mod (M : Mat2Z) : weberPsi M % 8 = weberPsi M := by
  unfold weberPsi; split <;> exact Int.emod_emod_of_dvd _ (dvd_refl _)

theorem T2Pow_mem (k : ℤ) : InGammaTheta (matT2Pow k) := by
  refine ⟨by simp [matDet, matT2Pow], by simp [matT2Pow], by simp [matT2Pow]⟩

theorem mem_mul (M N : Mat2Z) (hM : InGammaTheta M) (hN : InGammaTheta N) :
    InGammaTheta (matMul M N) := by
  obtain ⟨d1, a1, b1⟩ := hM
  obtain ⟨d2, a2, b2⟩ := hN
  refine ⟨by rw [det_mul, d1, d2]; rfl, ?_, ?_⟩
  · have := ((Int.ModEq.mul (a1 : M.a ≡ M.d [ZMOD 2]) (a2 : N.a ≡ N.d [ZMOD 2])).add
      (Int.ModEq.mul (b1 : M.b ≡ M.c [ZMOD 2]) (b2 : N.b ≡ N.c [ZMOD 2]).symm))
    simp only [matMul]; unfold Int.ModEq at this; rw [this, add_comm]
  · have := ((Int.ModEq.mul (a1 : M.a ≡ M.d [ZMOD 2]) (b2 : N.b ≡ N.c [ZMOD 2])).add
      (Int.ModEq.mul (b1 : M.b ≡ M.c [ZMOD 2]) (a2 : N.a ≡ N.d [ZMOD 2]).symm))
    simp only [matMul]; unfold Int.ModEq at this; rw [this, add_comm]

theorem mem_inv (M : Mat2Z) (hM : InGammaTheta M) :
    InGammaTheta (matInv M) ∧ matMul M (matInv M) = matOne ∧ matMul (matInv M) M = matOne := by
  obtain ⟨d1, a1, b1⟩ := hM
  simp only [matDet] at d1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [matDet, matInv]; linarith
  · exact a1.symm
  · exact Int.ModEq.neg (b1 : M.b ≡ M.c [ZMOD 2])
  · apply mext <;> simp only [matMul, matInv, matOne] <;> linarith
  · apply mext <;> simp only [matMul, matInv, matOne] <;> linarith

theorem mem_neg (M : Mat2Z) (hM : InGammaTheta M) : InGammaTheta (negM M) := by
  obtain ⟨d1, a1, b1⟩ := hM
  simp only [matDet] at d1
  refine ⟨?_, ?_, ?_⟩
  · simp only [matDet, negM]; linarith
  · exact Int.ModEq.neg (a1 : M.a ≡ M.d [ZMOD 2])
  · exact Int.ModEq.neg (b1 : M.b ≡ M.c [ZMOD 2])

theorem psi_neg (Y : Mat2Z) (hY : InGammaTheta Y) : weberPsi (negM Y) = weberPsi Y := by
  rcases par Y hY with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · obtain ⟨e, he⟩ : ∃ e, Y.c - Y.b = 2 * e := ⟨(Y.c - Y.b) / 2, by omega⟩
    rw [psi_odd Y ha e he, psi_odd (negM Y) (by simp only [negM]; omega) (-e)
      (by simp only [negM]; linarith)]
    simp only [negM]; ring_nf
  · obtain ⟨f, hf⟩ : ∃ f, Y.a + Y.d = 2 * f := ⟨(Y.a + Y.d) / 2, by omega⟩
    rw [psi_even Y ha f hf, psi_even (negM Y) (by simp only [negM]; omega) (-f)
      (by simp only [negM]; linarith)]
    simp only [negM]; ring_nf

theorem psiS (X : Mat2Z) (hX : InGammaTheta X) : weberPsi (matMul X matS) = weberPsi X := by
  have hP : matMul X matS = ⟨X.b, -X.a, X.d, -X.c⟩ := by
    apply mext <;> simp only [matMul, matS] <;> ring
  rw [hP]
  rcases par X hX with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · obtain ⟨e, he⟩ : ∃ e, X.c - X.b = 2 * e := ⟨(X.c - X.b) / 2, by omega⟩
    rw [psi_odd X ha e he, psi_even ⟨X.b, -X.a, X.d, -X.c⟩ hb (-e)
      (by show X.b + -X.c = 2 * -e; linarith)]
    show -e * -X.a % 8 = _
    ring_nf
  · obtain ⟨f, hf⟩ : ∃ f, X.a + X.d = 2 * f := ⟨(X.a + X.d) / 2, by omega⟩
    rw [psi_even X ha f hf, psi_odd ⟨X.b, -X.a, X.d, -X.c⟩ hb f
      (by show X.d - -X.a = 2 * f; linarith)]

theorem psiT (X : Mat2Z) (hX : InGammaTheta X) (k : ℤ) :
    weberPsi (matMul X (matT2Pow k)) = (weberPsi X - k) % 8 := by
  have hP : matMul X (matT2Pow k) = ⟨X.a, X.a * (2 * k) + X.b, X.c, X.c * (2 * k) + X.d⟩ := by
    apply mext <;> simp only [matMul, matT2Pow] <;> ring
  rw [hP]
  have hpar := par X hX
  have hdet := hX.1
  obtain ⟨a, b, c, d⟩ := X
  simp only [matDet] at hdet hpar
  show weberPsi ⟨a, a * (2 * k) + b, c, c * (2 * k) + d⟩ = (weberPsi ⟨a, b, c, d⟩ - k) % 8
  rcases hpar with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · obtain ⟨e, he⟩ : ∃ e, c - b = 2 * e := ⟨(c - b) / 2, by omega⟩
    rw [psi_odd ⟨a, b, c, d⟩ ha e he, psi_odd ⟨a, a * (2 * k) + b, c, c * (2 * k) + d⟩ ha
      (e - k * a) (by show c - (a * (2 * k) + b) = 2 * (e - k * a); linear_combination he)]
    show Int.ModEq 8 _ _
    obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 1 := ⟨a / 2, by omega⟩
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self j
    refine Int.ModEq.trans ?_ ((Int.mod_modEq _ _).symm.sub_right k)
    apply Int.modEq_iff_dvd.mpr
    exact ⟨k * m, by linear_combination (4 * k) * hm⟩
  · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' + 1 := ⟨c / 2, by omega⟩
    rw [psi_even ⟨2 * a', b, 2 * c' + 1, 2 * d'⟩ ha (a' + d') (by show 2 * a' + 2 * d' = _; ring),
      psi_even ⟨2 * a', 2 * a' * (2 * k) + b, 2 * c' + 1, (2 * c' + 1) * (2 * k) + 2 * d'⟩ ha
        (a' + d' + k * (2 * c' + 1))
        (by show 2 * a' + ((2 * c' + 1) * (2 * k) + 2 * d') = _; ring)]
    show Int.ModEq 8 _ _
    obtain ⟨p, hp⟩ := Int.even_mul_succ_self (a' - 1)
    obtain ⟨q, hq⟩ := Int.even_mul_succ_self (k - 1)
    refine Int.ModEq.trans ?_ ((Int.mod_modEq _ _).symm.sub_right k)
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(k * p + a' * q + k * a') - k * a' * (d' + k * c'),
      by linear_combination k * hdet - 4 * k * hp - 4 * a' * hq⟩

theorem neg_T (j : ℤ) : (⟨-1, 2 * j, 0, -1⟩ : Mat2Z) = negM (matT2Pow (-j)) := by
  apply mext <;> simp [negM, matT2Pow]

theorem mul_negM (M X : Mat2Z) : matMul M (negM X) = negM (matMul M X) := by
  apply mext <;> simp only [matMul, negM] <;> ring

theorem psi_T2Pow (j : ℤ) : weberPsi (matT2Pow j) = (-j) % 8 := by
  rw [psi_odd _ (by simp [matT2Pow]) (-j) (by simp [matT2Pow])]
  simp [matT2Pow]

theorem psi_hom_aux (n : ℕ) : ∀ (N : Mat2Z), N.c.natAbs = n → ∀ M, InGammaTheta M →
    InGammaTheta N → weberPsi (matMul M N) = (weberPsi M + weberPsi N) % 8 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hn M hM hN
  by_cases hc : N.c = 0
  · obtain ⟨a, b, c, d⟩ := N
    simp only at hc; subst hc
    have hdet := hN.1; simp only [matDet] at hdet
    have had : a * d = 1 := by linarith
    have hb2 := hN.2.2
    simp only at hb2
    obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
    have h1 := psi_mod M
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hE : (⟨1, 2 * j, 0, 1⟩ : Mat2Z) = matT2Pow j := rfl
      rw [hE, psiT M hM j, psi_T2Pow]
      omega
    · rw [neg_T, mul_negM, psi_neg _ (mem_mul _ _ hM (T2Pow_mem _)), psiT M hM,
        psi_neg _ (T2Pow_mem _), psi_T2Pow]
      omega
  · -- reduce
    have hm0 : 0 < |N.c| := abs_pos.mpr hc
    have hr1 := Int.emod_add_mul_ediv (N.d + |N.c|) (2 * |N.c|)
    have hr2 := Int.emod_nonneg (N.d + |N.c|) (show (2 * |N.c|) ≠ 0 by omega)
    have hr3 := Int.emod_lt_of_pos (N.d + |N.c|) (show 0 < 2 * |N.c| by omega)
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -|N.c| ≤ N.d + 2 * k * N.c ∧ N.d + 2 * k * N.c < |N.c| := by
      rcases abs_choice N.c with h | h
      · refine ⟨-((N.d + |N.c|) / (2 * |N.c|)), ?_, ?_⟩ <;> rw [h] at hr1 hr2 hr3 ⊢ <;> linarith
      · refine ⟨((N.d + |N.c|) / (2 * |N.c|)), ?_, ?_⟩ <;> rw [h] at hr1 hr2 hr3 ⊢ <;> linarith
    set N1 := matMul N (matT2Pow k) with hN1
    have hN1m : InGammaTheta N1 := mem_mul _ _ hN (T2Pow_mem k)
    have hN1c : N1.c = N.c := by simp [N1, matMul, matT2Pow]
    have hN1d : N1.d = N.d + 2 * k * N.c := by simp only [N1, matMul, matT2Pow]; ring
    have hne : N.d + 2 * k * N.c ≠ -|N.c| := by
      intro heq
      have hab := abs_choice N.c
      rcases par N1 hN1m with ⟨_, h2, _, h4⟩ | ⟨_, h2, _, h4⟩ <;>
        rw [hN1c] at h4 <;> rw [hN1d] at h2 <;> omega
    set N2 := matMul N1 matS with hN2
    have hN2m : InGammaTheta N2 := mem_mul _ _ hN1m ⟨rfl, rfl, rfl⟩
    have hN2c : N2.c = N.d + 2 * k * N.c := by simp only [N2, matMul, matS]; rw [hN1d]; ring
    have hlt : N2.c.natAbs < n := by
      rw [hN2c, ← hn]
      have hab := abs_choice N.c
      omega
    have IH := ih _ hlt N2 rfl M hM hN2m
    have hMN := mem_mul _ _ hM hN
    have e1 : matMul M N2 = matMul (matMul (matMul M N) (matT2Pow k)) matS := by
      simp only [N2, N1, massoc]
    rw [e1, psiS _ (mem_mul _ _ hMN (T2Pow_mem k)), psiT _ hMN, psiS _ hN1m, psiT _ hN] at IH
    have h1 := psi_mod (matMul M N)
    have h2 := psi_mod M
    have h3 := psi_mod N
    omega

theorem psi_hom (M N : Mat2Z) (hM : InGammaTheta M) (hN : InGammaTheta N) :
    weberPsi (matMul M N) = (weberPsi M + weberPsi N) % 8 :=
  psi_hom_aux _ N rfl M hM hN

end OMA.P295559

namespace OMA.P295559

theorem core (n r1 s1 t1 r2 s2 t2 : ℤ) (hn : n % 2 = 1) (h1 : StarkTriple n r1 s1 t1)
    (h2 : StarkTriple n r2 s2 t2) (h : Mat2Z) (hh : InGammaTheta h)
    (heq : matMul h (upperMat r1 s1 t1) = upperMat r2 s2 t2) : r1 = r2 ∧ s1 = s2 ∧ t1 = t2 := by
  obtain ⟨hr1, ht1, hn1, ⟨x1, rfl⟩, hs1, hs1', -⟩ := h1
  obtain ⟨hr2, ht2, hn2, ⟨x2, rfl⟩, hs2, hs2', -⟩ := h2
  obtain ⟨hdet, -, hbc⟩ := hh
  obtain ⟨a, b, c, d⟩ := h
  simp only [matMul, upperMat, Mat2Z.mk.injEq] at heq
  simp only [matDet] at hdet
  simp only at hbc
  obtain ⟨e1, e2, e3, e4⟩ := heq
  have hc : c = 0 := by
    have : c * r1 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · omega
  subst hc
  have had : a * d = 1 := by linarith
  have ha : 0 < a := by
    by_contra hneg
    push Not at hneg
    nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [one_mul, mul_zero, add_zero, zero_mul, zero_add] at e1 e2 e4
    obtain ⟨β, rfl⟩ : ∃ β, b = 2 * β := ⟨b / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, t1 = 2 * v + 1 := by
      rcases Int.emod_two_eq_zero_or_one t1 with h | h
      · exfalso
        obtain ⟨w, hw⟩ : ∃ w, t1 = 2 * w := ⟨t1 / 2, by omega⟩
        have : n = 2 * (r1 * w) := by rw [← hn1, hw]; ring
        omega
      · exact ⟨t1 / 2, by omega⟩
    obtain ⟨p, hp⟩ := Int.even_mul_succ_self v
    have hcop : IsCoprime (8 : ℤ) t1 := ⟨-p, t1, by rw [hv]; linear_combination 4 * hp⟩
    have hdv : (8 : ℤ) ∣ β * t1 := ⟨x2 - x1, by linarith⟩
    obtain ⟨γ, rfl⟩ := hcop.dvd_of_dvd_mul_right hdv
    have hx : x2 - x1 = γ * t1 := by linarith
    have hγ : γ = 0 := by
      rcases lt_trichotomy γ 0 with hg | hg | hg
      · nlinarith
      · exact hg
      · nlinarith
    subst hγ
    refine ⟨e1, by linarith, e4⟩
  · omega

theorem SS (M : Mat2Z) : matMul (matMul M matS) matS = negM M := by
  apply mext <;> simp only [matMul, matS, negM] <;> ring

theorem neg_mul' (A B : Mat2Z) : matMul (negM A) B = negM (matMul A B) := by
  apply mext <;> simp only [matMul, negM] <;> ring

theorem negneg (A : Mat2Z) : negM (negM A) = A := by
  apply mext <;> simp only [negM] <;> ring

theorem one_mul' (A : Mat2Z) : matMul matOne A = A := by
  apply mext <;> simp only [matMul, matOne] <;> ring

theorem two_coprime_pow (h v : ℤ) (hv : h = 2 * v + 1) (k : ℕ) : IsCoprime ((2 : ℤ) ^ k) h :=
  IsCoprime.pow_left ⟨-v, 1, by rw [hv]; ring⟩

theorem exist_part (n r s t : ℤ) (hn : n % 2 = 1) (hS : StarkTriple n r s t) :
    ∃ (gamma : Mat2Z) (r' s' t' : Int),
      InGammaTheta gamma ∧ 16 ∣ gamma.a ∧ 16 ∣ gamma.d ∧
      StarkTriple n r' s' t' ∧
      matMul (upperMat r s t) matS = matMul gamma (upperMat r' s' t') ∧
      weberPsi gamma = 0 := by
  obtain ⟨hr, ht, hrt, ⟨σ, hσ⟩, hs0, hs1, u, v, w, huvw⟩ := hS
  have hg0 : 0 < Int.gcd s t := Int.gcd_pos_of_ne_zero_right s (by omega)
  obtain ⟨g, s1, t1, hg, hco, hs, htt⟩ := Int.exists_gcd_one' hg0
  -- oddness
  have todd : t % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · exfalso
      obtain ⟨w', hw⟩ : ∃ w', t = 2 * w' := ⟨t / 2, by omega⟩
      have : n = 2 * (r * w') := by rw [← hrt, hw]; ring
      omega
    · exact h
  have hgpos : (0 : ℤ) < g := by exact_mod_cast hg
  have t1pos : 0 < t1 := by
    rcases lt_or_ge 0 t1 with h | h
    · exact h
    · nlinarith
  have t1odd : t1 % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one t1 with h | h
    · exfalso
      obtain ⟨w', hw⟩ : ∃ w', t1 = 2 * w' := ⟨t1 / 2, by omega⟩
      have : t = 2 * (w' * g) := by rw [htt, hw]; ring
      omega
    · exact h
  have godd : (g : ℤ) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (g : ℤ) with h | h
    · exfalso
      obtain ⟨w', hw⟩ : ∃ w', (g : ℤ) = 2 * w' := ⟨g / 2, by omega⟩
      have : t = 2 * (t1 * w') := by rw [htt, hw]; ring
      omega
    · exact h
  have hcop16 : IsCoprime ((2 : ℤ) ^ 4) (g : ℤ) := two_coprime_pow _ ((g : ℤ) / 2) (by omega) 4
  have hs1d : (2 : ℤ) ^ 4 ∣ s1 := hcop16.dvd_of_dvd_mul_right ⟨σ, by rw [← hs, hσ]; norm_num⟩
  obtain ⟨σ1, hσ1⟩ := hs1d
  have hcopst : IsCoprime s1 t1 := Int.isCoprime_iff_gcd_eq_one.mpr hco
  have hcop16t : IsCoprime ((2 : ℤ) ^ 4) t1 := two_coprime_pow _ (t1 / 2) (by omega) 4
  obtain ⟨A, B, hAB⟩ := IsCoprime.mul_left hcop16t hcopst
  -- A * (2^4 * s1) + B * t1 = 1
  obtain ⟨tp, htp⟩ : ∃ tp, tp = r * t1 := ⟨_, rfl⟩
  have tppos : 0 < tp := by rw [htp]; exact mul_pos hr t1pos
  obtain ⟨s0, hs0'⟩ : ∃ s0, s0 = -(16 * A * r) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = s0 / (16 * tp) := ⟨_, rfl⟩
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = s0 % (16 * tp) := ⟨_, rfl⟩
  have hdiv : sp + 16 * tp * j = s0 := by rw [hsp, hj]; exact Int.emod_add_mul_ediv _ _
  obtain ⟨P, hP⟩ : ∃ P, P = 16 * (A + j * t1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B - 16 * j * s1 := ⟨_, rfl⟩
  have hPQ : P * s1 + Q * t1 = 1 := by linear_combination s1 * hP + t1 * hQ + hAB
  have hspP : sp = -P * r := by linear_combination hdiv + hs0' - 16 * j * htp + r * hP
  have hrQ : r = Q * tp - s1 * sp := by linear_combination (-r) * hPQ - Q * htp + s1 * hspP
  have Qodd : Q % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one Q with h | h
    · exfalso
      obtain ⟨w', hw⟩ : ∃ w', Q = 2 * w' := ⟨Q / 2, by omega⟩
      have : (1 : ℤ) = 2 * (8 * (A + j * t1) * s1 + w' * t1) := by
        rw [← hPQ, hw, hP]; ring
      omega
    · exact h
  refine ⟨⟨s1, -Q, t1, P⟩, (g : ℤ), sp, tp, ⟨?_, ?_, ?_⟩, ⟨σ1, by simp only; rw [hσ1]; ring⟩,
    ⟨A + j * t1, by simp only; rw [hP]⟩, ⟨hgpos, tppos, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [matDet]; linear_combination hPQ
  · simp only; rw [hσ1, hP]; omega
  · simp only; omega
  · rw [htp, ← hrt, htt]; ring
  · rw [hsp]
    rw [Int.emod_def]
    exact dvd_sub ⟨-(A * r), by rw [hs0']; ring⟩ (dvd_mul_of_dvd_left (dvd_mul_right 16 tp) _)
  · rw [hsp]; exact Int.emod_nonneg _ (by omega)
  · rw [hsp]; exact Int.emod_lt_of_pos _ (by omega)
  · exact ⟨v * s1 + w * t1, -u * s1, u * Q, by
      linear_combination huvw - u * hrQ - v * hs - w * htt⟩
  · apply mext <;> simp only [matMul, upperMat, matS]
    · rw [hs]; ring
    · linear_combination -hrQ
    · rw [htt]; ring
    · rw [hspP, htp]; ring
  · rw [psi_even ⟨s1, -Q, t1, P⟩ (by simp only; rw [hσ1]; omega) (8 * (σ1 + A + j * t1))
      (by simp only; rw [hσ1, hP]; ring)]
    simp only
    rw [show 8 * (σ1 + A + j * t1) * -Q = 8 * ((σ1 + A + j * t1) * -Q) by ring]
    exact Int.mul_emod_right _ _

end OMA.P295559

namespace OMA.P295559

theorem phase (n k q : ℤ) (hq : q % 8 = n % 8) (hk : 3 ∣ k) :
    ((-q) % 8 * k + 7 * (23 * n * k)) % 24 = 0 := by
  obtain ⟨κ, rfl⟩ := hk
  have h1 := Int.emod_add_mul_ediv (-q) 8
  have h2 := Int.emod_add_mul_ediv q 8
  have h3 := Int.emod_add_mul_ediv n 8
  rw [show (-q) % 8 * (3 * κ) + 7 * (23 * n * (3 * κ)) =
      24 * (κ * (-(q / 8) - (-q) / 8 + 161 * (n / 8) + 20 * (n % 8))) by
    linear_combination (3 * κ) * h1 + (3 * κ) * h2 - (483 * κ) * h3 - (3 * κ) * hq]
  exact Int.mul_emod_right _ _

theorem part2 (n k r s t : ℤ) (hn : n % 2 = 1) (hk : 3 ∣ k) (hS : StarkTriple n r s t) :
    StarkTriple n r (starkT2S r s t) t ∧ InGammaTheta (matT2Pow (starkT2Q n r s t)) ∧
    matMul (upperMat r s t) matT2 =
      matMul (matT2Pow (starkT2Q n r s t)) (upperMat r (starkT2S r s t) t) ∧
    (weberPsi (matT2Pow (starkT2Q n r s t)) * k + weberPsi matT2 * (23 * n * k)) % 24 = 0 ∧
    starkT2InvS r (starkT2S r s t) t = s ∧ starkT2S r (starkT2InvS r s t) t = s := by
  obtain ⟨hr, ht, hrt, ⟨σ, hσ⟩, hs0, hs1, u, v, w, huvw⟩ := hS
  have todd : t % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · exfalso
      obtain ⟨w', hw⟩ : ∃ w', t = 2 * w' := ⟨t / 2, by omega⟩
      have : n = 2 * (r * w') := by rw [← hrt, hw]; ring
      omega
    · exact h
  obtain ⟨τ, hτ⟩ : ∃ τ, t = 2 * τ + 1 := ⟨t / 2, by omega⟩
  obtain ⟨p, hp⟩ := Int.even_mul_succ_self τ
  have ht2 : t * t = 8 * p + 1 := by rw [hτ]; linear_combination 4 * hp
  have hpsiT2 : weberPsi matT2 = 7 := by decide
  have hInv2 : starkT2S r (starkT2InvS r s t) t = s := by
    unfold starkT2S starkT2InvS
    have hd := Int.emod_add_mul_ediv (s - 2 * r * (1 - t * t)) (16 * t)
    generalize (s - 2 * r * (1 - t * t)) % (16 * t) = y at hd
    rw [show y + 2 * r * (1 - t * t) = s + 16 * t * (-((s - 2 * r * (1 - t * t)) / (16 * t))) by
      linear_combination hd, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hs0 hs1
  rw [hpsiT2, psi_T2Pow]
  unfold starkT2S starkT2Q starkT2InvS
  have h0 := Int.emod_nonneg (s + 2 * r * (1 - t * t)) (show 16 * t ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (s + 2 * r * (1 - t * t)) (show 0 < 16 * t by omega)
  have hX := Int.emod_add_mul_ediv (s + 2 * r * (1 - t * t)) (16 * t)
  generalize (s + 2 * r * (1 - t * t)) % (16 * t) = sp at h0 h1 hX ⊢
  generalize (s + 2 * r * (1 - t * t)) / (16 * t) = qq at hX ⊢
  refine ⟨⟨hr, ht, hrt, ⟨σ - r * p - t * qq, by linear_combination hX + hσ - 2 * r * ht2⟩, h0, h1,
    u - 2 * v * (1 - t * t), v, w + 16 * v * qq, by linear_combination huvw + v * hX⟩,
    T2Pow_mem _, ?_, phase n k _ (by omega) hk, ?_⟩
  · apply mext <;> simp only [matMul, upperMat, matT2, matT2Pow]
    · ring
    · linear_combination -hX + 2 * t * hrt
    · ring
    · ring
  · rw [show sp - 2 * r * (1 - t * t) = s + 16 * t * (-qq) by linear_combination hX,
      Int.add_mul_emod_self_left]
    exact ⟨Int.emod_eq_of_lt hs0 hs1, hInv2⟩

end OMA.P295559

theorem OMA.solution : type_of% @OMA.S_mo_295559.main := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> decide
  · refine ⟨?_, ?_, ?_⟩ <;> decide
  · refine ⟨?_, ?_, ?_⟩ <;> decide
  · exact fun M N hM hN => OMA.P295559.mem_mul M N hM hN
  · exact fun M hM => OMA.P295559.mem_inv M hM
  · decide
  · decide
  · decide
  · exact fun M N hM hN => OMA.P295559.psi_hom M N hM hN
  · intro n k r s t hn hk hS
    exact OMA.P295559.part2 n k r s t hn hk hS
  · exact fun n r s t hn hS => OMA.P295559.exist_part n r s t hn hS
  · intro n r s t r1 s1 t1 r2 s2 t2 g1 g2 hn h1 h2 hg1 hg2 e1 e2
    have hinv := OMA.P295559.mem_inv g2 hg2
    apply OMA.P295559.core n r1 s1 t1 r2 s2 t2 hn h1 h2 (matMul (matInv g2) g1)
      (OMA.P295559.mem_mul _ _ hinv.1 hg1)
    rw [OMA.P295559.massoc, ← e1, e2, ← OMA.P295559.massoc, hinv.2.2, OMA.P295559.one_mul']
  · intro n r s t r1 s1 t1 r2 s2 t2 g1 g2 hn h h2 hg1 hg2 e1 e2
    apply OMA.P295559.core n r2 s2 t2 r s t hn h2 h (OMA.P295559.negM (matMul g1 g2))
      (OMA.P295559.mem_neg _ (OMA.P295559.mem_mul _ _ hg1 hg2))
    rw [OMA.P295559.neg_mul', OMA.P295559.massoc, ← e2, ← OMA.P295559.massoc, ← e1,
      OMA.P295559.SS, OMA.P295559.negneg]
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩, le_refl _, by norm_num,
      0, 0, 1, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩, le_refl _, by norm_num,
      1, 0, 0, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num, by norm_num,
      1, 0, 0, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num, by norm_num,
      1, 0, 0, by norm_num⟩, by decide, by decide, by decide, by decide,
      OMA.P295559.mext (by decide) (by decide) (by decide) (by decide), ?_⟩
    dsimp only
    refine ⟨⟨by decide, by decide, by decide⟩, by decide,
      OMA.P295559.mext (by decide) (by decide) (by decide) (by decide)⟩

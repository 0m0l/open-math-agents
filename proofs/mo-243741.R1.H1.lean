import OMAReductions.R_mo_243741_R1

-- Step mo-243741.R1.H1: hypothesis H1 of reduction mo-243741.R1
-- Credit: @para1lel
-- Proves H1 by deriving False for every nonpointed rank-4 simple integral
-- fusion ring of Frobenius type (following the determinant-vanishing method
-- of Dong-Palcoux-Plessis, arXiv:2610.22000, formalized elementarily via
-- explicit integer polynomial identities for the 4x4 adjugate).

namespace OMA.P_mo_243741_R1_H1

open Finset OMA.S_mo_243741 OMA.R_mo_243741_R1

private lemma det_vanish_int {a b c u p q r s n : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hn0 : 0 ≤ n)
    (hqa : q < a) (hsa : s < a) (hpr : 0 < p ∨ 0 < r)
    (hE1 : a ^ 2 - (1 + u * a + p * b + r * c) = 0)
    (hE2 : a * b - (p * a + q * b + n * c) = 0)
    (hE3 : a * c - (r * a + n * b + s * c) = 0)
    (hdvd : a ∣ 1 + a ^ 2 + b ^ 2 + c ^ 2) :
    n ^ 2 = q * s := by
  -- Step 1: Strict positivity of c1 = (a - q)*(a - s) - n^2.
  let c1 : ℤ := (a - q) * (a - s) - n ^ 2
  have hc1_pos : 0 < c1 := by
    have h1 : (a - q) * b = p * a + n * c := by linarith only [hE2]
    have h2 : (a - s) * c = r * a + n * b := by linarith only [hE3]
    have hbc_pos : 0 < b * c := mul_pos hb hc
    have hprod : ((a - q) * (a - s) - n ^ 2) * (b * c) =
        p * r * a ^ 2 + p * n * a * b + r * n * a * c := by
      calc ((a - q) * (a - s) - n ^ 2) * (b * c)
          = ((a - q) * b) * ((a - s) * c) - (n * c) * (n * b) := by ring
        _ = (p * a + n * c) * (r * a + n * b) - (n * c) * (n * b) := by rw [h1, h2]
        _ = p * r * a ^ 2 + p * n * a * b + r * n * a * c := by ring
    by_cases hnz : n = 0
    · change 0 < (a - q) * (a - s) - n ^ 2
      rw [hnz]
      nlinarith only [hqa, hsa]
    · have hn_pos : 0 < n := lt_of_le_of_ne hn0 (Ne.symm hnz)
      have hrhs_pos : 0 < p * r * a ^ 2 + p * n * a * b + r * n * a * c := by
        rcases hpr with hp_pos | hr_pos
        · have t1 : 0 ≤ p * r * a ^ 2 := by positivity
          have t2 : 0 < p * n * a * b := by positivity
          have t3 : 0 ≤ r * n * a * c := by positivity
          linarith only [t1, t2, t3]
        · have t1 : 0 ≤ p * r * a ^ 2 := by positivity
          have t2 : 0 ≤ p * n * a * b := by positivity
          have t3 : 0 < r * n * a * c := by positivity
          linarith only [t1, t2, t3]
      rw [← hprod] at hrhs_pos
      exact pos_of_mul_pos_left hrhs_pos (le_of_lt hbc_pos)
  -- Step 2: Explicit 4x4 adjugate entries for A = a*I - N_x.
  let B00 : ℤ := a ^ 3 - a ^ 2 * q - a ^ 2 * s - a ^ 2 * u - a * n ^ 2 -
      a * p ^ 2 + a * q * s + a * q * u - a * r ^ 2 + a * s * u +
      n ^ 2 * u - 2 * n * p * r + p ^ 2 * s + q * r ^ 2 - q * s * u
  let c2 : ℤ := (a - s) * p + n * r
  let c3 : ℤ := n * p + (a - q) * r
  let adj11 : ℤ := a * c1
  let adj22 : ℤ := a ^ 3 - a ^ 2 * s - a ^ 2 * u - a * r ^ 2 + a * s * u - a + s
  let adj33 : ℤ := a ^ 3 - a ^ 2 * q - a ^ 2 * u - a * p ^ 2 + a * q * u - a + q
  -- det(A) = a*B00 - c1 = c1*E1 + c2*E2 + c3*E3 = 0.
  have hdetA : a * B00 - c1 = 0 := by
    dsimp only [B00, c1]
    linear_combination c1 * hE1 + c2 * hE2 + c3 * hE3
  have hB00_pos : 0 < B00 := by
    have hmul : 0 < a * B00 := by linarith only [hc1_pos, hdetA]
    exact pos_of_mul_pos_right hmul (le_of_lt ha)
  have hB00_ne : B00 ≠ 0 := ne_of_gt hB00_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha
  -- Cramer relations: c1*b = a*c2 and c1*c = a*c3, hence B00*b = c2 and B00*c = c3.
  have hc1b : c1 * b = a * c2 := by
    dsimp only [c1, c2]
    linear_combination (a - s) * hE2 + n * hE3
  have hc1c : c1 * c = a * c3 := by
    dsimp only [c1, c3]
    linear_combination n * hE2 + (a - q) * hE3
  have hB00b : B00 * b = c2 := by
    apply mul_left_cancel₀ ha_ne
    linear_combination b * hdetA + hc1b
  have hB00c : B00 * c = c3 := by
    apply mul_left_cancel₀ ha_ne
    linear_combination c * hdetA + hc1c
  -- Jacobi 2x2 adjugate identities give adj_ii = v_i^2 * B00.
  have hadj11 : adj11 = a ^ 2 * B00 := by
    dsimp only [adj11]
    linear_combination -a * hdetA
  have hadj22 : adj22 = b ^ 2 * B00 := by
    apply mul_left_cancel₀ hB00_ne
    have hjac : B00 * adj22 - c2 ^ 2 = ((a - u) * (a - s) - r ^ 2) * (a * B00 - c1) := by
      dsimp only [B00, adj22, c2, c1]; ring
    rw [hdetA, mul_zero] at hjac
    linear_combination hjac + (c2 + B00 * b) * hB00b.symm
  have hadj33 : adj33 = c ^ 2 * B00 := by
    apply mul_left_cancel₀ hB00_ne
    have hjac : B00 * adj33 - c3 ^ 2 = ((a - u) * (a - q) - p ^ 2) * (a * B00 - c1) := by
      dsimp only [B00, adj33, c3, c1]; ring
    rw [hdetA, mul_zero] at hjac
    linear_combination hjac + (c3 + B00 * c) * hB00c.symm
  -- Step 3: Q(a) = B00 * D and n^2 - q*s = -a * Q(0), forcing a^2 | n^2 - q*s.
  let Qa : ℤ := B00 + adj11 + adj22 + adj33
  let Q0 : ℤ := B00 - a + q + s
  have hQa_eq : Qa = B00 * (1 + a ^ 2 + b ^ 2 + c ^ 2) := by
    dsimp only [Qa]
    rw [hadj11, hadj22, hadj33]
    ring
  have hQdiff : Qa - Q0 = a * (3 * a ^ 2 + a * (-2 * q - 2 * s - 2 * u) - n ^ 2 -
      p ^ 2 + q * s + q * u - r ^ 2 + s * u - 1) := by
    dsimp only [Qa, Q0, B00, adj11, adj22, adj33, c1]
    ring
  have hdetM : n ^ 2 - q * s = -(a * Q0) := by
    have hid : n ^ 2 - q * s = (a * B00 - c1) - a * Q0 := by
      dsimp only [Q0, c1]; ring
    rw [hdetA, zero_sub] at hid
    exact hid
  have ha_dvd_Qa : a ∣ Qa := by
    rw [hQa_eq]
    exact dvd_mul_of_dvd_right hdvd B00
  have ha_dvd_Qdiff : a ∣ Qa - Q0 := ⟨_, hQdiff⟩
  have ha_dvd_Q0 : a ∣ Q0 := by
    have hsub : Qa - (Qa - Q0) = Q0 := by ring
    rw [← hsub]
    exact dvd_sub ha_dvd_Qa ha_dvd_Qdiff
  obtain ⟨k, hk⟩ := ha_dvd_Q0
  have hdiv_sq : a ^ 2 ∣ n ^ 2 - q * s := by
    refine ⟨-k, ?_⟩
    rw [hdetM, hk]
    ring
  -- Step 4: Bound |n^2 - q*s| < a^2, so n^2 - q*s = 0.
  have hlt_upper : n ^ 2 - q * s < a ^ 2 := by
    have h1 : n ^ 2 < (a - q) * (a - s) := by
      change 0 < (a - q) * (a - s) - n ^ 2 at hc1_pos
      linarith only [hc1_pos]
    have h2 : (a - q) * (a - s) ≤ a ^ 2 := by nlinarith only [hq0, hs0, hqa, hsa]
    have h3 : 0 ≤ q * s := mul_nonneg hq0 hs0
    linarith only [h1, h2, h3]
  have hlt_lower : -(a ^ 2) < n ^ 2 - q * s := by
    have h1 : q * s < a ^ 2 := by nlinarith only [hq0, hs0, hqa, hsa]
    have h2 : 0 ≤ n ^ 2 := sq_nonneg n
    linarith only [h1, h2]
  obtain ⟨mZ, hmZ⟩ := hdiv_sq
  have hmZ_zero : mZ = 0 := by
    by_contra hm_ne
    have habs : 1 ≤ |mZ| := Int.one_le_abs hm_ne
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
    rcases le_or_gt 0 mZ with hm_nn | hm_neg
    · have hm1 : 1 ≤ mZ := by rw [abs_of_nonneg hm_nn] at habs; exact habs
      have hge : a ^ 2 ≤ a ^ 2 * mZ := by nlinarith only [ha2_pos, hm1]
      linarith only [hmZ, hlt_upper, hge]
    · have hm1 : mZ ≤ -1 := by rw [abs_of_neg hm_neg] at habs; linarith only [habs]
      have hle : a ^ 2 * mZ ≤ -(a ^ 2) := by nlinarith only [ha2_pos, hm1]
      linarith only [hmZ, hlt_lower, hle]
  rw [hmZ_zero, mul_zero] at hmZ
  linarith only [hmZ]

private lemma det_vanish_aux {a b c u p q r s n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hqa : q < a) (hsa : s < a) (hpr : 0 < p ∨ 0 < r)
    (hE1 : a * a = 1 + u * a + p * b + r * c)
    (hE2 : a * b = p * a + q * b + n * c)
    (hE3 : a * c = r * a + n * b + s * c)
    (hdvd : a ∣ 1 + a ^ 2 + b ^ 2 + c ^ 2) :
    n ^ 2 = q * s := by
  have hres : (n : ℤ) ^ 2 = (q : ℤ) * (s : ℤ) := det_vanish_int
    (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb) (Int.natCast_pos.mpr hc)
    (Int.natCast_nonneg p) (Int.natCast_nonneg q) (Int.natCast_nonneg r)
    (Int.natCast_nonneg s) (Int.natCast_nonneg n)
    (Int.ofNat_lt.mpr hqa) (Int.ofNat_lt.mpr hsa)
    (hpr.imp Int.natCast_pos.mpr Int.natCast_pos.mpr)
    (by
      have h : (a : ℤ) * a = 1 + u * a + p * b + r * c := by exact_mod_cast hE1
      linarith only [h])
    (by
      have h : (a : ℤ) * b = p * a + q * b + n * c := by exact_mod_cast hE2
      linarith only [h])
    (by
      have h : (a : ℤ) * c = r * a + n * b + s * c := by exact_mod_cast hE3
      linarith only [h])
    (by exact_mod_cast hdvd)
  exact_mod_cast hres

private lemma coprime_of_quad {p q u v : ℕ}
    (h : p * v + q * u + 1 = p ^ 2 + q ^ 2) : Nat.Coprime p q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd p q
  have hgp : g ∣ p := Nat.gcd_dvd_left p q
  have hgq : g ∣ q := Nat.gcd_dvd_right p q
  have hlhs : g ∣ p * v + q * u :=
    dvd_add (dvd_mul_of_dvd_left hgp v) (dvd_mul_of_dvd_left hgq u)
  have hrhs : g ∣ p ^ 2 + q ^ 2 :=
    dvd_add (dvd_pow hgp two_ne_zero) (dvd_pow hgq two_ne_zero)
  have hg1 : g ∣ 1 := (Nat.dvd_add_right hlhs).mp (h ▸ hrhs)
  exact Nat.dvd_one.mp hg1

private lemma no_solution_of_eqs {u v w p q r s t m n : ℕ}
    (hpr : 0 < p ∨ 0 < r) (hqt : 0 < q ∨ 0 < t) (hsm : 0 < s ∨ 0 < m)
    (hqs : n ^ 2 = q * s) (hpm : n ^ 2 = p * m) (hrt : n ^ 2 = r * t)
    (ha1 : p * v + q * u + r * t + 1 = n ^ 2 + p ^ 2 + q ^ 2)
    (ha2 : m * v + q * s + t * w + 1 = m ^ 2 + n ^ 2 + t ^ 2)
    (ha3 : m * p + r * w + s * u + 1 = n ^ 2 + r ^ 2 + s ^ 2)
    (ha4 : m * n + n * p + q * t = n * v + q * r + s * t)
    (ha6 : m * r + n * u + p * t = n * q + n * s + p * r) : False := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_add, add_zero] at hqs hpm hrt ha4
    have hqs0 : q = 0 ∨ s = 0 := mul_eq_zero.mp hqs.symm
    have hpm0 : p = 0 ∨ m = 0 := mul_eq_zero.mp hpm.symm
    have hrt0 : r = 0 ∨ t = 0 := mul_eq_zero.mp hrt.symm
    rcases hqs0 with rfl | rfl <;> rcases hpm0 with rfl | rfl <;> rcases hrt0 with rfl | rfl <;>
      simp only [lt_self_iff_false, false_or, or_false, mul_zero, zero_mul, add_zero, zero_add] at hpr hqt hsm ha4 <;>
      nlinarith
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hn2_pos : 0 < n ^ 2 := by positivity
    have h1 : p * v + q * u + 1 = p ^ 2 + q ^ 2 := by omega
    have h2 : m * v + t * w + 1 = m ^ 2 + t ^ 2 := by omega
    have h3 : r * w + s * u + 1 = r ^ 2 + s ^ 2 := by
      have : m * p = n ^ 2 := by rw [mul_comm]; exact hpm.symm
      omega
    have hcpq : Nat.Coprime p q := coprime_of_quad h1
    have hcmt : Nat.Coprime m t := coprime_of_quad h2
    have hcrs : Nat.Coprime r s := coprime_of_quad h3
    have hqm : q ∣ m := hcpq.symm.dvd_of_dvd_mul_left ⟨s, by linarith⟩
    have hmr : m ∣ r := hcmt.dvd_of_dvd_mul_right ⟨p, by linarith⟩
    have hrq : r ∣ q := hcrs.dvd_of_dvd_mul_right ⟨t, by linarith⟩
    have heq_qm : q = m := Nat.dvd_antisymm hqm (dvd_trans hmr hrq)
    have heq_mr : m = r := Nat.dvd_antisymm hmr (dvd_trans hrq hqm)
    have hr_eq : r = q := (heq_qm.trans heq_mr).symm
    have hm_eq : m = q := heq_qm.symm
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, zero_mul] at hqs
      omega
    have hs_eq : s = p := by
      have : q * s = q * p := calc
        q * s = n ^ 2 := hqs.symm
        _ = p * m := hpm
        _ = q * p := by rw [hm_eq, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hq_pos this
    have ht_eq : t = p := by
      have : q * t = q * p := calc
        q * t = r * t := by rw [hr_eq]
        _ = n ^ 2 := hrt.symm
        _ = p * m := hpm
        _ = q * p := by rw [hm_eq, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hq_pos this
    rw [hs_eq] at hqs
    rw [hm_eq, hr_eq, hs_eq, ht_eq] at ha4 ha6
    -- Now p*q = n^2, Coprime p q, and from ha4 we get n | p^2 + q^2.
    have hpq_n2 : p * q = n ^ 2 := by rw [mul_comm]; exact hqs.symm
    have hdiv_n : (n : ℤ) ∣ (p : ℤ) ^ 2 + (q : ℤ) ^ 2 := by
      have ha4Z : (q : ℤ) * n + n * p + q * p = n * v + q * q + p * p := by
        exact_mod_cast ha4
      have hpqZ : (p : ℤ) * q = n * n := by
        have : p * q = n * n := by rw [hpq_n2, sq]
        exact_mod_cast this
      refine ⟨(p : ℤ) + q - v + n, ?_⟩
      linear_combination -ha4Z + hpqZ
    have hdiv_n_nat : n ∣ p ^ 2 + q ^ 2 := by exact_mod_cast hdiv_n
    have hdiv_sq : n ^ 2 ∣ (p ^ 2 + q ^ 2) ^ 2 := pow_dvd_pow_of_dvd hdiv_n_nat 2
    rw [← hpq_n2] at hdiv_sq
    have hp_dvd : p ∣ q ^ 4 := by
      have h1' : p ∣ (p ^ 2 + q ^ 2) ^ 2 := dvd_trans (dvd_mul_right p q) hdiv_sq
      have hexp : (p ^ 2 + q ^ 2) ^ 2 = p * (p ^ 3 + 2 * p * q ^ 2) + q ^ 4 := by ring
      rw [hexp] at h1'
      exact (Nat.dvd_add_right (dvd_mul_right p _)).mp h1'
    have hq_dvd : q ∣ p ^ 4 := by
      have h1' : q ∣ (p ^ 2 + q ^ 2) ^ 2 := dvd_trans (dvd_mul_left q p) hdiv_sq
      have hexp : (p ^ 2 + q ^ 2) ^ 2 = q * (q ^ 3 + 2 * q * p ^ 2) + p ^ 4 := by ring
      rw [hexp] at h1'
      exact (Nat.dvd_add_right (dvd_mul_right q _)).mp h1'
    have hp1 : p = 1 := Nat.dvd_one.mp ((hcpq.pow_right 4).dvd_of_dvd_mul_left
      (by simpa using hp_dvd))
    have hq1 : q = 1 := Nat.dvd_one.mp ((hcpq.symm.pow_right 4).dvd_of_dvd_mul_left
      (by simpa using hq_dvd))
    rw [hp1, hq1] at hpq_n2 h1 ha4 ha6
    have hn1 : n = 1 := by nlinarith only [hpq_n2]
    rw [hn1] at ha4 ha6
    simp only [one_mul, mul_one, one_pow] at h1 ha4 ha6
    linarith only [h1, ha4, ha6]

private lemma nonunit_pair_pos {N : Fin 4 → Fin 4 → Fin 4 → ℕ} {e : Fin 4}
    {dual : Fin 4 → Fin 4}
    (F : IsFusionRing N e dual) (S : IsSimpleFusionRing N e dual)
    (hdual : ∀ i, dual i = i)
    {x y z : Fin 4} (hx : x ≠ e) (hy : y ≠ e) (hyx : y ≠ x)
    (cover : ∀ i, i = e ∨ i = x ∨ i = y ∨ i = z) :
    0 < N x x y ∨ 0 < N x x z := by
  by_contra h
  have hpy : N x x y = 0 := by omega
  have hpz : N x x z = 0 := by omega
  let A : Finset (Fin 4) := {e, x}
  have heA : e ∈ A := by simp [A]
  have hdA : ∀ i ∈ A, dual i ∈ A := fun i hi => by rw [hdual]; exact hi
  have hcA : ∀ i ∈ A, ∀ j ∈ A, ∀ k, N i j k ≠ 0 → k ∈ A := by
    intro i hi j hj k hk
    simp only [A, mem_insert, mem_singleton] at hi hj ⊢
    rcases hi with hi | hi
    · rw [hi, F.unit_left] at hk
      have hjk : j = k := by by_contra hne; simp [hne] at hk
      rw [← hjk]; exact hj
    · rcases hj with hj | hj
      · rw [hi, hj, F.unit_right] at hk
        have hxk : x = k := by by_contra hne; simp [hne] at hk
        exact Or.inr hxk.symm
      · rw [hi, hj] at hk
        rcases cover k with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hk hpy)
        · exact False.elim (hk hpz)
  rcases S.2 A heA hdA hcA with htriv | hall
  · have hxA : x ∈ A := by simp [A]
    rw [htriv, mem_singleton] at hxA
    exact hx hxA
  · have hyA : y ∈ A := hall ▸ mem_univ y
    simp only [A, mem_insert, mem_singleton] at hyA
    rcases hyA with hye | hyx'
    · exact hy hye
    · exact hyx hyx'

end OMA.P_mo_243741_R1_H1

theorem OMA.solution : OMA.R_mo_243741_R1.H1 := by
  open Finset OMA.S_mo_243741 OMA.R_mo_243741_R1 OMA.P_mo_243741_R1_H1 in
  intro N e dual d F D S T large triple
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, _⟩ := triple
  have hyx : y ≠ x := fun h => hxy (congrArg d h.symm)
  have hzx : z ≠ x := fun h => hxz (congrArg d h.symm)
  have hzy : z ≠ y := fun h => hyz (congrArg d h.symm)
  have hxe : x ≠ e := hx
  have hye : y ≠ e := hy
  have hze : z ≠ e := hz
  have h_univ : ({z, y, x, e} : Finset (Fin 4)) = univ :=
    eq_univ_of_card _ (by simp [hze, hzy, hzx, hye, hyx, hxe])
  have cover (i : Fin 4) : i = e ∨ i = x ∨ i = y ∨ i = z := by
    have hi := mem_univ i
    rw [← h_univ] at hi
    simp only [mem_insert, mem_singleton] at hi
    tauto
  have hsum4 : ∀ f : Fin 4 → ℕ, ∑ i : Fin 4, f i = f e + f x + f y + f z := by
    intro f
    rw [← h_univ]
    simp [hze, hzy, hzx, hye, hyx, hxe]
    ring
  have hde : d e = 1 := unit_dim F D
  have hinj : Function.Injective d := by
    have hdx := large x hx
    have hdy := large y hy
    have hdz := large z hz
    intro i j hij
    rcases cover i with hi | hi | hi | hi <;> rcases cover j with hj | hj | hj | hj
    all_goals rw [hi, hj] at hij ⊢
    all_goals first | rfl | omega
  have hdual : ∀ i : Fin 4, dual i = i := fun i => hinj (dual_dim F D i)
  have hsym23 : ∀ i j k : Fin 4, N i j k = N i k j := fun i j k => by
    simpa [hdual] using (F.reciprocity i j k).1
  have hsym13 : ∀ i j k : Fin 4, N i j k = N k j i := fun i j k => by
    simpa [hdual] using (F.reciprocity i j k).2
  have hsym12 : ∀ i j k : Fin 4, N i j k = N j i k := fun i j k => by
    rw [hsym13, hsym23, hsym13]
  have hNe : ∀ i j : Fin 4, N i j e = if i = j then 1 else 0 := fun i j => by
    simpa [hdual] using F.dual_unit i j
  -- Abbreviations for the 3 nonunit dimensions and 10 structure constants.
  set a := d x
  set b := d y
  set c := d z
  set u := N x x x
  set v := N y y y
  set w := N z z z
  set p := N x x y
  set q := N x y y
  set r := N x x z
  set s := N x z z
  set t := N y y z
  set m := N y z z
  set n := N x y z
  -- Symmetry equations mapping every nonunit triple to one of the 10 constants.
  have hN_xyx : N x y x = p := hsym23 x y x
  have hN_yxx : N y x x = p := (hsym12 y x x).trans hN_xyx
  have hN_yxy : N y x y = q := hsym12 y x y
  have hN_yyx : N y y x = q := (hsym23 y y x).trans hN_yxy
  have hN_xzx : N x z x = r := hsym23 x z x
  have hN_zxx : N z x x = r := (hsym12 z x x).trans hN_xzx
  have hN_zxz : N z x z = s := hsym12 z x z
  have hN_zzx : N z z x = s := (hsym23 z z x).trans hN_zxz
  have hN_yzy : N y z y = t := hsym23 y z y
  have hN_zyy : N z y y = t := (hsym12 z y y).trans hN_yzy
  have hN_zyz : N z y z = m := hsym12 z y z
  have hN_zzy : N z z y = m := (hsym23 z z y).trans hN_zyz
  have hN_xzy : N x z y = n := hsym23 x z y
  have hN_yxz : N y x z = n := hsym12 y x z
  have hN_yzx : N y z x = n := (hsym23 y z x).trans hN_yxz
  -- Dimension equations.
  have hExx : a * a = 1 + u * a + p * b + r * c := by
    have h := D.2 x x
    rw [hsum4] at h
    simpa [hNe, hde, a, b, c, u, p, r] using h
  have hEyy : b * b = 1 + v * b + q * a + t * c := by
    have h := D.2 y y
    rw [hsum4] at h
    have h' : b * b = 1 + q * a + v * b + t * c := by
      simpa [hNe, hde, hN_yyx, a, b, c, v, q, t] using h
    linarith
  have hEzz : c * c = 1 + w * c + s * a + m * b := by
    have h := D.2 z z
    rw [hsum4] at h
    have h' : c * c = 1 + s * a + m * b + w * c := by
      simpa [hNe, hde, hN_zzx, hN_zzy, a, b, c, w, s, m] using h
    linarith
  have hExy : a * b = p * a + q * b + n * c := by
    have h := D.2 x y
    rw [hsum4] at h
    simpa [hNe, hyx.symm, hde, hN_xyx, a, b, c, p, q, n] using h
  have hExz : a * c = r * a + n * b + s * c := by
    have h := D.2 x z
    rw [hsum4] at h
    simpa [hNe, hzx.symm, hde, hN_xzx, hN_xzy, a, b, c, r, s, n] using h
  have hEyz : b * c = n * a + t * b + m * c := by
    have h := D.2 y z
    rw [hsum4] at h
    simpa [hNe, hzy.symm, hde, hN_yzx, hN_yzy, a, b, c, t, m, n] using h
  -- FPdim formula and Frobenius divisibilities.
  have hFP : FPdim d = 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
    unfold FPdim
    rw [hsum4, hde]
    simp [a, b, c]
  have hdvd_a : a ∣ 1 + a ^ 2 + b ^ 2 + c ^ 2 := hFP ▸ T x
  have hdvd_b : b ∣ 1 + b ^ 2 + a ^ 2 + c ^ 2 := by
    have h := hFP ▸ T y
    rwa [show 1 + a ^ 2 + b ^ 2 + c ^ 2 = 1 + b ^ 2 + a ^ 2 + c ^ 2 by ring] at h
  have hdvd_c : c ∣ 1 + c ^ 2 + a ^ 2 + b ^ 2 := by
    have h := hFP ▸ T z
    rwa [show 1 + a ^ 2 + b ^ 2 + c ^ 2 = 1 + c ^ 2 + a ^ 2 + b ^ 2 by ring] at h
  -- Simplicity bounds and fixed_lt bounds.
  have hpr : 0 < p ∨ 0 < r := nonunit_pair_pos F S hdual (z := z) hx hy hyx cover
  have hqt : 0 < q ∨ 0 < t := by
    have hcov : ∀ i, i = e ∨ i = y ∨ i = x ∨ i = z := fun i =>
      match cover i with
      | Or.inl h => Or.inl h
      | Or.inr (Or.inl h) => Or.inr (Or.inr (Or.inl h))
      | Or.inr (Or.inr (Or.inl h)) => Or.inr (Or.inl h)
      | Or.inr (Or.inr (Or.inr h)) => Or.inr (Or.inr (Or.inr h))
    have h := nonunit_pair_pos F S hdual (z := z) hy hx hyx.symm hcov
    simpa [hN_yyx, t] using h
  have hsm : 0 < s ∨ 0 < m := by
    have hcov : ∀ i, i = e ∨ i = z ∨ i = x ∨ i = y := fun i =>
      match cover i with
      | Or.inl h => Or.inl h
      | Or.inr (Or.inl h) => Or.inr (Or.inr (Or.inl h))
      | Or.inr (Or.inr (Or.inl h)) => Or.inr (Or.inr (Or.inr h))
      | Or.inr (Or.inr (Or.inr h)) => Or.inr (Or.inl h)
    have h := nonunit_pair_pos F S hdual (z := y) hz hx hzx.symm hcov
    simpa [hN_zzx, hN_zzy] using h
  have hqa : q < a := fixed_lt F D S hx hy
  have hsa : s < a := fixed_lt F D S hx hz
  have hpb : p < b := by simpa [hN_yxx] using fixed_lt F D S hy hx
  have hmb : m < b := fixed_lt F D S hy hz
  have hrc : r < c := by simpa [hN_zxx] using fixed_lt F D S hz hx
  have htc : t < c := by simpa [hN_zyy] using fixed_lt F D S hz hy
  -- Apply determinant vanishing to x, y, and z.
  have hqs : n ^ 2 = q * s :=
    det_vanish_aux (D.1 x) (D.1 y) (D.1 z) hqa hsa hpr hExx hExy hExz hdvd_a
  have hpm : n ^ 2 = p * m :=
    det_vanish_aux (D.1 y) (D.1 x) (D.1 z) hpb hmb hqt hEyy
      (by linarith [hExy]) (by linarith [hEyz]) hdvd_b
  have hrt : n ^ 2 = r * t :=
    det_vanish_aux (D.1 z) (D.1 x) (D.1 y) hrc htc hsm hEzz
      (by linarith [hExz]) (by linarith [hEyz]) hdvd_c
  -- Extract the five needed associativity equations.
  have ha1 : p * v + q * u + r * t + 1 = n ^ 2 + p ^ 2 + q ^ 2 := by
    have h := F.assoc x x y y
    rw [hsum4, hsum4] at h
    simp only [hNe, F.unit_left, F.unit_right, hyx.symm, hN_xyx, hN_xzy, hN_zyy,
      ite_true, ite_false] at h
    change 1 * 1 + u * q + p * v + r * t = 0 * 0 + p * p + q * q + n * n at h
    calc p * v + q * u + r * t + 1 = 1 * 1 + u * q + p * v + r * t := by ring
      _ = 0 * 0 + p * p + q * q + n * n := h
      _ = n ^ 2 + p ^ 2 + q ^ 2 := by ring
  have ha2 : m * v + q * s + t * w + 1 = m ^ 2 + n ^ 2 + t ^ 2 := by
    have h := F.assoc y y z z
    rw [hsum4, hsum4] at h
    simp only [hNe, F.unit_left, F.unit_right, hzy.symm, hN_yyx, hN_yzy, hN_yzx, hN_yxz,
      ite_true, ite_false] at h
    change 1 * 1 + q * s + v * m + t * w = 0 * 0 + n * n + t * t + m * m at h
    calc m * v + q * s + t * w + 1 = 1 * 1 + q * s + v * m + t * w := by ring
      _ = 0 * 0 + n * n + t * t + m * m := h
      _ = m ^ 2 + n ^ 2 + t ^ 2 := by ring
  have ha3 : m * p + r * w + s * u + 1 = n ^ 2 + r ^ 2 + s ^ 2 := by
    have h := F.assoc x x z z
    rw [hsum4, hsum4] at h
    simp only [hNe, F.unit_left, F.unit_right, hzx.symm, hN_xzx, hN_xzy,
      ite_true, ite_false] at h
    change 1 * 1 + u * s + p * m + r * w = 0 * 0 + r * r + n * n + s * s at h
    calc m * p + r * w + s * u + 1 = 1 * 1 + u * s + p * m + r * w := by ring
      _ = 0 * 0 + r * r + n * n + s * s := h
      _ = n ^ 2 + r ^ 2 + s ^ 2 := by ring
  have ha4 : m * n + n * p + q * t = n * v + q * r + s * t := by
    have h := F.assoc x y y z
    rw [hsum4, hsum4] at h
    simp only [hNe, F.unit_left, F.unit_right, hyx.symm, hzy.symm, hzx.symm,
      hN_xyx, hN_yyx, hN_zyz, ite_true, ite_false] at h
    change 0 * 0 + p * n + q * t + n * m = 1 * 0 + q * r + v * n + t * s at h
    calc m * n + n * p + q * t = 0 * 0 + p * n + q * t + n * m := by ring
      _ = 1 * 0 + q * r + v * n + t * s := h
      _ = n * v + q * r + s * t := by ring
  have ha6 : m * r + n * u + p * t = n * q + n * s + p * r := by
    have h := F.assoc x x y z
    rw [hsum4, hsum4] at h
    simp only [hNe, F.unit_left, F.unit_right, hyx.symm, hzy.symm, hzx.symm,
      hN_xyx, hN_zyz, ite_true, ite_false] at h
    change 1 * 0 + u * n + p * t + r * m = 0 * 0 + p * r + q * n + n * s at h
    calc m * r + n * u + p * t = 1 * 0 + u * n + p * t + r * m := by ring
      _ = 0 * 0 + p * r + q * n + n * s := h
      _ = n * q + n * s + p * r := by ring
  exact False.elim (no_solution_of_eqs hpr hqt hsm hqs hpm hrt ha1 ha2 ha3 ha4 ha6)

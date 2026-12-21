-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_512085

open OMA.S_mo_512085

namespace Mo512085Proof

section TM2AndEncoding

def maxPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => maxPushes q + 1
  | .peek _ _ q => maxPushes q
  | .pop _ _ q => maxPushes q
  | .load _ q => maxPushes q
  | .branch _ q₁ q₂ => max (maxPushes q₁) (maxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + maxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [Turing.TM2.stepAux, maxPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | peek k' f q ih =>
    simpa [Turing.TM2.stepAux, maxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [Turing.TM2.stepAux, maxPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | load f q ih =>
    simpa [Turing.TM2.stepAux, maxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, maxPushes]
    cases f v
    · simp only [cond_false]
      exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [cond_true]
      exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [Turing.TM2.stepAux, maxPushes]
  | halt =>
    simp [Turing.TM2.stepAux, maxPushes]

def tmMaxPushes (tm : Turing.FinTM2) : ℕ :=
  letI := tm.ΛFin
  (Finset.univ : Finset tm.Λ).sup (fun l => maxPushes (tm.m l))

lemma step_stk_length (tm : Turing.FinTM2) (c c' : tm.Cfg) (hstep : tm.step c = some c') :
    (c'.stk tm.k₁).length ≤ (c.stk tm.k₁).length + tmMaxPushes tm := by
  let _ := tm.ΛFin
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [Turing.FinTM2.step, Turing.TM2.step] at hstep
  | some l₀ =>
    simp only [Turing.FinTM2.step, Turing.TM2.step] at hstep
    injection hstep with hEq
    subst hEq
    have h1 := @stepAux_stk_length tm.K tm.kDecidableEq tm.Γ tm.Λ tm.σ (tm.m l₀) v S tm.k₁
    have h2 : maxPushes (tm.m l₀) ≤ tmMaxPushes tm :=
      Finset.le_sup (f := fun l => maxPushes (tm.m l)) (Finset.mem_univ l₀)
    dsimp only
    omega

lemma iter_step_stk_length (tm : Turing.FinTM2) (n : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some c) = some c') :
    (c'.stk tm.k₁).length ≤ (c.stk tm.k₁).length + n * tmMaxPushes tm := by
  induction n generalizing c' with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hprev : (flip bind tm.step)^[n] (some c) with
    | none =>
      rw [hprev] at h
      simp [flip, Option.bind] at h
    | some c_mid =>
      rw [hprev] at h
      simp only [flip, Option.bind_eq_bind, Option.bind_some] at h
      have h1 := ih c_mid hprev
      have h2 := step_stk_length tm c_mid c' h
      have hmul : (n + 1) * tmMaxPushes tm = n * tmMaxPushes tm + tmMaxPushes tm := by ring
      omega

lemma initList_stk_length (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm l).stk k).length ≤ l.length := by
  simp only [Turing.initList]
  split_ifs with hk
  · subst hk; simp
  · simp

theorem tm2_output_length_bound {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : Turing.TM2ComputableInPolyTime ea eb f) :
    ∃ C : ℕ, ∀ a, (eb (f a)).length ≤ (ea a).length + C * h.time.eval (ea a).length := by
  refine ⟨tmMaxPushes h.tm, fun a => ?_⟩
  have hout := h.outputsFun a
  have heval := hout.evals_in_steps
  simp only [Option.map_some] at heval
  have hlen := iter_step_stk_length h.tm hout.steps _ _ heval
  have hinit : ((Turing.initList h.tm (List.map h.inputAlphabet.invFun (ea a))).stk h.tm.k₁).length ≤
      (ea a).length := by
    have := initList_stk_length h.tm (List.map h.inputAlphabet.invFun (ea a)) h.tm.k₁
    simpa using this
  have hhalt : ((Turing.haltList h.tm (List.map h.outputAlphabet.invFun (eb (f a)))).stk h.tm.k₁).length =
      (eb (f a)).length := by
    simp [Turing.haltList]
  have hsteps : hout.steps * tmMaxPushes h.tm ≤ tmMaxPushes h.tm * h.time.eval (ea a).length := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hout.steps_le_m
  omega

lemma encodeNat_length (n : ℕ) :
    (encodeNat n).length = 2 * (Nat.digits 2 n).length + 1 := by
  simp only [encodeNat, List.length_append, List.length_replicate, List.length_map,
    List.length_cons, List.length_nil]
  omega

lemma encodeNat_length_pos (n : ℕ) : 1 ≤ (encodeNat n).length := by
  rw [encodeNat_length]; omega

lemma digits_two_length_le {n b : ℕ} (h : n < 2 ^ b) : (Nat.digits 2 n).length ≤ b := by
  induction b generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; simp
  | succ b ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.digits_def' (by omega) (by omega)]
      simp only [List.length_cons]
      have hdiv : n / 2 < 2 ^ b := by
        have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
        omega
      have := ih hdiv
      omega

lemma encodeNat_length_le_of_lt {n b : ℕ} (h : n < 2 ^ b) :
    (encodeNat n).length ≤ 2 * b + 1 := by
  rw [encodeNat_length]
  have := digits_two_length_le h
  omega

lemma encodeInt_length_ge_two (z : ℤ) : 2 ≤ (encodeInt z).length := by
  simp only [encodeInt, List.length_cons]
  have := encodeNat_length_pos z.natAbs
  omega

lemma encodeInt_length_le_of_lt {z : ℤ} {b : ℕ} (h : z.natAbs < 2 ^ b) :
    (encodeInt z).length ≤ 2 * b + 2 := by
  simp only [encodeInt, List.length_cons]
  have := encodeNat_length_le_of_lt h
  omega

lemma encodeRat_int_length_le {z : ℤ} {b : ℕ} (h : z.natAbs < 2 ^ b) :
    (encodeRat (z : ℚ)).length ≤ 2 * b + 5 := by
  simp only [encodeRat, List.length_append, Rat.num_intCast, Rat.den_intCast]
  have h1 := encodeInt_length_le_of_lt h
  have h2 : (encodeNat 1).length = 3 := by decide
  omega

lemma encodeRoot_length_pos (r : RootDescription) : 1 ≤ (encodeRoot r).length := by
  simp only [encodeRoot, List.length_append]
  have := encodeNat_length_pos r.coefficients.length
  omega

lemma encodeRoot_length_ge (r : RootDescription) :
    2 * r.coefficients.length ≤ (encodeRoot r).length := by
  simp only [encodeRoot, List.length_append]
  have hflat : 2 * r.coefficients.length ≤ (r.coefficients.map encodeInt).flatten.length := by
    induction r.coefficients with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have hz := encodeInt_length_ge_two z
      omega
  omega

lemma list_length_le_flatten {α : Type*} {L : List (List α)} {x : List α} (hx : x ∈ L) :
    x.length ≤ L.flatten.length := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

lemma encodePlacement_length_ge_of_getElem? {s : PlacementCode} {i : ℕ}
    {c : RootDescription × RootDescription} (h : s[i]? = some c) :
    (encodeRoot c.1).length ≤ (encodePlacement s).length := by
  have hmem : c ∈ s := List.mem_of_getElem? h
  have hmem' : encodeRoot c.1 ++ encodeRoot c.2 ∈ s.map (fun p => encodeRoot p.1 ++ encodeRoot p.2) :=
    List.mem_map.mpr ⟨c, hmem, rfl⟩
  have hle := list_length_le_flatten hmem'
  simp only [encodePlacement, List.length_append] at hle ⊢
  omega

lemma represents_exists_poly {r : RootDescription} {x : ℝ} (hr : Represents r x) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval x p = 0 ∧ p.natDegree ≤ (encodeRoot r).length := by
  rcases hr with ⟨hxIcc, hpeval, huniq⟩
  by_cases hlu : r.lower = r.upper
  · have hx : x = (r.lower : ℝ) := by
      rcases hxIcc with ⟨h1, h2⟩
      rw [← hlu] at h2
      exact le_antisymm h2 h1
    refine ⟨Polynomial.X - Polynomial.C r.lower, Polynomial.X_sub_C_ne_zero _, ?_, ?_⟩
    · simp [hx]
    · rw [Polynomial.natDegree_X_sub_C]
      exact encodeRoot_length_pos r
  · have hlt : r.lower < r.upper := by
      have hle : (r.lower : ℝ) ≤ (r.upper : ℝ) := hxIcc.1.trans hxIcc.2
      exact lt_of_le_of_ne (by exact_mod_cast hle) hlu
    let p : Polynomial ℚ := ∑ j ∈ Finset.range r.coefficients.length,
      Polynomial.monomial j ((r.coefficients[j]?).getD 0 : ℚ)
    have hmap : p.map (algebraMap ℚ ℝ) = ∑ j ∈ Finset.range r.coefficients.length,
        Polynomial.monomial j ((r.coefficients[j]?).getD 0 : ℝ) := by
      simp [p, Polynomial.map_sum, Polynomial.map_monomial]
    have haeval : Polynomial.aeval x p = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap]
      exact hpeval
    have hpne : p ≠ 0 := by
      intro hp0
      have hmap0 : p.map (algebraMap ℚ ℝ) = 0 := by rw [hp0, Polynomial.map_zero]
      rw [hmap] at hmap0
      have hlo : (r.lower : ℝ) = x := huniq (r.lower : ℝ) ⟨le_rfl, by exact_mod_cast hlt.le⟩
        (by rw [hmap0, Polynomial.eval_zero])
      have hhi : (r.upper : ℝ) = x := huniq (r.upper : ℝ) ⟨by exact_mod_cast hlt.le, le_rfl⟩
        (by rw [hmap0, Polynomial.eval_zero])
      have heq : (r.lower : ℝ) = (r.upper : ℝ) := hlo.trans hhi.symm
      exact hlu (by exact_mod_cast heq)
    have hdeg : p.natDegree ≤ r.coefficients.length := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj => ?_⟩
      exact (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range.mp hj).le
    refine ⟨p, hpne, haeval, hdeg.trans ?_⟩
    have := encodeRoot_length_ge r
    omega

end TM2AndEncoding

section SqIndepAndBesicovitch

def SqIndep {m : ℕ} (N : Fin m → ℕ) : Prop :=
  ∀ S : Finset (Fin m), S.Nonempty → ¬ ∃ q : ℚ, q ^ 2 = ∏ j ∈ S, (N j : ℚ)

lemma isSquare_nat_of_rat {n : ℕ} {q : ℚ} (h : q ^ 2 = (n : ℚ)) : ∃ m : ℕ, m ^ 2 = n := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow] at h
    exact (div_eq_iff (pow_ne_zero 2 hden)).mp h
  have hint : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hnat : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((n * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, hint]
    exact_mod_cast h1
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := by
    refine ⟨n * q.den, ?_⟩
    rw [hnat]; ring
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  refine ⟨q.num.natAbs, ?_⟩
  rw [hden1] at hnat
  simpa using hnat

lemma nat_sq_of_coprime_mul_sq {u₁ u₂ v : ℕ} (hcop : Nat.Coprime u₁ u₂) (h : u₁ * u₂ = v ^ 2) :
    ∃ y₁ : ℕ, y₁ ^ 2 = u₁ := by
  by_cases hu : u₁ = 0
  · exact ⟨0, by simp [hu]⟩
  · set y₁ := Nat.gcd u₁ v
    have hy₁_pos : 0 < y₁ := Nat.gcd_pos_of_pos_left v (Nat.pos_of_ne_zero hu)
    rcases Nat.gcd_dvd_left u₁ v with ⟨r, hr⟩
    rcases Nat.gcd_dvd_right u₁ v with ⟨s, hs⟩
    have hcop_rs : Nat.Coprime r s := by
      have h1 := Nat.coprime_div_gcd_div_gcd hy₁_pos (m := u₁) (n := v)
      have hr' : u₁ / y₁ = r := by rw [hr, Nat.mul_div_cancel_left _ hy₁_pos]
      have hs' : v / y₁ = s := by rw [hs, Nat.mul_div_cancel_left _ hy₁_pos]
      rwa [hr', hs'] at h1
    have hmul : r * u₂ = y₁ * s ^ 2 := by
      have h1 : y₁ * (r * u₂) = y₁ * (y₁ * s ^ 2) := by
        calc y₁ * (r * u₂) = (y₁ * r) * u₂ := by ring
          _ = u₁ * u₂ := by rw [← hr]
          _ = v ^ 2 := h
          _ = (y₁ * s) ^ 2 := by rw [hs]
          _ = y₁ * (y₁ * s ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hy₁_pos h1
    have hr_dvd : r ∣ y₁ := by
      have hd : r ∣ y₁ * s ^ 2 := ⟨u₂, hmul.symm⟩
      exact (hcop_rs.pow_right 2).dvd_of_dvd_mul_right hd
    have hy_dvd : y₁ ∣ r := by
      have hd : y₁ ∣ r * u₂ := ⟨s ^ 2, hmul⟩
      have hcop_yu : Nat.Coprime y₁ u₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_left u₁ v)
      exact hcop_yu.dvd_of_dvd_mul_right hd
    have hEq : r = y₁ := Nat.dvd_antisymm hr_dvd hy_dvd
    refine ⟨y₁, ?_⟩
    rw [hr, hEq]; ring

lemma not_same_sq_class {A M t₁ t₂ : ℕ} (hM : M ^ 2 < 2 * A) (ht₁ : 1 ≤ t₁) (h12 : t₁ < t₂)
    (ht₂ : t₂ ≤ M) :
    ¬ ∃ q : ℚ, q ^ 2 = ((A ^ 2 + t₁ ^ 2 : ℕ) : ℚ) * ((A ^ 2 + t₂ ^ 2 : ℕ) : ℚ) := by
  rintro ⟨q, hq⟩
  have hq' : q ^ 2 = (((A ^ 2 + t₁ ^ 2) * (A ^ 2 + t₂ ^ 2) : ℕ) : ℚ) := by
    rw [Nat.cast_mul]; exact hq
  rcases isSquare_nat_of_rat hq' with ⟨w, hw⟩
  set n₁ := A ^ 2 + t₁ ^ 2
  set n₂ := A ^ 2 + t₂ ^ 2
  set d := Nat.gcd n₁ n₂
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n₂ (by positivity)
  have hu₁ : d * (n₁ / d) = n₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)
  have hu₂ : d * (n₂ / d) = n₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)
  set u₁ := n₁ / d
  set u₂ := n₂ / d
  have hcop : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hwd : d ∣ w := by
    have hd2 : d ^ 2 ∣ w ^ 2 := by
      refine ⟨u₁ * u₂, ?_⟩
      calc w ^ 2 = n₁ * n₂ := hw
        _ = (d * u₁) * (d * u₂) := by rw [← hu₁, ← hu₂]
        _ = d ^ 2 * (u₁ * u₂) := by ring
    exact (Nat.pow_dvd_pow_iff (by omega)).mp hd2
  rcases hwd with ⟨v, rfl⟩
  have huv : u₁ * u₂ = v ^ 2 := by
    have hmul : d ^ 2 * (u₁ * u₂) = d ^ 2 * v ^ 2 := by
      calc d ^ 2 * (u₁ * u₂) = (d * u₁) * (d * u₂) := by ring
        _ = n₁ * n₂ := by rw [hu₁, hu₂]
        _ = (d * v) ^ 2 := hw.symm
        _ = d ^ 2 * v ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hd_pos 2) hmul
  rcases nat_sq_of_coprime_mul_sq hcop huv with ⟨y₁, hy₁⟩
  rcases nat_sq_of_coprime_mul_sq hcop.symm (by rw [mul_comm]; exact huv) with ⟨y₂, hy₂⟩
  have hn₁ : n₁ = d * y₁ ^ 2 := by rw [← hu₁, hy₁]
  have hn₂ : n₂ = d * y₂ ^ 2 := by rw [← hu₂, hy₂]
  have hn_lt : n₁ < n₂ := by
    have : t₁ ^ 2 < t₂ ^ 2 := Nat.pow_lt_pow_left h12 (by omega)
    omega
  have hy_lt : y₁ < y₂ := by
    by_contra hle
    push Not at hle
    have : d * y₂ ^ 2 ≤ d * y₁ ^ 2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hle 2)
    omega
  have hdiff_ge : 2 * d * y₁ ≤ n₂ - n₁ := by
    have hy2 : y₁ + 1 ≤ y₂ := hy_lt
    have hsq : (y₁ + 1) ^ 2 ≤ y₂ ^ 2 := Nat.pow_le_pow_left hy2 2
    have hsq_exp : (y₁ + 1) ^ 2 = y₁ ^ 2 + 2 * y₁ + 1 := by ring
    have h1 : d * (2 * y₁ + 1) ≤ d * (y₂ ^ 2 - y₁ ^ 2) := by
      apply Nat.mul_le_mul_left
      omega
    have h2 : d * (y₂ ^ 2 - y₁ ^ 2) = n₂ - n₁ := by
      rw [hn₂, hn₁, Nat.mul_sub]
    have h3 : 2 * d * y₁ ≤ d * (2 * y₁ + 1) := by nlinarith
    omega
  have hdiff_sq : (2 * A) ^ 2 ≤ (n₂ - n₁) ^ 2 := by
    have h1 : 4 * A ^ 2 ≤ 4 * d * n₁ := by
      have : A ^ 2 ≤ n₁ := by omega
      have h4 : 4 * A ^ 2 ≤ 4 * n₁ := by omega
      have hd1 : 1 ≤ d := hd_pos
      nlinarith
    have h2 : 4 * d * n₁ = (2 * d * y₁) ^ 2 := by rw [hn₁]; ring
    have h3 : (2 * d * y₁) ^ 2 ≤ (n₂ - n₁) ^ 2 := Nat.pow_le_pow_left hdiff_ge 2
    nlinarith
  have hdiff_ge2A : 2 * A ≤ n₂ - n₁ := by
    by_contra hlt
    push Not at hlt
    have : (n₂ - n₁) ^ 2 < (2 * A) ^ 2 := Nat.pow_lt_pow_left hlt (by omega)
    omega
  have hdiff_lt : n₂ - n₁ < M ^ 2 := by
    have ht1_pos : 0 < t₁ ^ 2 := by positivity
    have ht2_le : t₂ ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left ht₂ 2
    omega
  omega

lemma not_sq_self {A M t : ℕ} (hM : M ^ 2 < 2 * A) (ht₁ : 1 ≤ t) (ht₂ : t ≤ M) :
    ¬ ∃ q : ℚ, q ^ 2 = ((A ^ 2 + t ^ 2 : ℕ) : ℚ) := by
  rintro ⟨q, hq⟩
  rcases isSquare_nat_of_rat hq with ⟨y, hy⟩
  have hgt : A < y := by
    by_contra hle
    push Not at hle
    have : y ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hle 2
    have : 0 < t ^ 2 := by positivity
    omega
  have hge : (A + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hgt 2
  have ht2 : t ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left ht₂ 2
  nlinarith

lemma exists_sqIndep_fin {k A M : ℕ} (hM_eq : M = 2 ^ k) (hA : M ^ 2 < 2 * A) :
    ∀ r ≤ k, ∃ f : Fin r → ℕ, (∀ i, 1 ≤ f i ∧ f i ≤ M) ∧ SqIndep (fun i => A ^ 2 + (f i) ^ 2) := by
  classical
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun S hS => ?_⟩
    rcases hS with ⟨i, _⟩
    exact Fin.elim0 i
  | succ r ih =>
    intro hr
    rcases ih (by omega) with ⟨f, hf_bnd, hf_ind⟩
    let bad : Finset ℕ := (Finset.Icc 1 M).filter (fun t =>
      ∃ S : Finset (Fin r), ∃ q : ℚ,
        q ^ 2 = ((A ^ 2 + t ^ 2 : ℕ) : ℚ) * ∏ j ∈ S, ((A ^ 2 + (f j) ^ 2 : ℕ) : ℚ))
    have hbad_card : bad.card ≤ (Finset.univ : Finset (Finset (Fin r))).card := by
      have hsub : ∀ t ∈ bad, ∃ S ∈ (Finset.univ : Finset (Finset (Fin r))),
          ∃ q : ℚ, q ^ 2 = ((A ^ 2 + t ^ 2 : ℕ) : ℚ) * ∏ j ∈ S, ((A ^ 2 + (f j) ^ 2 : ℕ) : ℚ) := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨S, hq⟩
        exact ⟨S, Finset.mem_univ S, hq⟩
      choose g _ hg using hsub
      refine Finset.card_le_card_of_injOn (fun t => if ht : t ∈ bad then g t ht else ∅)
        (fun _ _ => Finset.mem_univ _) ?_
      intro t₁ ht₁ t₂ ht₂ hEq
      have ht₁' : t₁ ∈ bad := ht₁
      have ht₂' : t₂ ∈ bad := ht₂
      dsimp only at hEq
      rw [dif_pos ht₁', dif_pos ht₂'] at hEq
      by_contra hne
      rcases hg t₁ ht₁' with ⟨q₁, hq₁⟩
      rcases hg t₂ ht₂' with ⟨q₂, hq₂⟩
      rw [hEq] at hq₁
      set P : ℚ := ∏ j ∈ g t₂ ht₂', ((A ^ 2 + (f j) ^ 2 : ℕ) : ℚ)
      have hP_pos : 0 < P := by
        apply Finset.prod_pos
        intro j _
        have : 1 ≤ f j := (hf_bnd j).1
        positivity
      have hprod : ((q₁ * q₂) / P) ^ 2 =
          ((A ^ 2 + t₁ ^ 2 : ℕ) : ℚ) * ((A ^ 2 + t₂ ^ 2 : ℕ) : ℚ) := by
        rw [div_pow, mul_pow, hq₁, hq₂]
        field_simp [hP_pos.ne']
      have ht₁_bnd := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₁').1
      have ht₂_bnd := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₂').1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_same_sq_class hA ht₁_bnd.1 hlt ht₂_bnd.2 ⟨(q₁ * q₂) / P, hprod⟩
      · exact not_same_sq_class hA ht₂_bnd.1 hgt ht₁_bnd.2
          ⟨(q₁ * q₂) / P, by rw [hprod, mul_comm]⟩
    have hcard_lt : bad.card < (Finset.Icc 1 M).card := by
      have h1 : (Finset.univ : Finset (Finset (Fin r))).card = 2 ^ r := by simp
      have h2 : (Finset.Icc 1 M).card = M := by simp
      have h3 : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hex : ∃ t ∈ Finset.Icc 1 M, t ∉ bad := by
      by_contra hall
      push Not at hall
      have hle : (Finset.Icc 1 M).card ≤ bad.card := Finset.card_le_card hall
      omega
    rcases hex with ⟨t, ht_icc, ht_not_bad⟩
    have ht_bnd := Finset.mem_Icc.mp ht_icc
    let f' : Fin (r + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) f t
    refine ⟨f', ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [f'] using ht_bnd
      · simpa [f'] using hf_bnd j
    · intro S hS
      by_cases hlast : Fin.last r ∈ S
      · let S' : Finset (Fin r) := Finset.univ.filter (fun j => j.castSucc ∈ S)
        have hprod : ∏ i ∈ S, ((A ^ 2 + (f' i) ^ 2 : ℕ) : ℚ) =
            ((A ^ 2 + t ^ 2 : ℕ) : ℚ) * ∏ j ∈ S', ((A ^ 2 + (f j) ^ 2 : ℕ) : ℚ) := by
          rw [← Finset.mul_prod_erase _ _ hlast]
          congr 1
          · simp [f']
          · refine (Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_).symm
            · intro j hj
              exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ h; exact Fin.castSucc_inj.mp h
            · intro i hi
              rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
              refine ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simpa [Fin.castSucc_castPred] using hiS
              · exact Fin.castSucc_castPred i hne
            · intro j _; simp [f']
        rw [hprod]
        intro hq
        exact ht_not_bad (Finset.mem_filter.mpr ⟨ht_icc, S', hq⟩)
      · let S' : Finset (Fin r) := Finset.univ.filter (fun j => j.castSucc ∈ S)
        have hS'_ne : S'.Nonempty := by
          rcases hS with ⟨i, hiS⟩
          have hne : i ≠ Fin.last r := fun heq => hlast (heq ▸ hiS)
          exact ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩⟩
        have hprod : ∏ i ∈ S, ((A ^ 2 + (f' i) ^ 2 : ℕ) : ℚ) =
            ∏ j ∈ S', ((A ^ 2 + (f j) ^ 2 : ℕ) : ℚ) := by
          refine (Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_).symm
          · intro j hj; exact (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.castSucc_inj.mp h
          · intro i hiS
            have hne : i ≠ Fin.last r := fun heq => hlast (heq ▸ hiS)
            exact ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩,
              Fin.castSucc_castPred i hne⟩
          · intro j _; simp [f']
        rw [hprod]
        exact hf_ind S' hS'_ne

lemma exists_strictMono_sqIndep (k : ℕ) :
    let M := 2 ^ k
    let A := 1000 * (k + 1) ^ 2 * M ^ 2
    ∃ t : Fin k → ℕ, StrictMono t ∧ (∀ i, 1 ≤ t i ∧ t i ≤ M) ∧
      SqIndep (fun i => A ^ 2 + (t i) ^ 2) := by
  intro M A
  have hA : M ^ 2 < 2 * A := by
    have hM : 1 ≤ M := Nat.one_le_pow k 2 (by omega)
    have hk : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have : M ^ 2 ≤ (k + 1) ^ 2 * M ^ 2 := Nat.le_mul_of_pos_left _ hk
    dsimp only [A]
    nlinarith
  rcases exists_sqIndep_fin (k := k) (A := A) (M := M) rfl hA k le_rfl with ⟨f, hf_bnd, hf_ind⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hpair : ({i, j} : Finset (Fin k)).Nonempty := ⟨i, by simp⟩
    have hprod : ∏ x ∈ ({i, j} : Finset (Fin k)), ((A ^ 2 + (f x) ^ 2 : ℕ) : ℚ) =
        (((A ^ 2 + (f i) ^ 2 : ℕ) : ℚ)) ^ 2 := by
      rw [Finset.prod_pair hne, hij]; ring
    exact hf_ind {i, j} hpair ⟨((A ^ 2 + (f i) ^ 2 : ℕ) : ℚ), hprod.symm⟩
  let img : Finset ℕ := Finset.univ.image f
  have hcard : img.card = k := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  let emb : Fin k ↪o ℕ := img.orderEmbOfFin hcard
  refine ⟨fun i => emb i, emb.strictMono, ?_, ?_⟩
  · intro i
    dsimp only
    have hmem : emb i ∈ img := Finset.orderEmbOfFin_mem img hcard i
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [← hj]
    exact hf_bnd j
  · intro S hS
    have hmem : ∀ i : Fin k, ∃ j : Fin k, f j = emb i := by
      intro i
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hcard i) with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    choose g hg using hmem
    have hginj : Function.Injective g := by
      intro i₁ i₂ hEq
      have : emb i₁ = emb i₂ := by rw [← hg i₁, ← hg i₂, hEq]
      exact emb.injective this
    let S' : Finset (Fin k) := S.image g
    have hS'_ne : S'.Nonempty := hS.image g
    have hprod : ∏ i ∈ S, ((A ^ 2 + (emb i) ^ 2 : ℕ) : ℚ) =
        ∏ j ∈ S', ((A ^ 2 + (f j) ^ 2 : ℕ) : ℚ) := by
      rw [Finset.prod_image (fun i₁ _ i₂ _ h => hginj h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hg i]
    rw [hprod]
    exact hf_ind S' hS'_ne

def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_mul (b₁ b₂ : Bool) : boolSign b₁ * boolSign b₂ = boolSign (b₁ == b₂) := by
  cases b₁ <;> cases b₂ <;> norm_num [boolSign]

lemma boolSign_true : boolSign true = 1 := rfl
lemma boolSign_false : boolSign false = -1 := rfl

lemma besicovitch_automorphisms :
    ∀ (m : ℕ) (N : Fin m → ℕ), (∀ j, 0 < N j) → SqIndep N →
      let E : IntermediateField ℚ ℝ :=
        IntermediateField.adjoin ℚ (Set.range fun j : Fin m => Real.sqrt (N j))
      ∃ τ : (Fin m → Bool) → (E ≃ₐ[ℚ] E),
        (∀ ε j, (τ ε ⟨Real.sqrt (N j),
            IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ : ℝ) =
            boolSign (ε j) * Real.sqrt (N j)) ∧
        (∀ x : E, (∀ ε, τ ε x = x) → ∃ q : ℚ, (x : ℝ) = q) := by
  intro m
  induction m with
  | zero =>
    intro N _ _ E
    refine ⟨fun _ => AlgEquiv.refl, fun _ j => Fin.elim0 j, ?_⟩
    intro x _
    have hE : E = ⊥ := by
      dsimp only [E]
      have : Set.range (fun j : Fin 0 => Real.sqrt (N j)) = ∅ := by
        ext y; simp
      rw [this, IntermediateField.adjoin_empty]
    have hx : (x : ℝ) ∈ (⊥ : IntermediateField ℚ ℝ) := hE ▸ x.2
    rcases IntermediateField.mem_bot.mp hx with ⟨q, hq⟩
    exact ⟨q, hq.symm⟩
  | succ m ih =>
    intro N hNpos hInd E
    let N' : Fin m → ℕ := fun j => N j.castSucc
    have hN'pos : ∀ j, 0 < N' j := fun j => hNpos j.castSucc
    have hN'ind : SqIndep N' := by
      intro S hS
      let S' : Finset (Fin (m + 1)) := S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩
      have hS'_ne : S'.Nonempty := hS.map
      have hprod : ∏ j ∈ S', (N j : ℚ) = ∏ j ∈ S, (N' j : ℚ) := by
        simp [S', N']
      rw [← hprod]
      exact hInd S' hS'_ne
    let E' : IntermediateField ℚ ℝ :=
      IntermediateField.adjoin ℚ (Set.range fun j : Fin m => Real.sqrt (N' j))
    rcases ih N' hN'pos hN'ind with ⟨τ', hτ'_gen, hτ'_fix⟩
    let r : ℝ := Real.sqrt (N (Fin.last m))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hNpos (Fin.last m)))
    have hr_sq : r ^ 2 = (N (Fin.last m) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    -- Helper: two automorphisms of E' agreeing on generators are equal
    have hτ'_ext : ∀ (f g : E' ≃ₐ[ℚ] E'),
        (∀ j : Fin m, f ⟨Real.sqrt (N' j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ =
          g ⟨Real.sqrt (N' j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩) → f = g := by
      intro f g hfg
      let eqF : IntermediateField ℚ ℝ := {
        carrier := {x : ℝ | ∃ hx : x ∈ E', f ⟨x, hx⟩ = g ⟨x, hx⟩}
        mul_mem' := by
          rintro _ _ ⟨hx, hfx⟩ ⟨hy, hfy⟩
          refine ⟨E'.mul_mem hx hy, ?_⟩
          have h1 : (⟨_ * _, E'.mul_mem hx hy⟩ : E') = ⟨_, hx⟩ * ⟨_, hy⟩ := rfl
          rw [h1, map_mul, map_mul, hfx, hfy]
        one_mem' := ⟨E'.one_mem, by change f 1 = g 1; simp⟩
        add_mem' := by
          rintro _ _ ⟨hx, hfx⟩ ⟨hy, hfy⟩
          refine ⟨E'.add_mem hx hy, ?_⟩
          have h1 : (⟨_ + _, E'.add_mem hx hy⟩ : E') = ⟨_, hx⟩ + ⟨_, hy⟩ := rfl
          rw [h1, map_add, map_add, hfx, hfy]
        zero_mem' := ⟨E'.zero_mem, by change f 0 = g 0; simp⟩
        algebraMap_mem' := fun q => ⟨E'.algebraMap_mem q, by
          change f (algebraMap ℚ E' q) = g (algebraMap ℚ E' q)
          rw [AlgEquiv.commutes, AlgEquiv.commutes]⟩
        inv_mem' := by
          rintro _ ⟨hx, hfx⟩
          refine ⟨E'.inv_mem hx, ?_⟩
          have h1 : (⟨_⁻¹, E'.inv_mem hx⟩ : E') = (⟨_, hx⟩ : E')⁻¹ := rfl
          rw [h1, map_inv₀, map_inv₀, hfx]
      }
      have hle : E' ≤ eqF := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨j, rfl⟩
        exact ⟨IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, hfg j⟩
      apply AlgEquiv.ext
      intro ⟨x, hx⟩
      rcases hle hx with ⟨_, hEq⟩
      exact hEq
    have hτ'_comp : ∀ ε₁ ε₂ : Fin m → Bool,
        (τ' ε₁).trans (τ' ε₂) = τ' (fun j => ε₁ j == ε₂ j) := by
      intro ε₁ ε₂
      apply hτ'_ext
      intro j
      apply Subtype.ext
      have h1 := hτ'_gen ε₁ j
      have h2 := hτ'_gen ε₂ j
      have h3 := hτ'_gen (fun j => ε₁ j == ε₂ j) j
      let gen : E' := ⟨Real.sqrt (N' j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
      have hy : τ' ε₁ gen = if ε₁ j then gen else -gen := by
        apply Subtype.ext
        cases hb : ε₁ j <;> simp [gen, hb, boolSign] at h1 ⊢ <;> linarith
      simp only [AlgEquiv.trans_apply]
      change (τ' ε₂ (τ' ε₁ gen) : ℝ) = (τ' (fun j => ε₁ j == ε₂ j) gen : ℝ)
      rw [hy, h3]
      cases hb : ε₁ j
      · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, IntermediateField.coe_neg]
        rw [h2]
        cases ε₂ j <;> simp [boolSign]
      · simp only [↓reduceIte]
        rw [h2]
        cases ε₂ j <;> simp [boolSign]
    have hτ'_id : τ' (fun _ => true) = AlgEquiv.refl := by
      apply hτ'_ext
      intro j
      apply Subtype.ext
      simpa [boolSign] using hτ'_gen (fun _ => true) j
    -- Step A: r ∉ E'
    have hr_not_mem : r ∉ E' := by
      intro hrE
      let rE : E' := ⟨r, hrE⟩
      have hrE_sq : ∀ ε, (τ' ε rE : ℝ) = r ∨ (τ' ε rE : ℝ) = -r := by
        intro ε
        have hsq : ((τ' ε rE : ℝ)) ^ 2 = r ^ 2 := by
          have h1 : (τ' ε (rE ^ 2) : ℝ) = (τ' ε rE : ℝ) ^ 2 := by
            rw [map_pow]; rfl
          have h2 : rE ^ 2 = algebraMap ℚ E' (N (Fin.last m) : ℚ) := by
            apply Subtype.ext
            change r ^ 2 = ((N (Fin.last m) : ℚ) : ℝ)
            rw [hr_sq]; norm_cast
          rw [← h1, h2, AlgEquiv.commutes]
          change ((N (Fin.last m) : ℚ) : ℝ) = r ^ 2
          rw [hr_sq]; norm_cast
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      let flip (j : Fin m) : Fin m → Bool := Function.update (fun _ => true) j false
      let S : Finset (Fin m) := Finset.univ.filter (fun j => (τ' (flip j) rE : ℝ) = -r)
      let pS : E' := ∏ j ∈ S, ⟨Real.sqrt (N' j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
      have hpS_ne : pS ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _ h0
        have hval : Real.sqrt (N' j) = 0 := congrArg Subtype.val h0
        have hpos : 0 < Real.sqrt (N' j) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN'pos j))
        linarith
      let u : E' := rE * pS⁻¹
      have hflip_pS : ∀ j : Fin m, (τ' (flip j) pS : ℝ) =
          (if j ∈ S then -1 else 1) * (pS : ℝ) := by
        intro j
        have hmap : (τ' (flip j) pS : ℝ) =
            ∏ i ∈ S, boolSign (flip j i) * Real.sqrt (N' i) := by
          change ((τ' (flip j) (∏ i ∈ S, _)) : ℝ) = _
          rw [map_prod]
          push_cast
          refine Finset.prod_congr rfl fun i _ => hτ'_gen (flip j) i
        rw [hmap, Finset.prod_mul_distrib]
        have hprod_pS : (pS : ℝ) = ∏ i ∈ S, Real.sqrt (N' i) := by
          dsimp only [pS]; push_cast; rfl
        rw [← hprod_pS]
        congr 1
        by_cases hjS : j ∈ S
        · rw [if_pos hjS, ← Finset.mul_prod_erase _ _ hjS]
          have h1 : boolSign (flip j j) = -1 := by simp [flip, boolSign]
          have h2 : ∏ i ∈ S.erase j, boolSign (flip j i) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [flip, hne, boolSign]
          rw [h1, h2, mul_one]
        · rw [if_neg hjS]
          apply Finset.prod_eq_one
          intro i hi
          have hne : i ≠ j := fun heq => hjS (heq ▸ hi)
          simp [flip, hne, boolSign]
      have hflip_u : ∀ j : Fin m, τ' (flip j) u = u := by
        intro j
        apply Subtype.ext
        have hu : (τ' (flip j) u : ℝ) = (τ' (flip j) rE : ℝ) * (τ' (flip j) pS : ℝ)⁻¹ := by
          dsimp only [u]
          rw [map_mul, map_inv₀]
          rfl
        rw [hu, hflip_pS j]
        by_cases hjS : j ∈ S
        · have hrj : (τ' (flip j) rE : ℝ) = -r := (Finset.mem_filter.mp hjS).2
          rw [if_pos hjS, hrj]
          change -r * (-1 * (pS : ℝ))⁻¹ = r * (pS : ℝ)⁻¹
          ring
        · have hrj : (τ' (flip j) rE : ℝ) = r := by
            rcases hrE_sq (flip j) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩) hjS
          rw [if_neg hjS, hrj]
          change r * (1 * (pS : ℝ))⁻¹ = r * (pS : ℝ)⁻¹
          ring
      have hall_u : ∀ ε : Fin m → Bool, τ' ε u = u := by
        -- Induct on the number of false entries of ε
        suffices ∀ (n : ℕ) (ε : Fin m → Bool),
            (Finset.univ.filter (fun j => ε j = false)).card = n → τ' ε u = u by
          intro ε; exact this _ ε rfl
        intro n
        induction n with
        | zero =>
          intro ε hcard
          have htrue : ε = fun _ => true := by
            ext j
            by_contra hne
            have hf : ε j = false := by cases h : ε j <;> simp_all
            have hj : j ∈ Finset.univ.filter (fun j => ε j = false) := by simp [hf]
            have : 0 < (Finset.univ.filter (fun j => ε j = false)).card :=
              Finset.card_pos.mpr ⟨j, hj⟩
            omega
          rw [htrue, hτ'_id]; rfl
        | succ n ihn =>
          intro ε hcard
          have hne : (Finset.univ.filter (fun j => ε j = false)).Nonempty :=
            Finset.card_pos.mp (by omega)
          rcases hne with ⟨j₀, hj₀⟩
          have hj₀_f : ε j₀ = false := (Finset.mem_filter.mp hj₀).2
          let ε' : Fin m → Bool := Function.update ε j₀ true
          have hcomp : (fun j => ε' j == flip j₀ j) = ε := by
            ext j
            by_cases hj : j = j₀
            · subst hj; simp [ε', flip, hj₀_f]
            · simp [ε', flip, hj]
          have hcard' : (Finset.univ.filter (fun j => ε' j = false)).card = n := by
            have hset : Finset.univ.filter (fun j => ε' j = false) =
                (Finset.univ.filter (fun j => ε j = false)).erase j₀ := by
              ext j
              by_cases hj : j = j₀
              · subst hj; simp [ε']
              · simp [ε', hj]
            rw [hset, Finset.card_erase_of_mem hj₀, hcard]
            omega
          have h1 := ihn ε' hcard'
          have h2 : τ' ε u = τ' (flip j₀) (τ' ε' u) := by
            rw [← hcomp, ← hτ'_comp]
            rfl
          rw [h2, h1, hflip_u j₀]
      rcases hτ'_fix u hall_u with ⟨q, hq⟩
      have hsq_real : ((q * ∏ j ∈ S, (N' j : ℚ) : ℚ) : ℝ) ^ 2 =
          (((N (Fin.last m) : ℚ) * ∏ j ∈ S, (N' j : ℚ) : ℚ) : ℝ) := by
        have hpS_val : (pS : ℝ) = ∏ j ∈ S, Real.sqrt (N' j) := by dsimp only [pS]; push_cast; rfl
        have hpS_sq : (pS : ℝ) ^ 2 = ∏ j ∈ S, (N' j : ℝ) := by
          rw [hpS_val, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ => Real.sq_sqrt (Nat.cast_nonneg _)
        have hq_eq : (q : ℝ) * (pS : ℝ) = r := by
          have hpS_ne' : (pS : ℝ) ≠ 0 := by exact_mod_cast hpS_ne
          have : (u : ℝ) = r * (pS : ℝ)⁻¹ := rfl
          rw [← hq, this]
          field_simp [hpS_ne']
        have hq_sq : (q : ℝ) ^ 2 * (∏ j ∈ S, (N' j : ℝ)) = (N (Fin.last m) : ℝ) := by
          rw [← hpS_sq, ← mul_pow, hq_eq, hr_sq]
        push_cast
        rw [mul_pow]
        calc (q : ℝ) ^ 2 * (∏ j ∈ S, (N' j : ℝ)) ^ 2
            = ((q : ℝ) ^ 2 * (∏ j ∈ S, (N' j : ℝ))) * (∏ j ∈ S, (N' j : ℝ)) := by ring
          _ = (N (Fin.last m) : ℝ) * ∏ j ∈ S, (N' j : ℝ) := by rw [hq_sq]
      have hsq_rat : (q * ∏ j ∈ S, (N' j : ℚ)) ^ 2 =
          (N (Fin.last m) : ℚ) * ∏ j ∈ S, (N' j : ℚ) := by
        exact_mod_cast hsq_real
      let T : Finset (Fin (m + 1)) :=
        insert (Fin.last m) (S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
      have hT_prod : ∏ i ∈ T, (N i : ℚ) = (N (Fin.last m) : ℚ) * ∏ j ∈ S, (N' j : ℚ) := by
        have hnot : Fin.last m ∉ S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
          simp [Fin.castSucc_ne_last]
        rw [Finset.prod_insert hnot]
        simp [N']
      exact hInd T (Finset.insert_nonempty _ _) ⟨q * ∏ j ∈ S, (N' j : ℚ), hsq_rat.trans hT_prod.symm⟩
    -- Step B: E' ≤ E, and every x ∈ E has unique form a + b * r with a, b ∈ E'
    have hE'leE : E' ≤ E := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨j.castSucc, rfl⟩
    have hrE : r ∈ E := IntermediateField.subset_adjoin ℚ _ ⟨Fin.last m, rfl⟩
    have hrep_uniq : ∀ a₁ b₁ a₂ b₂ : E',
        (a₁ : ℝ) + (b₁ : ℝ) * r = (a₂ : ℝ) + (b₂ : ℝ) * r → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ b₁ a₂ b₂ heq
      have hb : b₁ = b₂ := by
        by_contra hne
        have hsub_ne : (b₁ : ℝ) - (b₂ : ℝ) ≠ 0 := by
          intro h0; exact hne (Subtype.ext (sub_eq_zero.mp h0))
        have hr_eq : r = ((a₂ - a₁) * (b₁ - b₂)⁻¹ : E') := by
          change r = ((a₂ : ℝ) - (a₁ : ℝ)) * ((b₁ : ℝ) - (b₂ : ℝ))⁻¹
          field_simp [hsub_ne]
          linarith
        exact hr_not_mem (hr_eq ▸ ((a₂ - a₁) * (b₁ - b₂)⁻¹ : E').2)
      subst hb
      exact ⟨Subtype.ext (by linarith), rfl⟩
    have hrep_exists : ∀ x : E, ∃ a b : E', (x : ℝ) = (a : ℝ) + (b : ℝ) * r := by
      -- Build the intermediate field K = {a + b * r | a, b ∈ E'}
      let K : IntermediateField ℚ ℝ := {
        carrier := {x : ℝ | ∃ a b : E', x = (a : ℝ) + (b : ℝ) * r}
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ + algebraMap ℚ E' (N (Fin.last m) : ℚ) * (b₁ * b₂),
            a₁ * b₂ + b₁ * a₂, ?_⟩
          change ((a₁ : ℝ) + (b₁ : ℝ) * r) * ((a₂ : ℝ) + (b₂ : ℝ) * r) =
            ((a₁ : ℝ) * (a₂ : ℝ) + ((N (Fin.last m) : ℚ) : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ))) +
            ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * r
          have : ((N (Fin.last m) : ℚ) : ℝ) = r ^ 2 := by rw [hr_sq]; norm_cast
          rw [this]; ring
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        algebraMap_mem' := fun q => ⟨algebraMap ℚ E' q, 0, by simp⟩
        inv_mem' := by
          rintro x ⟨a, b, rfl⟩
          by_cases hx : (a : ℝ) + (b : ℝ) * r = 0
          · rw [hx, inv_zero]; exact ⟨0, 0, by simp⟩
          · let denom : E' := a ^ 2 - algebraMap ℚ E' (N (Fin.last m) : ℚ) * b ^ 2
            have hdenom_ne : (denom : ℝ) ≠ 0 := by
              intro hd0
              have hval : (a : ℝ) ^ 2 - (N (Fin.last m) : ℝ) * (b : ℝ) ^ 2 = 0 := by
                simpa [denom] using hd0
              have hprod : ((a : ℝ) + (b : ℝ) * r) * ((a : ℝ) - (b : ℝ) * r) = 0 := by
                calc ((a : ℝ) + (b : ℝ) * r) * ((a : ℝ) - (b : ℝ) * r)
                    = (a : ℝ) ^ 2 - r ^ 2 * (b : ℝ) ^ 2 := by ring
                  _ = (a : ℝ) ^ 2 - (N (Fin.last m) : ℝ) * (b : ℝ) ^ 2 := by rw [hr_sq]
                  _ = 0 := hval
              rcases mul_eq_zero.mp hprod with h1 | h2
              · exact hx h1
              · by_cases hb0 : (b : ℝ) = 0
                · have ha0 : (a : ℝ) = 0 := by rw [hb0] at h2; linarith
                  exact hx (by rw [ha0, hb0]; ring)
                · have hr_eq : r = (a * b⁻¹ : E') := by
                    change r = (a : ℝ) * (b : ℝ)⁻¹
                    field_simp [hb0]; linarith
                  exact hr_not_mem (hr_eq ▸ (a * b⁻¹ : E').2)
            refine ⟨a * denom⁻¹, (-b) * denom⁻¹, ?_⟩
            change ((a : ℝ) + (b : ℝ) * r)⁻¹ =
              (a : ℝ) * (denom : ℝ)⁻¹ + -(b : ℝ) * (denom : ℝ)⁻¹ * r
            have hmul : ((a : ℝ) + (b : ℝ) * r) * ((a : ℝ) - (b : ℝ) * r) = (denom : ℝ) := by
              change ((a : ℝ) + (b : ℝ) * r) * ((a : ℝ) - (b : ℝ) * r) =
                (a : ℝ) ^ 2 - ((N (Fin.last m) : ℚ) : ℝ) * (b : ℝ) ^ 2
              have : ((N (Fin.last m) : ℚ) : ℝ) = r ^ 2 := by rw [hr_sq]; norm_cast
              rw [this]; ring
            field_simp [hx, hdenom_ne]
            linarith
      }
      have hEleK : E ≤ K := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact ⟨0, 1, by simp [r]⟩
        · exact ⟨⟨Real.sqrt (N' j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩, 0, by simp [N']⟩
      intro x
      exact hEleK x.2
    -- Step C: Define τ ε on E using unique decomposition
    choose repA repB hrep using hrep_exists
    have hrep_eq : ∀ (x : E) (a b : E'), (x : ℝ) = (a : ℝ) + (b : ℝ) * r →
        repA x = a ∧ repB x = b := fun x a b h => hrep_uniq _ _ _ _ ((hrep x).symm.trans h)
    let τFun (ε : Fin (m + 1) → Bool) (x : E) : E :=
      ⟨(τ' (fun j => ε j.castSucc) (repA x) : ℝ) +
        boolSign (ε (Fin.last m)) * (τ' (fun j => ε j.castSucc) (repB x) : ℝ) * r, by
          have ha : (τ' (fun j => ε j.castSucc) (repA x) : ℝ) ∈ E := hE'leE (τ' _ _).2
          have hb : (τ' (fun j => ε j.castSucc) (repB x) : ℝ) ∈ E := hE'leE (τ' _ _).2
          have hs : boolSign (ε (Fin.last m)) ∈ E := by
            cases ε (Fin.last m)
            · simp [boolSign, E.neg_mem, E.one_mem]
            · simp [boolSign, E.one_mem]
          exact E.add_mem ha (E.mul_mem (E.mul_mem hs hb) hrE)⟩
    have hτFun_of : ∀ (ε : Fin (m + 1) → Bool) (x : E) (a b : E'),
        (x : ℝ) = (a : ℝ) + (b : ℝ) * r →
        (τFun ε x : ℝ) = (τ' (fun j => ε j.castSucc) a : ℝ) +
          boolSign (ε (Fin.last m)) * (τ' (fun j => ε j.castSucc) b : ℝ) * r := by
      intro ε x a b h
      rcases hrep_eq x a b h with ⟨hA, hB⟩
      simp only [τFun, hA, hB]
    let τHom (ε : Fin (m + 1) → Bool) : E →ₐ[ℚ] E :=
      { toFun := τFun ε
        map_one' := by
          apply Subtype.ext
          rw [hτFun_of ε 1 1 0 (by simp)]
          simp
        map_mul' := by
          intro x y
          apply Subtype.ext
          set a₁ := repA x; set b₁ := repB x
          set a₂ := repA y; set b₂ := repB y
          have hx := hrep x; have hy := hrep y
          have hxy : ((x * y : E) : ℝ) =
              ((a₁ * a₂ + algebraMap ℚ E' (N (Fin.last m) : ℚ) * (b₁ * b₂) : E') : ℝ) +
              ((a₁ * b₂ + b₁ * a₂ : E') : ℝ) * r := by
            change (x : ℝ) * (y : ℝ) = _
            rw [hx, hy]
            have hN : ((N (Fin.last m) : ℚ) : ℝ) = r ^ 2 := by rw [hr_sq]; norm_cast
            change ((a₁ : ℝ) + (b₁ : ℝ) * r) * ((a₂ : ℝ) + (b₂ : ℝ) * r) =
              ((a₁ : ℝ) * (a₂ : ℝ) + ((N (Fin.last m) : ℚ) : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ))) +
              ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * r
            rw [hN]; ring
          rw [hτFun_of ε (x * y) _ _ hxy]
          change _ = (τFun ε x : ℝ) * (τFun ε y : ℝ)
          rw [hτFun_of ε x a₁ b₁ hx, hτFun_of ε y a₂ b₂ hy]
          set ε' : Fin m → Bool := fun j => ε j.castSucc
          have h1 : (τ' ε' (a₁ * a₂ + algebraMap ℚ E' (N (Fin.last m) : ℚ) * (b₁ * b₂)) : ℝ) =
              (τ' ε' a₁ : ℝ) * (τ' ε' a₂ : ℝ) +
              r ^ 2 * ((τ' ε' b₁ : ℝ) * (τ' ε' b₂ : ℝ)) := by
            rw [map_add, map_mul, map_mul, AlgEquiv.commutes, map_mul]
            have hN : ((N (Fin.last m) : ℚ) : ℝ) = r ^ 2 := by rw [hr_sq]; norm_cast
            change (τ' ε' a₁ : ℝ) * (τ' ε' a₂ : ℝ) +
              ((N (Fin.last m) : ℚ) : ℝ) * ((τ' ε' b₁ : ℝ) * (τ' ε' b₂ : ℝ)) = _
            rw [hN]
          have h2 : (τ' ε' (a₁ * b₂ + b₁ * a₂) : ℝ) =
              (τ' ε' a₁ : ℝ) * (τ' ε' b₂ : ℝ) + (τ' ε' b₁ : ℝ) * (τ' ε' a₂ : ℝ) := by
            rw [map_add, map_mul, map_mul]; rfl
          rw [h1, h2]
          have hsq := boolSign_sq (ε (Fin.last m))
          calc (τ' ε' a₁ : ℝ) * (τ' ε' a₂ : ℝ) + r ^ 2 * ((τ' ε' b₁ : ℝ) * (τ' ε' b₂ : ℝ)) +
                boolSign (ε (Fin.last m)) *
                  ((τ' ε' a₁ : ℝ) * (τ' ε' b₂ : ℝ) + (τ' ε' b₁ : ℝ) * (τ' ε' a₂ : ℝ)) * r
              = (τ' ε' a₁ : ℝ) * (τ' ε' a₂ : ℝ) +
                (boolSign (ε (Fin.last m)) ^ 2) * r ^ 2 * ((τ' ε' b₁ : ℝ) * (τ' ε' b₂ : ℝ)) +
                boolSign (ε (Fin.last m)) *
                  ((τ' ε' a₁ : ℝ) * (τ' ε' b₂ : ℝ) + (τ' ε' b₁ : ℝ) * (τ' ε' a₂ : ℝ)) * r := by
                rw [hsq, one_mul]
            _ = ((τ' ε' a₁ : ℝ) + boolSign (ε (Fin.last m)) * (τ' ε' b₁ : ℝ) * r) *
                ((τ' ε' a₂ : ℝ) + boolSign (ε (Fin.last m)) * (τ' ε' b₂ : ℝ) * r) := by ring
        map_zero' := by
          apply Subtype.ext
          rw [hτFun_of ε 0 0 0 (by simp)]
          simp
        map_add' := by
          intro x y
          apply Subtype.ext
          have hx := hrep x; have hy := hrep y
          rw [hτFun_of ε (x + y) (repA x + repA y) (repB x + repB y)
            (by change (x : ℝ) + (y : ℝ) = _; rw [hx, hy]; push_cast; ring)]
          change _ = (τFun ε x : ℝ) + (τFun ε y : ℝ)
          rw [hτFun_of ε x _ _ hx, hτFun_of ε y _ _ hy]
          rw [map_add, map_add]; push_cast; ring
        commutes' := by
          intro q
          apply Subtype.ext
          rw [hτFun_of ε (algebraMap ℚ E q) (algebraMap ℚ E' q) 0 (by simp)]
          rw [AlgEquiv.commutes, map_zero]
          simp }
    have hτHom_inv : ∀ ε : Fin (m + 1) → Bool, (τHom ε).comp (τHom ε) = AlgHom.id ℚ E := by
      intro ε
      ext x
      change (τFun ε (τFun ε x) : ℝ) = (x : ℝ)
      let ε' : Fin m → Bool := fun j => ε j.castSucc
      have hinv : ∀ y : E', τ' ε' (τ' ε' y) = y := by
        intro y
        have hcomp : (τ' ε').trans (τ' ε') = AlgEquiv.refl := by
          rw [hτ'_comp]
          have : (fun j => ε' j == ε' j) = (fun _ => true) := by ext j; simp
          rw [this, hτ'_id]
        exact congrFun (congrArg DFunLike.coe hcomp) y
      have hx := hrep x
      let b' : E' := if ε (Fin.last m) then τ' ε' (repB x) else -(τ' ε' (repB x))
      have h1 : (τFun ε x : ℝ) = (τ' ε' (repA x) : ℝ) + (b' : ℝ) * r := by
        rw [hτFun_of ε x _ _ hx]
        cases hb : ε (Fin.last m) <;> simp [b', hb, boolSign, ε']
      rw [hτFun_of ε (τFun ε x) (τ' ε' (repA x)) b' h1]
      change (τ' ε' (τ' ε' (repA x)) : ℝ) + boolSign (ε (Fin.last m)) * (τ' ε' b' : ℝ) * r = (x : ℝ)
      rw [hinv (repA x)]
      have h2 : (τ' ε' b' : ℝ) = boolSign (ε (Fin.last m)) * (repB x : ℝ) := by
        cases hb : ε (Fin.last m)
        · simp only [b', hb, Bool.false_eq_true, ↓reduceIte, map_neg, IntermediateField.coe_neg,
            hinv, boolSign]
          ring
        · simp only [b', hb, ↓reduceIte, hinv, boolSign]
          ring
      rw [h2, ← mul_assoc, ← sq, boolSign_sq, one_mul, ← hx]
    let τEquiv (ε : Fin (m + 1) → Bool) : E ≃ₐ[ℚ] E :=
      AlgEquiv.ofAlgHom (τHom ε) (τHom ε) (hτHom_inv ε) (hτHom_inv ε)
    refine ⟨τEquiv, ?_, ?_⟩
    · intro ε i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (τFun ε ⟨r, _⟩ : ℝ) = boolSign (ε (Fin.last m)) * r
        rw [hτFun_of ε ⟨r, _⟩ 0 1 (by simp)]
        simp
      · change (τFun ε ⟨Real.sqrt (N j.castSucc), _⟩ : ℝ) =
          boolSign (ε j.castSucc) * Real.sqrt (N j.castSucc)
        rw [hτFun_of ε _ ⟨Real.sqrt (N' j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ 0
          (by simp [N'])]
        rw [map_zero, hτ'_gen]
        simp [N']
    · intro x hfix
      let ε_last : Fin (m + 1) → Bool := Fin.snoc (α := fun _ => Bool) (fun _ => true) false
      have hflip_last : τFun ε_last x = x := hfix ε_last
      have hval := congrArg Subtype.val hflip_last
      rw [hτFun_of _ x (repA x) (repB x) (hrep x)] at hval
      have hsnoc_cast : (fun j : Fin m => ε_last j.castSucc) = (fun _ => true) := by
        ext j; simp [ε_last]
      rw [hsnoc_cast, hτ'_id] at hval
      have hsnoc_last : ε_last (Fin.last m) = false := by simp [ε_last]
      rw [hsnoc_last, boolSign_false] at hval
      simp only [AlgEquiv.coe_refl, id_eq] at hval
      have hb0 : (repB x : ℝ) = 0 := by
        have h1 : (repA x : ℝ) + -1 * (repB x : ℝ) * r = (repA x : ℝ) + (repB x : ℝ) * r := by
          linarith [hrep x]
        have h2 : (repB x : ℝ) * r = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_right hr_pos.ne'
      have hxA : (x : ℝ) = (repA x : ℝ) := by rw [hrep x, hb0]; ring
      have hfixA : ∀ ε' : Fin m → Bool, τ' ε' (repA x) = repA x := by
        intro ε'
        let ε_ext : Fin (m + 1) → Bool := Fin.snoc (α := fun _ => Bool) ε' true
        have h1 : (τFun ε_ext x : ℝ) = (x : ℝ) := congrArg Subtype.val (hfix ε_ext)
        rw [hτFun_of _ x (repA x) 0 (by simpa using hxA)] at h1
        have hsnoc' : (fun j : Fin m => ε_ext j.castSucc) = ε' := by ext j; simp [ε_ext]
        rw [hsnoc', map_zero] at h1
        simp only [IntermediateField.coe_zero, mul_zero, zero_mul, add_zero] at h1
        apply Subtype.ext
        linarith [hxA]
      rcases hτ'_fix (repA x) hfixA with ⟨q, hq⟩
      exact ⟨q, hxA.trans hq⟩

end SqIndepAndBesicovitch

section PolygonAndBoundary

structure PolyData where
  k : ℕ
  hk : 1 ≤ k
  t : Fin k → ℕ
  ht_mono : StrictMono t
  ht_bnd : ∀ i, 1 ≤ t i ∧ t i ≤ 2 ^ k

namespace PolyData

variable (D : PolyData)

def M : ℕ := 2 ^ D.k
def A : ℕ := 1000 * (D.k + 1) ^ 2 * D.M ^ 2
def S : ℕ := 2 * D.k * D.A
def m : ℕ := 4 * D.k - 1
def n : ℕ := 4 * D.m

noncomputable def eps : ℝ := (D.t ⟨D.k - 1, by have := D.hk; omega⟩ : ℝ) / (D.A : ℝ)

lemma M_pos : 1 ≤ D.M := Nat.one_le_pow D.k 2 (by omega)

lemma A_pos : 0 < D.A := by
  dsimp only [A]
  have hM := D.M_pos
  have hk : 0 < (D.k + 1) ^ 2 := by positivity
  positivity

lemma A_pos_real : (0 : ℝ) < D.A := Nat.cast_pos.mpr D.A_pos

lemma S_pos : 0 < D.S := by
  dsimp only [S]
  have := D.hk
  have := D.A_pos
  positivity

lemma S_pos_real : (0 : ℝ) < D.S := Nat.cast_pos.mpr D.S_pos

lemma m_ge_three : 3 ≤ D.m := by have := D.hk; dsimp only [m]; omega

lemma n_ge_two : 2 ≤ D.n := by have := D.m_ge_three; dsimp only [n]; omega

lemma t_le_last (i : Fin D.k) : D.t i ≤ D.t ⟨D.k - 1, by have := D.hk; omega⟩ := by
  have hi : i ≤ ⟨D.k - 1, by have := D.hk; omega⟩ := by
    change i.val ≤ D.k - 1
    omega
  exact D.ht_mono.monotone hi

lemma eps_pos : 0 < D.eps := by
  dsimp only [eps]
  have ht : (0 : ℝ) < D.t ⟨D.k - 1, by have := D.hk; omega⟩ :=
    Nat.cast_pos.mpr (by have := (D.ht_bnd ⟨D.k - 1, by have := D.hk; omega⟩).1; omega)
  exact div_pos ht D.A_pos_real

lemma eps_le : D.eps ≤ 1 / (1000 * ((D.k : ℝ) + 1) ^ 2 * (D.M : ℝ)) := by
  dsimp only [eps]
  have ht : (D.t ⟨D.k - 1, by have := D.hk; omega⟩ : ℝ) ≤ D.M := by
    exact_mod_cast (D.ht_bnd ⟨D.k - 1, by have := D.hk; omega⟩).2
  have hA : (D.A : ℝ) = 1000 * ((D.k : ℝ) + 1) ^ 2 * (D.M : ℝ) ^ 2 := by
    dsimp only [A]; push_cast; ring
  have hM_pos : (0 : ℝ) < D.M := Nat.cast_pos.mpr D.M_pos
  have hden_pos : (0 : ℝ) < 1000 * ((D.k : ℝ) + 1) ^ 2 * (D.M : ℝ) := by positivity
  rw [div_le_div_iff₀ D.A_pos_real hden_pos, hA]
  nlinarith

lemma eps_le_small : D.eps ≤ 1 / (1000 * ((D.k : ℝ) + 1) ^ 2) := by
  have h1 := D.eps_le
  have hM : (1 : ℝ) ≤ D.M := by exact_mod_cast D.M_pos
  have hden : (0 : ℝ) < 1000 * ((D.k : ℝ) + 1) ^ 2 := by positivity
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith

lemma eps_lt_inv_100 : D.eps < 1 / 100 := by
  have h1 := D.eps_le_small
  have hk : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
  have hden : (4000 : ℝ) ≤ 1000 * ((D.k : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : 1 / (1000 * ((D.k : ℝ) + 1) ^ 2) ≤ 1 / 4000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

def edgeDy (j : ℕ) : ℤ :=
  if h1 : j < D.k then -(D.t ⟨D.k - 1 - j, by omega⟩ : ℤ)
  else if h2 : j < 2 * D.k then (D.t ⟨j - D.k, by omega⟩ : ℤ)
  else 0

lemma edgeDy_strictMono {i j : ℕ} (hij : i < j) (hj : j < 2 * D.k) :
    D.edgeDy i < D.edgeDy j := by
  dsimp only [edgeDy]
  by_cases hi : i < D.k
  · by_cases hjk : j < D.k
    · simp only [hi, hjk, ↓reduceDIte]
      have hlt : (⟨D.k - 1 - j, by omega⟩ : Fin D.k) < ⟨D.k - 1 - i, by omega⟩ := by
        change D.k - 1 - j < D.k - 1 - i; omega
      have := D.ht_mono hlt
      omega
    · simp only [hi, hjk, hj, ↓reduceDIte]
      have h1 := (D.ht_bnd ⟨D.k - 1 - i, by omega⟩).1
      have h2 := (D.ht_bnd ⟨j - D.k, by omega⟩).1
      omega
  · have hjk : ¬ j < D.k := by omega
    have hi2 : i < 2 * D.k := by omega
    simp only [hi, hi2, hjk, hj, ↓reduceDIte]
    have hlt : (⟨i - D.k, by omega⟩ : Fin D.k) < ⟨j - D.k, by omega⟩ := by
      change i - D.k < j - D.k; omega
    have := D.ht_mono hlt
    omega

lemma edgeDy_symm {j : ℕ} (hj : j < 2 * D.k) :
    D.edgeDy (2 * D.k - 1 - j) = -D.edgeDy j := by
  dsimp only [edgeDy]
  by_cases h1 : j < D.k
  · have h2 : ¬ (2 * D.k - 1 - j < D.k) := by omega
    have h3 : 2 * D.k - 1 - j < 2 * D.k := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have heq : (⟨2 * D.k - 1 - j - D.k, by omega⟩ : Fin D.k) = ⟨D.k - 1 - j, by omega⟩ := by
      ext; dsimp; omega
    rw [heq]; ring
  · have h2 : 2 * D.k - 1 - j < D.k := by omega
    simp only [h1, h2, hj, ↓reduceDIte]
    have heq : (⟨D.k - 1 - (2 * D.k - 1 - j), by omega⟩ : Fin D.k) = ⟨j - D.k, by omega⟩ := by
      ext; dsimp; omega
    rw [heq]

lemma edgeDy_natAbs_le {j : ℕ} (hj : j < 2 * D.k) :
    (D.edgeDy j).natAbs ≤ D.t ⟨D.k - 1, by have := D.hk; omega⟩ := by
  dsimp only [edgeDy]
  by_cases h1 : j < D.k
  · simp only [h1, ↓reduceDIte, Int.natAbs_neg, Int.natAbs_natCast]
    exact D.t_le_last _
  · simp only [h1, hj, ↓reduceDIte, Int.natAbs_natCast]
    exact D.t_le_last _

lemma edgeDy_abs_le {j : ℕ} (hj : j < 2 * D.k) :
    |(D.edgeDy j : ℝ)| ≤ D.eps * (D.A : ℝ) := by
  have h1 : |(D.edgeDy j : ℝ)| = ((D.edgeDy j).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1]
  have h2 : ((D.edgeDy j).natAbs : ℝ) ≤ (D.t ⟨D.k - 1, by have := D.hk; omega⟩ : ℝ) := by
    exact_mod_cast D.edgeDy_natAbs_le hj
  have h3 : D.eps * (D.A : ℝ) = (D.t ⟨D.k - 1, by have := D.hk; omega⟩ : ℝ) := by
    dsimp only [eps]
    field_simp [D.A_pos_real.ne']
  linarith

def edgeLenSq (j : ℕ) : ℕ := D.A ^ 2 + (D.edgeDy j).natAbs ^ 2

noncomputable def edgeLen (j : ℕ) : ℝ := Real.sqrt (D.edgeLenSq j : ℝ)

lemma edgeLenSq_pos (j : ℕ) : 0 < D.edgeLenSq j := by
  dsimp only [edgeLenSq]
  have := D.A_pos
  positivity

lemma edgeLen_pos (j : ℕ) : 0 < D.edgeLen j :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (D.edgeLenSq_pos j))

lemma edgeLen_sq (j : ℕ) : D.edgeLen j ^ 2 = (D.A : ℝ) ^ 2 + (D.edgeDy j : ℝ) ^ 2 := by
  dsimp only [edgeLen, edgeLenSq]
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  have h : ((D.edgeDy j).natAbs : ℝ) ^ 2 = (D.edgeDy j : ℝ) ^ 2 := by
    have habs : ((D.edgeDy j).natAbs : ℝ) = |(D.edgeDy j : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, sq_abs]
  linarith

lemma edgeLen_symm {j : ℕ} (hj : j < 2 * D.k) :
    D.edgeLen (2 * D.k - 1 - j) = D.edgeLen j := by
  dsimp only [edgeLen, edgeLenSq]
  rw [D.edgeDy_symm hj, Int.natAbs_neg]

lemma edgeLen_bounds {j : ℕ} (hj : j < 2 * D.k) :
    (D.A : ℝ) < D.edgeLen j ∧ D.edgeLen j ≤ (D.A : ℝ) * Real.sqrt (1 + D.eps ^ 2) := by
  have hsq := D.edgeLen_sq j
  have hdy_ne : (D.edgeDy j : ℝ) ≠ 0 := by
    dsimp only [edgeDy]
    by_cases h1 : j < D.k
    · simp only [h1, ↓reduceDIte]
      have h1pos : 0 < D.t ⟨D.k - 1 - j, by omega⟩ := (D.ht_bnd ⟨D.k - 1 - j, by omega⟩).1
      have hneZ : -(D.t ⟨D.k - 1 - j, by omega⟩ : ℤ) ≠ 0 := by omega
      exact_mod_cast hneZ
    · simp only [h1, hj, ↓reduceDIte]
      have h1pos : 0 < D.t ⟨j - D.k, by omega⟩ := (D.ht_bnd ⟨j - D.k, by omega⟩).1
      have hneZ : (D.t ⟨j - D.k, by omega⟩ : ℤ) ≠ 0 := by omega
      exact_mod_cast hneZ
  have hdy_sq_pos : 0 < (D.edgeDy j : ℝ) ^ 2 := sq_pos_of_ne_zero hdy_ne
  constructor
  · have hlt : (D.A : ℝ) ^ 2 < D.edgeLen j ^ 2 := by linarith
    nlinarith [D.A_pos_real, D.edgeLen_pos j]
  · have habs := D.edgeDy_abs_le hj
    have hdy_sq : (D.edgeDy j : ℝ) ^ 2 ≤ (D.eps * (D.A : ℝ)) ^ 2 := by
      rw [← sq_abs (D.edgeDy j : ℝ)]
      exact sq_le_sq' (by linarith [abs_nonneg (D.edgeDy j : ℝ), D.eps_pos, D.A_pos_real]) habs
    have hle_sq : D.edgeLen j ^ 2 ≤ ((D.A : ℝ) * Real.sqrt (1 + D.eps ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hrhs_nn : 0 ≤ (D.A : ℝ) * Real.sqrt (1 + D.eps ^ 2) :=
      mul_nonneg D.A_pos_real.le (Real.sqrt_nonneg _)
    nlinarith [D.edgeLen_pos j]

lemma sqrt_one_add_sq_le (e : ℝ) : Real.sqrt (1 + e ^ 2) ≤ 1 + e ^ 2 := by
  have h : 1 + e ^ 2 ≤ (1 + e ^ 2) ^ 2 := by nlinarith
  have h1 : Real.sqrt (1 + e ^ 2) ≤ Real.sqrt ((1 + e ^ 2) ^ 2) := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (by positivity)] at h1

def sideVertX (j : ℕ) : ℤ := (j : ℤ) * (D.A : ℤ)
def sideVertY (j : ℕ) : ℤ := ∑ i ∈ Finset.range j, D.edgeDy i
def sideVertZ (j : ℕ) : ℤ × ℤ := (D.sideVertX j, D.sideVertY j)
def sideVert (j : ℕ) : Point := ((D.sideVertX j : ℝ), (D.sideVertY j : ℝ))

lemma sideVertX_zero : D.sideVertX 0 = 0 := by simp [sideVertX]
lemma sideVertY_zero : D.sideVertY 0 = 0 := by simp [sideVertY]

lemma sideVertX_end : D.sideVertX (2 * D.k) = D.S := by
  dsimp only [sideVertX, S]; push_cast; ring

lemma sideVertY_end : D.sideVertY (2 * D.k) = 0 := by
  dsimp only [sideVertY]
  have hpair : ∑ i ∈ Finset.range (2 * D.k), D.edgeDy i =
      ∑ i ∈ Finset.range (2 * D.k), D.edgeDy (2 * D.k - 1 - i) := by
    refine Finset.sum_bij (fun i _ => 2 * D.k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨2 * D.k - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi; congr 1; omega
  have hneg : ∑ i ∈ Finset.range (2 * D.k), D.edgeDy (2 * D.k - 1 - i) =
      - ∑ i ∈ Finset.range (2 * D.k), D.edgeDy i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => D.edgeDy_symm (Finset.mem_range.mp hi)
  linarith

lemma sideVertY_symm {j : ℕ} (hj : j ≤ 2 * D.k) :
    D.sideVertY (2 * D.k - j) = D.sideVertY j := by
  have hsplit : D.sideVertY (2 * D.k) =
      D.sideVertY j + ∑ i ∈ Finset.Ico j (2 * D.k), D.edgeDy i := by
    dsimp only [sideVertY]
    rw [← Finset.sum_range_add_sum_Ico _ hj]
  have hsum : ∑ i ∈ Finset.Ico j (2 * D.k), D.edgeDy i = - D.sideVertY (2 * D.k - j) := by
    dsimp only [sideVertY]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => 2 * D.k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨2 * D.k - 1 - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have := D.edgeDy_symm (j := 2 * D.k - 1 - i) (by omega)
      have heq : 2 * D.k - 1 - (2 * D.k - 1 - i) = i := by omega
      rw [heq] at this
      linarith
  linarith [D.sideVertY_end]

lemma sideVertY_nonpos {j : ℕ} (hj : j ≤ 2 * D.k) : D.sideVertY j ≤ 0 := by
  by_cases h1 : j ≤ D.k
  · dsimp only [sideVertY]
    apply Finset.sum_nonpos
    intro i hi
    have hik : i < D.k := lt_of_lt_of_le (Finset.mem_range.mp hi) h1
    simp only [edgeDy, hik, ↓reduceDIte]
    omega
  · rw [← D.sideVertY_symm hj]
    dsimp only [sideVertY]
    apply Finset.sum_nonpos
    intro i hi
    have hik : i < D.k := by have := Finset.mem_range.mp hi; omega
    simp only [edgeDy, hik, ↓reduceDIte]
    omega

lemma sideVertY_abs_le_left {j : ℕ} (hj : j ≤ 2 * D.k) :
    |(D.sideVertY j : ℝ)| ≤ D.eps * (D.sideVertX j : ℝ) := by
  dsimp only [sideVertY, sideVertX]
  push_cast
  calc |∑ i ∈ Finset.range j, (D.edgeDy i : ℝ)|
      ≤ ∑ i ∈ Finset.range j, |(D.edgeDy i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, (D.eps * (D.A : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact D.edgeDy_abs_le (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
    _ = (j : ℝ) * (D.eps * (D.A : ℝ)) := by simp
    _ = D.eps * ((j : ℝ) * (D.A : ℝ)) := by ring

lemma sideVertY_abs_le_right {j : ℕ} (hj : j ≤ 2 * D.k) :
    |(D.sideVertY j : ℝ)| ≤ D.eps * ((D.S : ℝ) - (D.sideVertX j : ℝ)) := by
  rw [← D.sideVertY_symm hj]
  have h1 := D.sideVertY_abs_le_left (j := 2 * D.k - j) (by omega)
  have h2 : (D.sideVertX (2 * D.k - j) : ℝ) = (D.S : ℝ) - (D.sideVertX j : ℝ) := by
    dsimp only [sideVertX, S]
    have hj_cast : ((2 * D.k - j : ℕ) : ℝ) = 2 * (D.k : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hj]; push_cast; ring
    push_cast
    rw [hj_cast]; ring
  rw [h2] at h1
  exact h1

def rotZ (r : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  match r % 4 with
  | 0 => (p.1, p.2)
  | 1 => ((D.S : ℤ) - p.2, p.1)
  | 2 => ((D.S : ℤ) - p.1, (D.S : ℤ) - p.2)
  | _ => (p.2, (D.S : ℤ) - p.1)

def rot (r : ℕ) (p : Point) : Point :=
  match r % 4 with
  | 0 => (p.1, p.2)
  | 1 => ((D.S : ℝ) - p.2, p.1)
  | 2 => ((D.S : ℝ) - p.1, (D.S : ℝ) - p.2)
  | _ => (p.2, (D.S : ℝ) - p.1)

lemma rot_zero (p : Point) : D.rot 0 p = p := rfl

lemma rot_mod (r : ℕ) (p : Point) : D.rot (r % 4) p = D.rot r p := by
  simp [rot]

lemma rot_add (r₁ r₂ : ℕ) (p : Point) : D.rot (r₁ + r₂) p = D.rot r₁ (D.rot r₂ p) := by
  have h1 : r₁ % 4 < 4 := Nat.mod_lt _ (by omega)
  have h2 : r₂ % 4 < 4 := Nat.mod_lt _ (by omega)
  have hadd : (r₁ + r₂) % 4 = (r₁ % 4 + r₂ % 4) % 4 := Nat.add_mod r₁ r₂ 4
  dsimp only [rot]
  rw [hadd]
  interval_cases (r₁ % 4) <;> interval_cases (r₂ % 4) <;> simp

lemma rot_isometry (r : ℕ) (p q : Point) :
    squaredDistance (D.rot r p) (D.rot r q) = squaredDistance p q := by
  have hr : r % 4 < 4 := Nat.mod_lt _ (by omega)
  dsimp only [rot, squaredDistance]
  interval_cases (r % 4) <;> simp <;> ring

lemma rot_affine (r : ℕ) (a b : ℝ) (hab : a + b = 1) (p q : Point) :
    D.rot r (a * p.1 + b * q.1, a * p.2 + b * q.2) =
      (a * (D.rot r p).1 + b * (D.rot r q).1, a * (D.rot r p).2 + b * (D.rot r q).2) := by
  have hr : r % 4 < 4 := Nat.mod_lt _ (by omega)
  have hS : (D.S : ℝ) = (a + b) * (D.S : ℝ) := by rw [hab, one_mul]
  dsimp only [rot]
  interval_cases (r % 4) <;> ext <;> simp <;> linarith

lemma rot_cast (r : ℕ) (p : ℤ × ℤ) :
    (((D.rotZ r p).1 : ℝ), ((D.rotZ r p).2 : ℝ)) = D.rot r ((p.1 : ℝ), (p.2 : ℝ)) := by
  have hr : r % 4 < 4 := Nat.mod_lt _ (by omega)
  dsimp only [rotZ, rot]
  interval_cases (r % 4) <;> simp

def vertZ (idx : ℕ) : ℤ × ℤ :=
  D.rotZ (idx / (2 * D.k)) (D.sideVertZ (idx % (2 * D.k)))

def vert (idx : ℕ) : Point :=
  D.rot (idx / (2 * D.k)) (D.sideVert (idx % (2 * D.k)))

lemma vert_cast (idx : ℕ) :
    (((D.vertZ idx).1 : ℝ), ((D.vertZ idx).2 : ℝ)) = D.vert idx := by
  exact D.rot_cast _ _

lemma vert_mod (idx : ℕ) : D.vert (idx % (8 * D.k)) = D.vert idx := by
  dsimp only [vert]
  have h1 : idx % (8 * D.k) % (2 * D.k) = idx % (2 * D.k) :=
    Nat.mod_mod_of_dvd idx ⟨4, by ring⟩
  have h2 : (idx % (8 * D.k) / (2 * D.k)) % 4 = (idx / (2 * D.k)) % 4 := by
    have hk : 0 < 2 * D.k := by have := D.hk; omega
    have hdiv : idx % (8 * D.k) / (2 * D.k) = (idx / (2 * D.k)) % 4 := by
      have h8 : 8 * D.k = 2 * D.k * 4 := by ring
      rw [h8, Nat.mod_mul_right_div_self]
    rw [hdiv, Nat.mod_mod]
  rw [h1, ← D.rot_mod, h2, D.rot_mod]

lemma vert_rot_shift (r idx : ℕ) :
    D.vert (idx + r * (2 * D.k)) = D.rot r (D.vert idx) := by
  have hk : 0 < 2 * D.k := by have := D.hk; omega
  dsimp only [vert]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hk, Nat.add_comm, D.rot_add]

lemma rot_sideVert_end (r : ℕ) :
    D.rot r (D.sideVert (2 * D.k)) = D.rot (r + 1) (D.sideVert 0) := by
  have h1 : D.sideVert (2 * D.k) = ((D.S : ℝ), 0) := by
    dsimp only [sideVert]; rw [D.sideVertX_end, D.sideVertY_end]; simp
  have h0 : D.sideVert 0 = (0, 0) := by
    dsimp only [sideVert]; rw [D.sideVertX_zero, D.sideVertY_zero]; simp
  rw [h1, h0]
  have hr : r % 4 < 4 := Nat.mod_lt _ (by omega)
  have hadd : (r + 1) % 4 = (r % 4 + 1) % 4 := Nat.add_mod r 1 4
  dsimp only [rot]
  rw [hadd]
  interval_cases (r % 4) <;> simp

lemma vert_on_side (r j : ℕ) (hj : j ≤ 2 * D.k) :
    D.vert (r * (2 * D.k) + j) = D.rot r (D.sideVert j) := by
  have hk : 0 < 2 * D.k := by have := D.hk; omega
  by_cases hlt : j < 2 * D.k
  · dsimp only [vert]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt,
      Nat.add_comm (r * (2 * D.k)) j, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have heq : j = 2 * D.k := by omega
    subst heq
    have hidx : r * (2 * D.k) + 2 * D.k = (r + 1) * (2 * D.k) := by ring
    rw [hidx]
    dsimp only [vert]
    rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hk]
    exact (D.rot_sideVert_end r).symm

def toInput : Input where
  vertices := (List.range (8 * D.k)).map fun idx =>
    let p := D.vertZ idx
    ((p.1 : ℚ), (p.2 : ℚ))
  pointCount := D.n

lemma sideVertZ_abs_le (j : ℕ) (hj : j ≤ 2 * D.k) :
    (D.sideVertZ j).1.natAbs ≤ D.S ∧ (D.sideVertZ j).2.natAbs ≤ D.S := by
  constructor
  · dsimp only [sideVertZ, sideVertX, S]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right D.A hj
  · have h1 : (D.sideVertY j).natAbs ≤ D.S := by
      have hreal : |(D.sideVertY j : ℝ)| ≤ (D.S : ℝ) := by
        have hle := D.sideVertY_abs_le_left hj
        have hx : (D.sideVertX j : ℝ) ≤ D.S := by
          dsimp only [sideVertX, S]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg _)
        have heps : D.eps ≤ 1 := le_of_lt (D.eps_lt_inv_100.trans (by norm_num))
        nlinarith [D.S_pos_real, D.eps_pos]
      have hcast : ((D.sideVertY j).natAbs : ℝ) = |(D.sideVertY j : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast (hcast.trans_le hreal)
    exact h1

lemma vertZ_abs_le (idx : ℕ) :
    (D.vertZ idx).1.natAbs ≤ 2 * D.S ∧ (D.vertZ idx).2.natAbs ≤ 2 * D.S := by
  dsimp only [vertZ]
  have hj : idx % (2 * D.k) ≤ 2 * D.k := le_of_lt (Nat.mod_lt _ (by have := D.hk; omega))
  rcases D.sideVertZ_abs_le (idx % (2 * D.k)) hj with ⟨h1, h2⟩
  set p := D.sideVertZ (idx % (2 * D.k))
  have hr : (idx / (2 * D.k)) % 4 < 4 := Nat.mod_lt _ (by omega)
  dsimp only [rotZ]
  interval_cases ((idx / (2 * D.k)) % 4) <;> simp only <;> constructor <;> omega

lemma two_S_lt_pow : 2 * D.S < 2 ^ (5 * D.k + 15) := by
  have hk := D.hk
  have h1 : D.k + 1 ≤ 2 ^ D.k := by
    clear hk
    induction D.k with
    | zero => simp
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  have h2 : (D.k + 1) ^ 3 ≤ (2 ^ D.k) ^ 3 := Nat.pow_le_pow_left h1 3
  have hS : 2 * D.S ≤ 4000 * (D.k + 1) ^ 3 * (2 ^ D.k) ^ 2 := by
    dsimp only [S, A, M]
    have : D.k ≤ D.k + 1 := Nat.le_succ D.k
    nlinarith [Nat.one_le_pow D.k 2 (by omega)]
  have h3 : 4000 * (D.k + 1) ^ 3 * (2 ^ D.k) ^ 2 < 2 ^ 15 * (2 ^ D.k) ^ 5 := by
    have h4000 : 4000 < 2 ^ 15 := by norm_num
    have hpow : (2 ^ D.k) ^ 5 = (2 ^ D.k) ^ 3 * (2 ^ D.k) ^ 2 := by ring
    rw [hpow]
    have hpos : 0 < (2 ^ D.k) ^ 2 := by positivity
    have hpos3 : 0 < (2 ^ D.k) ^ 3 := by positivity
    calc 4000 * (D.k + 1) ^ 3 * (2 ^ D.k) ^ 2
        ≤ 4000 * (2 ^ D.k) ^ 3 * (2 ^ D.k) ^ 2 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ < 2 ^ 15 * (2 ^ D.k) ^ 3 * (2 ^ D.k) ^ 2 := by nlinarith
      _ = 2 ^ 15 * ((2 ^ D.k) ^ 3 * (2 ^ D.k) ^ 2) := by ring
  have h4 : 2 ^ 15 * (2 ^ D.k) ^ 5 = 2 ^ (5 * D.k + 15) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  omega

lemma encodeInput_toInput_le :
    (encodeInput D.toInput).length ≤ 1000 * (D.k + 1) ^ 2 := by
  have hk := D.hk
  dsimp only [encodeInput, toInput]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  have h8k : 8 * D.k < 2 ^ (D.k + 4) := by
    have h1 : D.k < 2 ^ D.k := Nat.lt_two_pow_self
    have h2 : 2 ^ (D.k + 4) = 16 * 2 ^ D.k := by ring
    omega
  have hlen_nat : (encodeNat (8 * D.k)).length ≤ 2 * (D.k + 4) + 1 :=
    encodeNat_length_le_of_lt h8k
  have hflat : ((List.map (fun p : ℚ × ℚ => encodeRat p.1 ++ encodeRat p.2)
      (List.map (fun idx => (((D.vertZ idx).1 : ℚ), ((D.vertZ idx).2 : ℚ)))
        (List.range (8 * D.k)))).flatten).length ≤
      (8 * D.k) * (2 * (2 * (5 * D.k + 15) + 5)) := by
    rw [List.length_flatten, List.map_map, List.map_map]
    set B := 2 * (2 * (5 * D.k + 15) + 5)
    have hsum : ∀ (L : List ℕ),
        (L.map (fun idx => (encodeRat ((D.vertZ idx).1 : ℚ) ++ encodeRat ((D.vertZ idx).2 : ℚ)).length)).sum ≤
        L.length * B := by
      intro L
      induction L with
      | nil => simp
      | cons idx rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [List.length_append]
        have ⟨hb1, hb2⟩ := D.vertZ_abs_le idx
        have hlt1 : (D.vertZ idx).1.natAbs < 2 ^ (5 * D.k + 15) := lt_of_le_of_lt hb1 D.two_S_lt_pow
        have hlt2 : (D.vertZ idx).2.natAbs < 2 ^ (5 * D.k + 15) := lt_of_le_of_lt hb2 D.two_S_lt_pow
        have hr1 := encodeRat_int_length_le hlt1
        have hr2 := encodeRat_int_length_le hlt2
        have hpair : (encodeRat ((D.vertZ idx).1 : ℚ)).length + (encodeRat ((D.vertZ idx).2 : ℚ)).length ≤ B := by
          dsimp only [B]; omega
        have hmul : (rest.length + 1) * B = B + rest.length * B := by ring
        omega
    have h1 := hsum (List.range (8 * D.k))
    rw [List.length_range] at h1
    exact h1
  have hn : D.n ≤ 16 * D.k := by dsimp only [n, m]; omega
  nlinarith

-- Half-plane functional for edge idx -> idx+1 (positive inside polygon)
def edgeFunc (idx : ℕ) (p : Point) : ℝ :=
  let a := D.vert idx
  let b := D.vert (idx + 1)
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

lemma edgeFunc_mod (idx : ℕ) (p : Point) : D.edgeFunc (idx % (8 * D.k)) p = D.edgeFunc idx p := by
  dsimp only [edgeFunc]
  rw [D.vert_mod idx]
  have h1 : (idx % (8 * D.k) + 1) % (8 * D.k) = (idx + 1) % (8 * D.k) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [← D.vert_mod (idx % (8 * D.k) + 1), h1, D.vert_mod]

lemma edgeFunc_rot_one (idx : ℕ) (p : Point) :
    D.edgeFunc (idx + 2 * D.k) (D.rot 1 p) = D.edgeFunc idx p := by
  dsimp only [edgeFunc]
  have h1 : D.vert (idx + 2 * D.k) = D.rot 1 (D.vert idx) := by
    simpa using D.vert_rot_shift 1 idx
  have h2 : D.vert (idx + 2 * D.k + 1) = D.rot 1 (D.vert (idx + 1)) := by
    have : idx + 2 * D.k + 1 = (idx + 1) + 1 * (2 * D.k) := by ring
    rw [this]; exact D.vert_rot_shift 1 (idx + 1)
  rw [h1, h2]
  simp only [rot]
  ring

lemma edgeFunc_rot (r idx : ℕ) (p : Point) :
    D.edgeFunc (idx + r * (2 * D.k)) (D.rot r p) = D.edgeFunc idx p := by
  induction r with
  | zero => simp [rot_zero]
  | succ r ih =>
    have h1 : idx + (r + 1) * (2 * D.k) = (idx + r * (2 * D.k)) + 2 * D.k := by ring
    have h2 : D.rot (r + 1) p = D.rot 1 (D.rot r p) := by
      rw [Nat.add_comm]; exact D.rot_add 1 r p
    rw [h1, h2, D.edgeFunc_rot_one, ih]

lemma edgeFunc_affine (idx : ℕ) (a b : ℝ) (hab : a + b = 1) (p q : Point) :
    D.edgeFunc idx (a * p.1 + b * q.1, a * p.2 + b * q.2) =
      a * D.edgeFunc idx p + b * D.edgeFunc idx q := by
  dsimp only [edgeFunc]
  have h1 : (D.vert idx).1 = (a + b) * (D.vert idx).1 := by rw [hab, one_mul]
  have h2 : (D.vert idx).2 = (a + b) * (D.vert idx).2 := by rw [hab, one_mul]
  calc ( (D.vert (idx + 1)).1 - (D.vert idx).1 ) * (a * p.2 + b * q.2 - (D.vert idx).2) -
        ( (D.vert (idx + 1)).2 - (D.vert idx).2 ) * (a * p.1 + b * q.1 - (D.vert idx).1)
      = ( (D.vert (idx + 1)).1 - (D.vert idx).1 ) * (a * p.2 + b * q.2 - (a + b) * (D.vert idx).2) -
        ( (D.vert (idx + 1)).2 - (D.vert idx).2 ) * (a * p.1 + b * q.1 - (a + b) * (D.vert idx).1) := by
          rw [← h1, ← h2]
    _ = a * (( (D.vert (idx + 1)).1 - (D.vert idx).1 ) * (p.2 - (D.vert idx).2) -
          ( (D.vert (idx + 1)).2 - (D.vert idx).2 ) * (p.1 - (D.vert idx).1)) +
        b * (( (D.vert (idx + 1)).1 - (D.vert idx).1 ) * (q.2 - (D.vert idx).2) -
          ( (D.vert (idx + 1)).2 - (D.vert idx).2 ) * (q.1 - (D.vert idx).1)) := by ring

lemma edgeFunc_side0_formula {j : ℕ} (hj : j < 2 * D.k) (p : Point) :
    D.edgeFunc j p = -(D.edgeDy j : ℝ) * (p.1 - (D.sideVertX j : ℝ)) +
      (D.A : ℝ) * (p.2 - (D.sideVertY j : ℝ)) := by
  dsimp only [edgeFunc]
  have hv0 : D.vert j = D.sideVert j := by simpa [rot_zero] using D.vert_on_side 0 j (le_of_lt hj)
  have hv1 : D.vert (j + 1) = D.sideVert (j + 1) := by simpa [rot_zero] using D.vert_on_side 0 (j + 1) hj
  rw [hv0, hv1]
  dsimp only [sideVert]
  have hx : (D.sideVertX (j + 1) : ℝ) - (D.sideVertX j : ℝ) = (D.A : ℝ) := by
    dsimp only [sideVertX]; push_cast; ring
  have hy : (D.sideVertY (j + 1) : ℝ) - (D.sideVertY j : ℝ) = (D.edgeDy j : ℝ) := by
    dsimp only [sideVertY]; rw [Finset.sum_range_succ]; push_cast; ring
  rw [hx, hy]; ring

lemma edgeFunc_side0_on_side0 {j s : ℕ} (hj : j < 2 * D.k) (hs : s ≤ 2 * D.k) :
    0 ≤ D.edgeFunc j (D.sideVert s) ∧
      (D.edgeFunc j (D.sideVert s) = 0 ↔ s = j ∨ s = j + 1) := by
  rw [D.edgeFunc_side0_formula hj]
  dsimp only [sideVert]
  by_cases hle : j ≤ s
  · have hsum : -(D.edgeDy j : ℝ) * ((D.sideVertX s : ℝ) - (D.sideVertX j : ℝ)) +
        (D.A : ℝ) * ((D.sideVertY s : ℝ) - (D.sideVertY j : ℝ)) =
        (D.A : ℝ) * ∑ i ∈ Finset.Ico j s, ((D.edgeDy i : ℝ) - (D.edgeDy j : ℝ)) := by
      have hx : (D.sideVertX s : ℝ) - (D.sideVertX j : ℝ) =
          (D.A : ℝ) * ((s - j : ℕ) : ℝ) := by
        dsimp only [sideVertX]
        rw [Nat.cast_sub hle]; push_cast; ring
      have hy : (D.sideVertY s : ℝ) - (D.sideVertY j : ℝ) =
          ∑ i ∈ Finset.Ico j s, (D.edgeDy i : ℝ) := by
        dsimp only [sideVertY]
        rw [← Finset.sum_range_add_sum_Ico _ hle]; push_cast; ring
      rw [hx, hy, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      ring
    rw [hsum]
    have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico j s, ((D.edgeDy i : ℝ) - (D.edgeDy j : ℝ)) := by
      apply Finset.sum_nonneg
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hji, his⟩
      rcases eq_or_lt_of_le hji with rfl | hlt
      · linarith
      · have := D.edgeDy_strictMono hlt (lt_of_lt_of_le his hs)
        have : (D.edgeDy j : ℝ) < (D.edgeDy i : ℝ) := by exact_mod_cast this
        linarith
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hnonneg, ?_⟩
    constructor
    · intro h0
      have hsum0 : ∑ i ∈ Finset.Ico j s, ((D.edgeDy i : ℝ) - (D.edgeDy j : ℝ)) = 0 :=
        (mul_eq_zero.mp h0).resolve_left D.A_pos_real.ne'
      by_contra hne
      have hsgt : j + 1 < s := by omega
      have hmem : j + 1 ∈ Finset.Ico j s := Finset.mem_Ico.mpr ⟨by omega, hsgt⟩
      have hterm_pos : 0 < (D.edgeDy (j + 1) : ℝ) - (D.edgeDy j : ℝ) := by
        have := D.edgeDy_strictMono (Nat.lt_succ_self j) (by omega)
        have : (D.edgeDy j : ℝ) < (D.edgeDy (j + 1) : ℝ) := by exact_mod_cast this
        linarith
      have hge : (D.edgeDy (j + 1) : ℝ) - (D.edgeDy j : ℝ) ≤
          ∑ i ∈ Finset.Ico j s, ((D.edgeDy i : ℝ) - (D.edgeDy j : ℝ)) :=
        Finset.single_le_sum (f := fun i => (D.edgeDy i : ℝ) - (D.edgeDy j : ℝ)) (fun i hi => by
          rcases Finset.mem_Ico.mp hi with ⟨hji, his⟩
          rcases eq_or_lt_of_le hji with rfl | hlt
          · linarith
          · have : (D.edgeDy j : ℝ) < (D.edgeDy i : ℝ) := by
              exact_mod_cast D.edgeDy_strictMono hlt (lt_of_lt_of_le his hs)
            linarith) hmem
      linarith
    · rintro (rfl | rfl)
      · simp
      · simp
  · have hslt : s < j := by omega
    have hsum : -(D.edgeDy j : ℝ) * ((D.sideVertX s : ℝ) - (D.sideVertX j : ℝ)) +
        (D.A : ℝ) * ((D.sideVertY s : ℝ) - (D.sideVertY j : ℝ)) =
        (D.A : ℝ) * ∑ i ∈ Finset.Ico s j, ((D.edgeDy j : ℝ) - (D.edgeDy i : ℝ)) := by
      have hx : (D.sideVertX s : ℝ) - (D.sideVertX j : ℝ) =
          -(D.A : ℝ) * ((j - s : ℕ) : ℝ) := by
        dsimp only [sideVertX]
        rw [Nat.cast_sub hslt.le]; push_cast; ring
      have hy : (D.sideVertY s : ℝ) - (D.sideVertY j : ℝ) =
          - ∑ i ∈ Finset.Ico s j, (D.edgeDy i : ℝ) := by
        dsimp only [sideVertY]
        rw [← Finset.sum_range_add_sum_Ico _ hslt.le]; push_cast; ring
      rw [hx, hy, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      ring
    rw [hsum]
    have hmem : s ∈ Finset.Ico s j := Finset.mem_Ico.mpr ⟨le_rfl, hslt⟩
    have hpos : 0 < ∑ i ∈ Finset.Ico s j, ((D.edgeDy j : ℝ) - (D.edgeDy i : ℝ)) := by
      apply Finset.sum_pos
      · intro i hi
        have hij := (Finset.mem_Ico.mp hi).2
        have : (D.edgeDy i : ℝ) < (D.edgeDy j : ℝ) := by
          exact_mod_cast D.edgeDy_strictMono hij hj
        linarith
      · exact ⟨s, hmem⟩
    have hprod_pos : 0 < (D.A : ℝ) * ∑ i ∈ Finset.Ico s j, ((D.edgeDy j : ℝ) - (D.edgeDy i : ℝ)) :=
      mul_pos D.A_pos_real hpos
    refine ⟨hprod_pos.le, ?_⟩
    constructor
    · intro h0; linarith
    · rintro (rfl | rfl) <;> omega

lemma edgeFunc_vert_nonneg (idx s : ℕ) :
    0 ≤ D.edgeFunc idx (D.vert s) ∧
      (D.edgeFunc idx (D.vert s) = 0 ↔
        s % (8 * D.k) = idx % (8 * D.k) ∨ s % (8 * D.k) = (idx + 1) % (8 * D.k)) := by
  have hk := D.hk
  have h8k : 0 < 8 * D.k := by omega
  -- Reduce to idx < 2*k via 4-fold rotation
  let r := (idx % (8 * D.k)) / (2 * D.k)
  let j := (idx % (8 * D.k)) % (2 * D.k)
  have hj : j < 2 * D.k := Nat.mod_lt _ (by omega)
  have hr : r < 4 := by
    have : idx % (8 * D.k) < 2 * D.k * 4 := by
      have hlt := Nat.mod_lt idx h8k; linarith
    exact Nat.div_lt_of_lt_mul this
  have hidx_eq : idx % (8 * D.k) = j + r * (2 * D.k) := by
    have := Nat.div_add_mod (idx % (8 * D.k)) (2 * D.k)
    dsimp only [r, j]; linarith
  -- Shift s by (4 - r) * 2k
  let s' := (s % (8 * D.k) + (4 - r) * (2 * D.k)) % (8 * D.k)
  have hs'_rot : D.rot r (D.vert s') = D.vert s := by
    rw [← D.vert_rot_shift r s', ← D.vert_mod (s' + r * (2 * D.k)), ← D.vert_mod s]
    congr 1
    have h1 : (s' + r * (2 * D.k)) % (8 * D.k) =
        (s % (8 * D.k) + (4 - r) * (2 * D.k) + r * (2 * D.k)) % (8 * D.k) := by
      dsimp only [s']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : s % (8 * D.k) + (4 - r) * (2 * D.k) + r * (2 * D.k) =
        s % (8 * D.k) + 8 * D.k := by
      have : (4 - r) * (2 * D.k) + r * (2 * D.k) = 4 * (2 * D.k) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hr)]
      omega
    rw [h2, Nat.add_mod_right, Nat.mod_mod]
  have hfunc : D.edgeFunc idx (D.vert s) = D.edgeFunc j (D.vert s') := by
    rw [← D.edgeFunc_mod idx, hidx_eq, ← hs'_rot, D.edgeFunc_rot]
  rw [hfunc]
  have hs'_lt : s' < 8 * D.k := Nat.mod_lt _ h8k
  -- Match s' = j or j+1 back to s % 8k
  have hmod_iff : (s' = j ∨ s' = j + 1) ↔
      (s % (8 * D.k) = idx % (8 * D.k) ∨ s % (8 * D.k) = (idx + 1) % (8 * D.k)) := by
    have h1 : (idx + 1) % (8 * D.k) = (j + 1 + r * (2 * D.k)) % (8 * D.k) := by
      calc (idx + 1) % (8 * D.k) = (idx % (8 * D.k) + 1 % (8 * D.k)) % (8 * D.k) := Nat.add_mod _ _ _
        _ = (j + r * (2 * D.k) + 1) % (8 * D.k) := by rw [hidx_eq, Nat.mod_eq_of_lt (by omega : 1 < 8 * D.k)]
        _ = (j + 1 + r * (2 * D.k)) % (8 * D.k) := by congr 1; omega
    have h2 : s % (8 * D.k) = (s' + r * (2 * D.k)) % (8 * D.k) := by
      have ha : (s' + r * (2 * D.k)) % (8 * D.k) =
          (s % (8 * D.k) + ((4 - r) * (2 * D.k) + r * (2 * D.k))) % (8 * D.k) := by
        dsimp only [s']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hb : (4 - r) * (2 * D.k) + r * (2 * D.k) = 8 * D.k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hr)]; ring
      rw [ha, hb, Nat.add_mod_right, Nat.mod_mod]
    have hjr_lt : j + r * (2 * D.k) < 8 * D.k := by
      have : r * (2 * D.k) ≤ 3 * (2 * D.k) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [h1, hidx_eq]
    constructor
    · rintro (heq | heq)
      · left; rw [h2, heq, Nat.mod_eq_of_lt hjr_lt]
      · right; rw [h2, heq]
    · intro h
      rcases h with hA | hB
      · left
        have hs1 : s' = (j + r * (2 * D.k) + (4 - r) * (2 * D.k)) % (8 * D.k) := by
          dsimp only [s']; rw [hA]
        have hb : r * (2 * D.k) + (4 - r) * (2 * D.k) = 8 * D.k := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hr)]; ring
        rw [hs1, Nat.add_assoc, hb, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right
        have hs1 : s' = ((j + 1 + r * (2 * D.k)) % (8 * D.k) + (4 - r) * (2 * D.k)) % (8 * D.k) := by
          dsimp only [s']; rw [hB]
        have hb : r * (2 * D.k) + (4 - r) * (2 * D.k) = 8 * D.k := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hr)]; ring
        rw [hs1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hb, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
  rw [← hmod_iff]
  -- Now split on which side s' lies on!
  by_cases hs0 : s' ≤ 2 * D.k
  · have hv : D.vert s' = D.sideVert s' := by
      have := D.vert_on_side 0 s' hs0; simpa [rot_zero] using this
    rw [hv]
    exact D.edgeFunc_side0_on_side0 hj hs0
  · by_cases hs1 : s' < 4 * D.k
    · -- Side 1: s' = 2k + q with 0 < q < 2k
      let q := s' - 2 * D.k
      have hq_pos : 0 < q := by omega
      have hq_lt : q < 2 * D.k := by omega
      have hv : D.vert s' = D.rot 1 (D.sideVert q) := by
        have : s' = 1 * (2 * D.k) + q := by omega
        rw [this]; exact D.vert_on_side 1 q (le_of_lt hq_lt)
      rw [hv, D.edgeFunc_side0_formula hj]
      have hbase := (D.edgeFunc_side0_on_side0 hj (le_refl (2 * D.k))).1
      rw [D.edgeFunc_side0_formula hj] at hbase
      have hdiff : -(D.edgeDy j : ℝ) * ((D.rot 1 (D.sideVert q)).1 - (D.sideVertX j : ℝ)) +
          (D.A : ℝ) * ((D.rot 1 (D.sideVert q)).2 - (D.sideVertY j : ℝ)) =
          (-(D.edgeDy j : ℝ) * ((D.sideVert (2 * D.k)).1 - (D.sideVertX j : ℝ)) +
            (D.A : ℝ) * ((D.sideVert (2 * D.k)).2 - (D.sideVertY j : ℝ))) +
          ((D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) + (D.A : ℝ) * (D.sideVertX q : ℝ)) := by
        simp only [rot, sideVert]
        rw [D.sideVertX_end, D.sideVertY_end]; push_cast; ring
      rw [hdiff]
      have hterm_pos : 0 < (D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) + (D.A : ℝ) * (D.sideVertX q : ℝ) := by
        have h1 : |(D.edgeDy j : ℝ) * (D.sideVertY q : ℝ)| ≤
            D.eps ^ 2 * (D.A : ℝ) * (D.sideVertX q : ℝ) := by
          rw [abs_mul]
          have ha := D.edgeDy_abs_le hj
          have hb := D.sideVertY_abs_le_left (le_of_lt hq_lt)
          nlinarith [abs_nonneg (D.edgeDy j : ℝ), abs_nonneg (D.sideVertY q : ℝ), D.eps_pos, D.A_pos_real]
        have hx_pos : 0 < (D.sideVertX q : ℝ) := by
          dsimp only [sideVertX]; push_cast
          exact mul_pos (Nat.cast_pos.mpr hq_pos) D.A_pos_real
        have heps2 : D.eps ^ 2 < 1 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
        have hneg : -(D.eps ^ 2 * (D.A : ℝ) * (D.sideVertX q : ℝ)) ≤
            (D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) := (abs_le.mp h1).1
        have hAx_pos : 0 < (D.A : ℝ) * (D.sideVertX q : ℝ) := mul_pos D.A_pos_real hx_pos
        nlinarith
      have hpos : 0 < (-(D.edgeDy j : ℝ) * ((D.sideVert (2 * D.k)).1 - (D.sideVertX j : ℝ)) +
          (D.A : ℝ) * ((D.sideVert (2 * D.k)).2 - (D.sideVertY j : ℝ))) +
          ((D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) + (D.A : ℝ) * (D.sideVertX q : ℝ)) := by
        linarith
      refine ⟨hpos.le, ?_⟩
      constructor
      · intro h0; linarith
      · rintro (heq | heq) <;> omega
    · by_cases hs2 : s' ≤ 6 * D.k
      · -- Side 2: s' = 4k + q with 0 ≤ q ≤ 2k
        let q := s' - 4 * D.k
        have hq_le : q ≤ 2 * D.k := by omega
        have hv : D.vert s' = D.rot 2 (D.sideVert q) := by
          have : s' = 2 * (2 * D.k) + q := by omega
          rw [this]; exact D.vert_on_side 2 q hq_le
        rw [hv, D.edgeFunc_side0_formula hj]
        simp only [rot, sideVert]
        have hS := D.S_pos_real
        have hxj : 0 ≤ (D.sideVertX j : ℝ) ∧ (D.sideVertX j : ℝ) ≤ D.S := by
          dsimp only [sideVertX, S]; push_cast
          exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg _)⟩
        have hxq : 0 ≤ (D.sideVertX q : ℝ) ∧ (D.sideVertX q : ℝ) ≤ D.S := by
          dsimp only [sideVertX, S]; push_cast
          exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le) (Nat.cast_nonneg _)⟩
        have hyj : (D.sideVertY j : ℝ) ≤ 0 := by exact_mod_cast D.sideVertY_nonpos hj.le
        have hyq : (D.sideVertY q : ℝ) ≤ 0 := by exact_mod_cast D.sideVertY_nonpos hq_le
        have hxdiff : |(D.S : ℝ) - (D.sideVertX q : ℝ) - (D.sideVertX j : ℝ)| ≤ D.S := by
          rw [abs_le]; constructor <;> linarith
        have hterm1 : -(D.eps * (D.A : ℝ) * (D.S : ℝ)) ≤
            -(D.edgeDy j : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ) - (D.sideVertX j : ℝ)) := by
          have habs : |-(D.edgeDy j : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ) - (D.sideVertX j : ℝ))| ≤
              D.eps * (D.A : ℝ) * (D.S : ℝ) := by
            rw [abs_mul, abs_neg]
            exact mul_le_mul (D.edgeDy_abs_le hj) hxdiff (abs_nonneg _)
              (mul_nonneg D.eps_pos.le (Nat.cast_nonneg _))
          exact (abs_le.mp habs).1
        have hpos : 0 < -(D.edgeDy j : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ) - (D.sideVertX j : ℝ)) +
            (D.A : ℝ) * ((D.S : ℝ) - (D.sideVertY q : ℝ) - (D.sideVertY j : ℝ)) := by
          have heps := D.eps_lt_inv_100
          have hAS : 0 < (D.A : ℝ) * (D.S : ℝ) := mul_pos D.A_pos_real hS
          nlinarith [D.A_pos_real]
        refine ⟨hpos.le, ?_⟩
        constructor
        · intro h0; linarith
        · rintro (heq | heq) <;> omega
      · -- Side 3: s' = 6k + q with 0 < q < 2k
        let q := s' - 6 * D.k
        have hq_pos : 0 < q := by omega
        have hq_lt : q < 2 * D.k := by omega
        have hv : D.vert s' = D.rot 3 (D.sideVert q) := by
          have : s' = 3 * (2 * D.k) + q := by omega
          rw [this]; exact D.vert_on_side 3 q (le_of_lt hq_lt)
        rw [hv, D.edgeFunc_side0_formula hj]
        have hbase := (D.edgeFunc_side0_on_side0 hj (Nat.zero_le _)).1
        rw [D.edgeFunc_side0_formula hj] at hbase
        have hdiff : -(D.edgeDy j : ℝ) * ((D.rot 3 (D.sideVert q)).1 - (D.sideVertX j : ℝ)) +
            (D.A : ℝ) * ((D.rot 3 (D.sideVert q)).2 - (D.sideVertY j : ℝ)) =
            (-(D.edgeDy j : ℝ) * ((D.sideVert 0).1 - (D.sideVertX j : ℝ)) +
              (D.A : ℝ) * ((D.sideVert 0).2 - (D.sideVertY j : ℝ))) +
            (-(D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) +
              (D.A : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ))) := by
          simp only [rot, sideVert]
          rw [D.sideVertX_zero, D.sideVertY_zero]; push_cast; ring
        rw [hdiff]
        have hterm_pos : 0 < -(D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) +
            (D.A : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ)) := by
          have h1 : |-(D.edgeDy j : ℝ) * (D.sideVertY q : ℝ)| ≤
              D.eps ^ 2 * (D.A : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ)) := by
            rw [abs_mul, abs_neg]
            have ha := D.edgeDy_abs_le hj
            have hb := D.sideVertY_abs_le_right (le_of_lt hq_lt)
            nlinarith [abs_nonneg (D.edgeDy j : ℝ), abs_nonneg (D.sideVertY q : ℝ), D.eps_pos, D.A_pos_real]
          have hx_pos : 0 < (D.S : ℝ) - (D.sideVertX q : ℝ) := by
            dsimp only [sideVertX, S]; push_cast
            have : (q : ℝ) < 2 * (D.k : ℝ) := by exact_mod_cast hq_lt
            nlinarith [D.A_pos_real]
          have heps2 : D.eps ^ 2 < 1 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
          have hneg : -(D.eps ^ 2 * (D.A : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ))) ≤
              -(D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) := (abs_le.mp h1).1
          have hAx_pos : 0 < (D.A : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ)) := mul_pos D.A_pos_real hx_pos
          nlinarith
        have hpos : 0 < (-(D.edgeDy j : ℝ) * ((D.sideVert 0).1 - (D.sideVertX j : ℝ)) +
            (D.A : ℝ) * ((D.sideVert 0).2 - (D.sideVertY j : ℝ))) +
            (-(D.edgeDy j : ℝ) * (D.sideVertY q : ℝ) +
              (D.A : ℝ) * ((D.S : ℝ) - (D.sideVertX q : ℝ))) := by linarith
        refine ⟨hpos.le, ?_⟩
        constructor
        · intro h0; linarith
        · rintro (heq | heq) <;> omega

lemma edgeFunc_center_pos (idx : ℕ) : 0 < D.edgeFunc idx ((D.S : ℝ) / 2, (D.S : ℝ) / 2) := by
  have hk := D.hk
  have h8k : 0 < 8 * D.k := by omega
  let r := (idx % (8 * D.k)) / (2 * D.k)
  let j := (idx % (8 * D.k)) % (2 * D.k)
  have hj : j < 2 * D.k := Nat.mod_lt _ (by omega)
  have hidx_eq : idx % (8 * D.k) = j + r * (2 * D.k) := by
    have := Nat.div_add_mod (idx % (8 * D.k)) (2 * D.k); dsimp only [r, j]; linarith
  have hrot_ctr : D.rot r ((D.S : ℝ) / 2, (D.S : ℝ) / 2) = ((D.S : ℝ) / 2, (D.S : ℝ) / 2) := by
    have hr : r % 4 < 4 := Nat.mod_lt _ (by omega)
    dsimp only [rot]; interval_cases (r % 4) <;> ext <;> simp <;> ring
  rw [← D.edgeFunc_mod idx, hidx_eq, ← hrot_ctr, D.edgeFunc_rot, D.edgeFunc_side0_formula hj]
  have hxj : 0 ≤ (D.sideVertX j : ℝ) ∧ (D.sideVertX j : ℝ) ≤ D.S := by
    dsimp only [sideVertX, S]; push_cast
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg _)⟩
  have hyj : (D.sideVertY j : ℝ) ≤ 0 := by exact_mod_cast D.sideVertY_nonpos hj.le
  have hxdiff : |(D.S : ℝ) / 2 - (D.sideVertX j : ℝ)| ≤ (D.S : ℝ) / 2 := by
    rw [abs_le]; constructor <;> linarith
  have habs : |-(D.edgeDy j : ℝ) * ((D.S : ℝ) / 2 - (D.sideVertX j : ℝ))| ≤
      D.eps * (D.A : ℝ) * ((D.S : ℝ) / 2) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul (D.edgeDy_abs_le hj) hxdiff (abs_nonneg _)
      (mul_nonneg D.eps_pos.le (Nat.cast_nonneg _))
  have hterm1 := (abs_le.mp habs).1
  have heps := D.eps_lt_inv_100
  have hAS : 0 < (D.A : ℝ) * ((D.S : ℝ) / 2) := mul_pos D.A_pos_real (by linarith [D.S_pos_real])
  nlinarith [D.A_pos_real]

lemma mod_add_ne_self {m a d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < m) : (a + d) % m ≠ a % m := by
  have h1 : (a + d) % m = (a % m + d) % m := by
    calc (a + d) % m = (a % m + d % m) % m := Nat.add_mod a d m
      _ = (a % m + d) % m := by rw [Nat.mod_eq_of_lt hd2]
  rw [h1]
  have ha : a % m < m := Nat.mod_lt a (by omega)
  by_cases hlt : a % m + d < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub : a % m + d - m < m := by omega
    have h2 : (a % m + d) % m = a % m + d - m := by
      have : a % m + d = (a % m + d - m) + m := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    rw [h2]; omega

lemma vert_mem_region (idx : ℕ) : D.vert idx ∈ region D.toInput := by
  apply subset_convexHull ℝ
  refine ⟨(((D.vertZ (idx % (8 * D.k))).1 : ℚ), ((D.vertZ (idx % (8 * D.k))).2 : ℚ)), ?_, ?_⟩
  · dsimp only [toInput]
    exact List.mem_map.mpr ⟨idx % (8 * D.k), List.mem_range.mpr (Nat.mod_lt _ (by have := D.hk; omega)), rfl⟩
  · rw [← D.vert_mod idx, ← D.vert_cast (idx % (8 * D.k))]
    simp

lemma center_mem_region : ((D.S : ℝ) / 2, (D.S : ℝ) / 2) ∈ region D.toInput := by
  have h0 : D.vert 0 = (0, 0) := by
    have := D.vert_on_side 0 0 (by omega)
    simpa [sideVert, sideVertX_zero, sideVertY_zero, rot_zero] using this
  have h2 : D.vert (4 * D.k) = ((D.S : ℝ), (D.S : ℝ)) := by
    have : 4 * D.k = 2 * (2 * D.k) + 0 := by ring
    rw [this, D.vert_on_side 2 0 (by omega)]
    simp [sideVert, sideVertX_zero, sideVertY_zero, rot]
  have hconv : Convex ℝ (region D.toInput) := convex_convexHull ℝ _
  have hmid := hconv (D.vert_mem_region 0) (D.vert_mem_region (4 * D.k))
    (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [h0, h2] at hmid
  convert hmid using 1
  ext <;> simp <;> ring

lemma edgeFunc_zero_on_edge {idx : ℕ} {p : Point}
    (h0 : D.edgeFunc idx p = 0)
    (hprev : 0 ≤ D.edgeFunc ((idx + 8 * D.k - 1) % (8 * D.k)) p)
    (hnext : 0 ≤ D.edgeFunc (idx + 1) p) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1,
      p = ((1 - u) * (D.vert idx).1 + u * (D.vert (idx + 1)).1,
           (1 - u) * (D.vert idx).2 + u * (D.vert (idx + 1)).2) := by
  -- Edge vector v = vert(idx+1) - vert(idx) is nonzero; edgeFunc idx p = 0 means p - a is parallel to v
  let a := D.vert idx
  let b := D.vert (idx + 1)
  have hlen : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    have hk := D.hk
    have hne : a ≠ b := by
      intro hab
      have h1 : D.edgeFunc (idx + 1) a = D.edgeFunc (idx + 1) b := by rw [hab]
      have h2 : D.edgeFunc (idx + 1) b = 0 :=
        (D.edgeFunc_vert_nonneg (idx + 1) (idx + 1)).2.mpr (Or.inl rfl)
      rw [h2] at h1
      rcases (D.edgeFunc_vert_nonneg (idx + 1) idx).2.mp h1 with hA | hB
      · exact mod_add_ne_self (m := 8 * D.k) (a := idx) (d := 1) (by omega) (by omega) hA.symm
      · exact mod_add_ne_self (m := 8 * D.k) (a := idx) (d := 2) (by omega) (by omega) hB.symm
    by_contra hle
    push Not at hle
    have h1 : b.1 - a.1 = 0 := by nlinarith
    have h2 : b.2 - a.2 = 0 := by nlinarith
    exact hne (Prod.ext (by linarith) (by linarith))
  let u : ℝ := ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) /
    ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)
  have hp_eq : p = ((1 - u) * a.1 + u * b.1, (1 - u) * a.2 + u * b.2) := by
    have hcross : (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) = 0 := h0
    ext
    · dsimp only [u]; field_simp [hlen.ne']
      have hmul : ((b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)) * (b.2 - a.2) = 0 := by
        rw [hcross, zero_mul]
      linarith
    · dsimp only [u]; field_simp [hlen.ne']
      have hmul : ((b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)) * (b.1 - a.1) = 0 := by
        rw [hcross, zero_mul]
      linarith
  have hprev_a : D.edgeFunc ((idx + 8 * D.k - 1) % (8 * D.k)) a = 0 := by
    refine (D.edgeFunc_vert_nonneg _ idx).2.mpr (Or.inr ?_)
    have hk := D.hk
    have h1 : ((idx + 8 * D.k - 1) % (8 * D.k) + 1) % (8 * D.k) = idx % (8 * D.k) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : idx + 8 * D.k - 1 + 1 = idx + 8 * D.k := by omega
      rw [this, Nat.add_mod_right]
    exact h1.symm
  have hprev_b_pos : 0 < D.edgeFunc ((idx + 8 * D.k - 1) % (8 * D.k)) b := by
    have hnn := (D.edgeFunc_vert_nonneg ((idx + 8 * D.k - 1) % (8 * D.k)) (idx + 1)).1
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    rcases (D.edgeFunc_vert_nonneg _ (idx + 1)).2.mp hzero with hA | hB
    · have hk := D.hk
      rw [Nat.mod_mod] at hA
      have hstep : (idx + 8 * D.k - 1 + 2) % (8 * D.k) = (idx + 1) % (8 * D.k) := by
        have : idx + 8 * D.k - 1 + 2 = idx + 1 + 8 * D.k := by omega
        rw [this, Nat.add_mod_right]
      exact mod_add_ne_self (m := 8 * D.k) (a := idx + 8 * D.k - 1) (d := 2)
        (by omega) (by omega) (hstep.trans hA)
    · have hk := D.hk
      have h1 : ((idx + 8 * D.k - 1) % (8 * D.k) + 1) % (8 * D.k) = idx % (8 * D.k) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : idx + 8 * D.k - 1 + 1 = idx + 8 * D.k := by omega
        rw [this, Nat.add_mod_right]
      rw [h1] at hB
      exact mod_add_ne_self (m := 8 * D.k) (a := idx) (d := 1) (by omega) (by omega) hB
  have hnext_b : D.edgeFunc (idx + 1) b = 0 :=
    (D.edgeFunc_vert_nonneg (idx + 1) (idx + 1)).2.mpr (Or.inl rfl)
  have hnext_a_pos : 0 < D.edgeFunc (idx + 1) a := by
    have hnn := (D.edgeFunc_vert_nonneg (idx + 1) idx).1
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    rcases (D.edgeFunc_vert_nonneg (idx + 1) idx).2.mp hzero with hA | hB
    · have hk := D.hk
      exact mod_add_ne_self (m := 8 * D.k) (a := idx) (d := 1) (by omega) (by omega) hA.symm
    · have hk := D.hk
      exact mod_add_ne_self (m := 8 * D.k) (a := idx) (d := 2) (by omega) (by omega) hB.symm
  have hu0 : 0 ≤ u := by
    rw [hp_eq, D.edgeFunc_affine _ (1 - u) u (by ring), hprev_a, mul_zero, zero_add] at hprev
    exact nonneg_of_mul_nonneg_left hprev hprev_b_pos
  have hu1 : u ≤ 1 := by
    rw [hp_eq, D.edgeFunc_affine _ (1 - u) u (by ring), hnext_b, mul_zero, add_zero] at hnext
    have : 0 ≤ 1 - u := nonneg_of_mul_nonneg_left hnext hnext_a_pos
    linarith
  exact ⟨u, ⟨hu0, hu1⟩, hp_eq⟩

lemma mem_region_iff (p : Point) :
    p ∈ region D.toInput ↔ ∀ idx < 8 * D.k, 0 ≤ D.edgeFunc idx p := by
  constructor
  · intro hp idx _
    have hconv : Convex ℝ {q : Point | 0 ≤ D.edgeFunc idx q} := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ D.edgeFunc idx (a * x.1 + b * y.1, a * x.2 + b * y.2)
      rw [D.edgeFunc_affine idx a b hab]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hsub : {q : Point | ∃ v ∈ D.toInput.vertices, q = ((v.1 : ℝ), (v.2 : ℝ))} ⊆
        {q : Point | 0 ≤ D.edgeFunc idx q} := by
      rintro q ⟨v, hv, rfl⟩
      dsimp only [toInput] at hv
      rcases List.mem_map.mp hv with ⟨s, _, rfl⟩
      have hcast : (((D.vertZ s).1 : ℚ) : ℝ) = ((D.vertZ s).1 : ℝ) ∧
          (((D.vertZ s).2 : ℚ) : ℝ) = ((D.vertZ s).2 : ℝ) := ⟨by simp, by simp⟩
      have hveq : ((((D.vertZ s).1 : ℚ) : ℝ), (((D.vertZ s).2 : ℚ) : ℝ)) = D.vert s := by
        rw [hcast.1, hcast.2, D.vert_cast]
      change 0 ≤ D.edgeFunc idx _
      rw [hveq]
      exact (D.edgeFunc_vert_nonneg idx s).1
    exact convexHull_min hsub hconv hp
  · intro hp
    let O : Point := ((D.S : ℝ) / 2, (D.S : ℝ) / 2)
    by_cases hpO : p = O
    · rw [hpO]; exact D.center_mem_region
    · have hbad : ∃ idx ∈ Finset.range (8 * D.k), D.edgeFunc idx p < D.edgeFunc idx O := by
        by_contra hall
        push Not at hall
        have h0 := hall 0 (Finset.mem_range.mpr (by have := D.hk; omega))
        have h2 := hall (4 * D.k) (Finset.mem_range.mpr (by have := D.hk; omega))
        have h1 := hall (2 * D.k) (Finset.mem_range.mpr (by have := D.hk; omega))
        have h3 := hall (6 * D.k) (Finset.mem_range.mpr (by have := D.hk; omega))
        have hrotO : ∀ r : ℕ, D.rot r O = O := by
          intro r
          have hr : r % 4 < 4 := Nat.mod_lt _ (by omega)
          dsimp only [rot, O]; interval_cases (r % 4) <;> ext <;> simp <;> ring
        have hsum02 : ∀ q : Point, D.edgeFunc 0 q + D.edgeFunc (4 * D.k) q =
            D.edgeFunc 0 O + D.edgeFunc (4 * D.k) O := by
          intro q
          have h4k : 4 * D.k = 0 + 2 * (2 * D.k) := by ring
          have hrot2 : D.rot 2 (D.rot 2 q) = q := by rw [← D.rot_add]; simp [rot]
          have he2 : D.edgeFunc (4 * D.k) q = D.edgeFunc 0 (D.rot 2 q) := by
            conv_lhs => rw [h4k, ← hrot2, D.edgeFunc_rot]
          have he2O : D.edgeFunc (4 * D.k) O = D.edgeFunc 0 O := by
            conv_lhs => rw [h4k, ← hrotO 2, D.edgeFunc_rot]
          rw [he2, he2O, D.edgeFunc_side0_formula (by have := D.hk; omega),
            D.edgeFunc_side0_formula (by have := D.hk; omega),
            D.edgeFunc_side0_formula (by have := D.hk; omega)]
          simp only [rot, O]; ring
        have hsum13 : ∀ q : Point, D.edgeFunc (2 * D.k) q + D.edgeFunc (6 * D.k) q =
            D.edgeFunc (2 * D.k) O + D.edgeFunc (6 * D.k) O := by
          intro q
          have h2k : 2 * D.k = 0 + 1 * (2 * D.k) := by ring
          have h6k : 6 * D.k = 0 + 3 * (2 * D.k) := by ring
          have hrot1 : D.rot 1 (D.rot 3 q) = q := by rw [← D.rot_add]; simp [rot]
          have hrot3 : D.rot 3 (D.rot 1 q) = q := by rw [← D.rot_add]; simp [rot]
          have he1 : D.edgeFunc (2 * D.k) q = D.edgeFunc 0 (D.rot 3 q) := by
            conv_lhs => rw [h2k, ← hrot1, D.edgeFunc_rot]
          have he3 : D.edgeFunc (6 * D.k) q = D.edgeFunc 0 (D.rot 1 q) := by
            conv_lhs => rw [h6k, ← hrot3, D.edgeFunc_rot]
          have he1O : D.edgeFunc (2 * D.k) O = D.edgeFunc 0 O := by
            conv_lhs => rw [h2k, ← hrotO 1, D.edgeFunc_rot]
          have he3O : D.edgeFunc (6 * D.k) O = D.edgeFunc 0 O := by
            conv_lhs => rw [h6k, ← hrotO 3, D.edgeFunc_rot]
          rw [he1, he3, he1O, he3O, D.edgeFunc_side0_formula (by have := D.hk; omega),
            D.edgeFunc_side0_formula (by have := D.hk; omega),
            D.edgeFunc_side0_formula (by have := D.hk; omega)]
          simp only [rot, O]; ring
        have heq0 : D.edgeFunc 0 p = D.edgeFunc 0 O := by linarith [hsum02 p]
        have heq1 : D.edgeFunc (2 * D.k) p = D.edgeFunc (2 * D.k) O := by linarith [hsum13 p]
        rw [D.edgeFunc_side0_formula (by have := D.hk; omega),
          D.edgeFunc_side0_formula (by have := D.hk; omega)] at heq0
        have heq1' : D.edgeFunc 0 (D.rot 3 p) = D.edgeFunc 0 O := by
          have h2k : 2 * D.k = 0 + 1 * (2 * D.k) := by ring
          have hrot1 : D.rot 1 (D.rot 3 p) = p := by rw [← D.rot_add]; simp [rot]
          have he1 : D.edgeFunc (2 * D.k) p = D.edgeFunc 0 (D.rot 3 p) := by
            conv_lhs => rw [h2k, ← hrot1, D.edgeFunc_rot]
          have he1O : D.edgeFunc (2 * D.k) O = D.edgeFunc 0 O := by
            conv_lhs => rw [h2k, ← hrotO 1, D.edgeFunc_rot]
          rw [← he1, ← he1O]; exact heq1
        rw [D.edgeFunc_side0_formula (by have := D.hk; omega),
          D.edgeFunc_side0_formula (by have := D.hk; omega)] at heq1'
        simp only [rot, O] at heq0 heq1'
        have hA := D.A_pos_real
        have hdet : (D.A : ℝ) ^ 2 + (D.edgeDy 0 : ℝ) ^ 2 > 0 := by positivity
        have hlin1 : -(D.edgeDy 0 : ℝ) * (p.1 - (D.S : ℝ) / 2) + (D.A : ℝ) * (p.2 - (D.S : ℝ) / 2) = 0 := by
          linarith
        have hlin2 : -(D.A : ℝ) * (p.1 - (D.S : ℝ) / 2) - (D.edgeDy 0 : ℝ) * (p.2 - (D.S : ℝ) / 2) = 0 := by
          linarith
        have hx' : ((D.A : ℝ) ^ 2 + (D.edgeDy 0 : ℝ) ^ 2) * (p.1 - (D.S : ℝ) / 2) = 0 := by
          linear_combination -(D.edgeDy 0 : ℝ) * hlin1 - (D.A : ℝ) * hlin2
        have hy' : ((D.A : ℝ) ^ 2 + (D.edgeDy 0 : ℝ) ^ 2) * (p.2 - (D.S : ℝ) / 2) = 0 := by
          linear_combination (D.A : ℝ) * hlin1 - (D.edgeDy 0 : ℝ) * hlin2
        have hx : p.1 = (D.S : ℝ) / 2 := by
          have := (mul_eq_zero.mp hx').resolve_left hdet.ne'; linarith
        have hy : p.2 = (D.S : ℝ) / 2 := by
          have := (mul_eq_zero.mp hy').resolve_left hdet.ne'; linarith
        exact hpO (Prod.ext hx hy)
      let badSet : Finset ℕ := (Finset.range (8 * D.k)).filter (fun idx => D.edgeFunc idx p < D.edgeFunc idx O)
      have hbad_ne : badSet.Nonempty := by
        rcases hbad with ⟨idx, h1, h2⟩
        exact ⟨idx, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
      let ratio (idx : ℕ) : ℝ := D.edgeFunc idx O / (D.edgeFunc idx O - D.edgeFunc idx p)
      rcases Finset.exists_min_image badSet ratio hbad_ne with ⟨i0, hi0_mem, hi0_min⟩
      have hi0_lt : i0 < 8 * D.k := Finset.mem_range.mp (Finset.mem_filter.mp hi0_mem).1
      have hi0_diff : 0 < D.edgeFunc i0 O - D.edgeFunc i0 p := by
        have := (Finset.mem_filter.mp hi0_mem).2; linarith
      set lam := ratio i0
      have hlam_ge : 1 ≤ lam := by
        dsimp only [lam, ratio]
        rw [le_div_iff₀ hi0_diff]
        linarith [hp i0 hi0_lt]
      have hlam_pos : 0 < lam := by linarith
      let q : Point := ((1 - lam) * O.1 + lam * p.1, (1 - lam) * O.2 + lam * p.2)
      have hq_nonneg : ∀ idx < 8 * D.k, 0 ≤ D.edgeFunc idx q := by
        intro idx hidx
        rw [D.edgeFunc_affine idx (1 - lam) lam (by ring)]
        by_cases hlt : D.edgeFunc idx p < D.edgeFunc idx O
        · have hmem : idx ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hlt⟩
          have hle := hi0_min idx hmem
          have hdiff : 0 < D.edgeFunc idx O - D.edgeFunc idx p := by linarith
          have hmul : lam * (D.edgeFunc idx O - D.edgeFunc idx p) ≤ D.edgeFunc idx O :=
            (le_div_iff₀ hdiff).mp hle
          linarith
        · push Not at hlt
          have hO : 0 < D.edgeFunc idx O := D.edgeFunc_center_pos idx
          nlinarith
      have hq_zero : D.edgeFunc i0 q = 0 := by
        rw [D.edgeFunc_affine i0 (1 - lam) lam (by ring)]
        dsimp only [lam, ratio]
        field_simp [hi0_diff.ne']
        ring
      have hq_prev : 0 ≤ D.edgeFunc ((i0 + 8 * D.k - 1) % (8 * D.k)) q :=
        hq_nonneg _ (Nat.mod_lt _ (by have := D.hk; omega))
      have hq_next : 0 ≤ D.edgeFunc (i0 + 1) q := by
        rw [← D.edgeFunc_mod (i0 + 1)]
        exact hq_nonneg _ (Nat.mod_lt _ (by have := D.hk; omega))
      rcases D.edgeFunc_zero_on_edge hq_zero hq_prev hq_next with ⟨u, hu, hq_seg⟩
      have hq_mem : q ∈ region D.toInput := by
        have hconv := convex_convexHull ℝ {r : Point | ∃ v ∈ D.toInput.vertices, r = ((v.1 : ℝ), (v.2 : ℝ))}
        have hseg := hconv (D.vert_mem_region i0) (D.vert_mem_region (i0 + 1))
          (a := 1 - u) (b := u) (by linarith [hu.2]) hu.1 (by ring)
        rw [hq_seg]; exact hseg
      have hp_comb : p = ((1 - lam⁻¹) * O.1 + lam⁻¹ * q.1, (1 - lam⁻¹) * O.2 + lam⁻¹ * q.2) := by
        dsimp only [q]
        ext <;> field_simp [hlam_pos.ne'] <;> ring
      have hconv := convex_convexHull ℝ {r : Point | ∃ v ∈ D.toInput.vertices, r = ((v.1 : ℝ), (v.2 : ℝ))}
      have hinv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_ge
      have hmem := hconv D.center_mem_region hq_mem (a := 1 - lam⁻¹) (b := lam⁻¹)
        (by linarith) (inv_nonneg.mpr hlam_pos.le) (by ring)
      rw [hp_comb]; exact hmem

lemma isClosed_region : IsClosed (region D.toInput) := by
  have heq : region D.toInput = ⋂ idx ∈ Finset.range (8 * D.k), {p : Point | 0 ≤ D.edgeFunc idx p} := by
    ext p
    simp [D.mem_region_iff]
  rw [heq]
  apply isClosed_biInter
  intro idx _
  have hcont : Continuous (D.edgeFunc idx) := by
    unfold edgeFunc; fun_prop
  exact isClosed_le continuous_const hcont

lemma mem_interior_region_iff (p : Point) :
    p ∈ interior (region D.toInput) ↔ ∀ idx < 8 * D.k, 0 < D.edgeFunc idx p := by
  constructor
  · intro hp idx hidx
    have hnn : 0 ≤ D.edgeFunc idx p := (D.mem_region_iff p).mp (interior_subset hp) idx hidx
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨δ, hδ, hball⟩
    let a := D.vert idx
    let b := D.vert (idx + 1)
    let nx := -(b.2 - a.2)
    let ny := b.1 - a.1
    have hn_pos : 0 < nx ^ 2 + ny ^ 2 := by
      have hO := D.edgeFunc_center_pos idx
      dsimp only [edgeFunc] at hO
      by_contra hle; push Not at hle
      have h1 : nx = 0 := by nlinarith
      have h2 : ny = 0 := by nlinarith
      dsimp only [nx, ny] at h1 h2
      have : -(b.2 - a.2) * ((D.S : ℝ) / 2 - a.1) + (b.1 - a.1) * ((D.S : ℝ) / 2 - a.2) = 0 := by
        rw [h1, h2]; ring
      linarith
    let t := (δ / 2) / (|nx| + |ny| + 1)
    have ht_pos : 0 < t := by positivity
    let q : Point := (p.1 - t * nx, p.2 - t * ny)
    have hq_dist : dist q p < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq]
        have : q.1 - p.1 = -t * nx := by dsimp only [q]; ring
        rw [this, abs_mul, abs_neg, abs_of_pos ht_pos]
        dsimp only [t]
        have hden : (0 : ℝ) < |nx| + |ny| + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [abs_nonneg nx, abs_nonneg ny]
      · rw [Real.dist_eq]
        have : q.2 - p.2 = -t * ny := by dsimp only [q]; ring
        rw [this, abs_mul, abs_neg, abs_of_pos ht_pos]
        dsimp only [t]
        have hden : (0 : ℝ) < |nx| + |ny| + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [abs_nonneg nx, abs_nonneg ny]
    have hq_mem : q ∈ region D.toInput := interior_subset (hball hq_dist)
    have hq_nn : 0 ≤ D.edgeFunc idx q := (D.mem_region_iff q).mp hq_mem idx hidx
    have hq_val : D.edgeFunc idx q = D.edgeFunc idx p - t * (nx ^ 2 + ny ^ 2) := by
      dsimp only [edgeFunc, q, nx, ny, a, b]; ring
    rw [hq_val, h0] at hq_nn
    nlinarith
  · intro hp
    let U : Set Point := ⋂ idx ∈ Finset.range (8 * D.k), {q : Point | 0 < D.edgeFunc idx q}
    have hU_open : IsOpen U := by
      apply isOpen_biInter_finset
      intro idx _
      have hcont : Continuous (D.edgeFunc idx) := by unfold edgeFunc; fun_prop
      exact isOpen_lt continuous_const hcont
    have hU_sub : U ⊆ region D.toInput := by
      intro q hq
      rw [D.mem_region_iff]
      intro idx hidx
      have := Set.mem_iInter₂.mp hq idx (Finset.mem_range.mpr hidx)
      exact le_of_lt this
    have hpU : p ∈ U := Set.mem_iInter₂.mpr fun idx hidx => hp idx (Finset.mem_range.mp hidx)
    exact interior_maximal hU_sub hU_open hpU

lemma interior_nonempty : (interior (region D.toInput)).Nonempty :=
  ⟨((D.S : ℝ) / 2, (D.S : ℝ) / 2), (D.mem_interior_region_iff _).mpr fun idx _ => D.edgeFunc_center_pos idx⟩

lemma mem_frontier_iff_edge (p : Point) :
    p ∈ frontier (region D.toInput) ↔
      ∃ idx < 8 * D.k, ∃ u ∈ Set.Icc (0 : ℝ) 1,
        p = ((1 - u) * (D.vert idx).1 + u * (D.vert (idx + 1)).1,
             (1 - u) * (D.vert idx).2 + u * (D.vert (idx + 1)).2) := by
  rw [frontier, D.isClosed_region.closure_eq]
  constructor
  · rintro ⟨hp_reg, hp_nint⟩
    have hreg := (D.mem_region_iff p).mp hp_reg
    rw [D.mem_interior_region_iff] at hp_nint
    push Not at hp_nint
    rcases hp_nint with ⟨idx, hidx, hle⟩
    have h0 : D.edgeFunc idx p = 0 := le_antisymm hle (hreg idx hidx)
    have hprev := hreg ((idx + 8 * D.k - 1) % (8 * D.k)) (Nat.mod_lt _ (by have := D.hk; omega))
    have hnext : 0 ≤ D.edgeFunc (idx + 1) p := by
      rw [← D.edgeFunc_mod (idx + 1)]
      exact hreg _ (Nat.mod_lt _ (by have := D.hk; omega))
    rcases D.edgeFunc_zero_on_edge h0 hprev hnext with ⟨u, hu, hpeq⟩
    exact ⟨idx, hidx, u, hu, hpeq⟩
  · rintro ⟨idx, hidx, u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · have hconv := convex_convexHull ℝ {r : Point | ∃ v ∈ D.toInput.vertices, r = ((v.1 : ℝ), (v.2 : ℝ))}
      exact hconv (D.vert_mem_region idx) (D.vert_mem_region (idx + 1))
        (a := 1 - u) (b := u) (by linarith [hu.2]) hu.1 (by ring)
    · rw [D.mem_interior_region_iff]
      intro hall
      have hpos := hall idx hidx
      rw [D.edgeFunc_affine idx (1 - u) u (by ring)] at hpos
      have h0 : D.edgeFunc idx (D.vert idx) = 0 :=
        (D.edgeFunc_vert_nonneg idx idx).2.mpr (Or.inl rfl)
      have h1 : D.edgeFunc idx (D.vert (idx + 1)) = 0 :=
        (D.edgeFunc_vert_nonneg idx (idx + 1)).2.mpr (Or.inr rfl)
      rw [h0, h1] at hpos
      linarith

-- Section 3b: Arc-length parameterization, greedy step, and optimal placement P*

def segAmt (a L x : ℝ) : ℝ := min (max (x - a) 0) L

lemma segAmt_nonneg {a L x : ℝ} (hL : 0 ≤ L) : 0 ≤ segAmt a L x := by
  dsimp only [segAmt]
  exact le_min (le_max_right _ _) hL

lemma segAmt_le {a L x : ℝ} : segAmt a L x ≤ L := min_le_right _ _

lemma segAmt_mono {a L x y : ℝ} (hxy : x ≤ y) : segAmt a L x ≤ segAmt a L y := by
  dsimp only [segAmt]
  exact min_le_min_right L (max_le_max_right 0 (by linarith))

lemma segAmt_add_tail {a L x : ℝ} (hL : 0 ≤ L) :
    segAmt a L x + max (x - (a + L)) 0 = max (x - a) 0 := by
  dsimp only [segAmt]
  rcases le_total x a with h1 | h1
  · rw [max_eq_right (by linarith : x - a ≤ 0), min_eq_left hL,
      max_eq_right (by linarith : x - (a + L) ≤ 0)]
    ring
  · rcases le_total x (a + L) with h2 | h2
    · rw [max_eq_left (by linarith : 0 ≤ x - a), min_eq_left (by linarith : x - a ≤ L),
        max_eq_right (by linarith : x - (a + L) ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ x - a), min_eq_right (by linarith : L ≤ x - a),
        max_eq_left (by linarith : 0 ≤ x - (a + L))]
      ring

lemma segAmt_eq_zero {a L x : ℝ} (hL : 0 ≤ L) (hx : x ≤ a) : segAmt a L x = 0 := by
  dsimp only [segAmt]
  rw [max_eq_right (by linarith), min_eq_left hL]

lemma segAmt_eq_len {a L x : ℝ} (hx : a + L ≤ x) : segAmt a L x = L := by
  dsimp only [segAmt]
  rw [min_eq_right (le_max_of_le_left (by linarith))]

lemma segAmt_eq_sub {a L x : ℝ} (h1 : a ≤ x) (h2 : x ≤ a + L) : segAmt a L x = x - a := by
  dsimp only [segAmt]
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

lemma sum_unit_vec_norm_sq {ι : Type*} (s : Finset ι) (Δ u v : ι → ℝ)
    (hΔ : ∀ i ∈ s, 0 ≤ Δ i) (huv : ∀ i ∈ s, u i ^ 2 + v i ^ 2 = 1) :
    (∑ i ∈ s, Δ i * u i) ^ 2 + (∑ i ∈ s, Δ i * v i) ^ 2 ≤ (∑ i ∈ s, Δ i) ^ 2 := by
  have hexp : ∀ f : ι → ℝ, (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
    intro f
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, hexp, hexp, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have h1 : Δ i * u i * (Δ j * u j) + Δ i * v i * (Δ j * v j) =
      (Δ i * Δ j) * (u i * u j + v i * v j) := by ring
  rw [h1]
  have hdot : u i * u j + v i * v j ≤ 1 := by
    have hsq : 0 ≤ (u i - u j) ^ 2 + (v i - v j) ^ 2 := by positivity
    nlinarith [huv i hi, huv j hj]
  exact mul_le_of_le_one_right (mul_nonneg (hΔ i hi) (hΔ j hj)) hdot

noncomputable def cumLen (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, D.edgeLen i

noncomputable def L_U : ℝ := D.cumLen (2 * D.k)

lemma cumLen_zero : D.cumLen 0 = 0 := by simp [cumLen]

lemma cumLen_succ (j : ℕ) : D.cumLen (j + 1) = D.cumLen j + D.edgeLen j := by
  simp [cumLen, Finset.sum_range_succ]

lemma cumLen_strictMono : StrictMono D.cumLen := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [D.cumLen_succ]
  linarith [D.edgeLen_pos j]

lemma cumLen_nonneg (j : ℕ) : 0 ≤ D.cumLen j := by
  dsimp only [cumLen]
  exact Finset.sum_nonneg fun i _ => (D.edgeLen_pos i).le

lemma cumLen_symm {j : ℕ} (hj : j ≤ 2 * D.k) :
    D.cumLen (2 * D.k - j) = D.L_U - D.cumLen j := by
  have hsplit : D.L_U = D.cumLen j + ∑ i ∈ Finset.Ico j (2 * D.k), D.edgeLen i := by
    dsimp only [L_U, cumLen]
    rw [← Finset.sum_range_add_sum_Ico _ hj]
  have hsum : ∑ i ∈ Finset.Ico j (2 * D.k), D.edgeLen i = D.cumLen (2 * D.k - j) := by
    dsimp only [cumLen]
    refine Finset.sum_bij (fun i _ => 2 * D.k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨2 * D.k - 1 - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact (D.edgeLen_symm hi.2).symm
  linarith

lemma L_U_bounds :
    (D.S : ℝ) < D.L_U ∧ D.L_U ≤ (D.S : ℝ) * Real.sqrt (1 + D.eps ^ 2) := by
  have hS : (D.S : ℝ) = ∑ _i ∈ Finset.range (2 * D.k), (D.A : ℝ) := by
    dsimp only [S]; simp
  have hS2 : (D.S : ℝ) * Real.sqrt (1 + D.eps ^ 2) =
      ∑ _i ∈ Finset.range (2 * D.k), ((D.A : ℝ) * Real.sqrt (1 + D.eps ^ 2)) := by
    rw [hS, Finset.sum_mul]
  constructor
  · rw [hS]
    dsimp only [L_U, cumLen]
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, Finset.mem_range.mpr (by have := D.hk; omega)⟩
    · intro i hi; exact (D.edgeLen_bounds (Finset.mem_range.mp hi)).1
  · rw [hS2]
    dsimp only [L_U, cumLen]
    apply Finset.sum_le_sum
    intro i hi
    exact (D.edgeLen_bounds (Finset.mem_range.mp hi)).2

lemma L_U_pos : 0 < D.L_U := lt_trans D.S_pos_real D.L_U_bounds.1

lemma sum_segAmt_add_tail (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range n, segAmt (D.cumLen j) (D.edgeLen j) x) +
      max (x - D.cumLen n) 0 = max x 0 := by
  induction n with
  | zero => simp [cumLen_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, D.cumLen_succ, add_assoc,
      segAmt_add_tail (D.edgeLen_pos n).le, ih]

noncomputable def sidePt (x : ℝ) : Point :=
  let sumX := ∑ j ∈ Finset.range (2 * D.k),
    (segAmt (D.cumLen j) (D.edgeLen j) x / D.edgeLen j) * (D.A : ℝ)
  let sumY := ∑ j ∈ Finset.range (2 * D.k),
    (segAmt (D.cumLen j) (D.edgeLen j) x / D.edgeLen j) * (D.edgeDy j : ℝ)
  let tail := max (x - D.L_U) 0
  let lastJ := 2 * D.k - 1
  (sumX + (tail / D.edgeLen lastJ) * (D.A : ℝ),
   sumY + (tail / D.edgeLen lastJ) * (D.edgeDy lastJ : ℝ))

lemma sidePt_continuous : Continuous D.sidePt := by
  unfold sidePt segAmt
  fun_prop

lemma sidePt_on_edge {j : ℕ} (hj : j < 2 * D.k) {x : ℝ}
    (hx1 : D.cumLen j ≤ x) (hx2 : x ≤ D.cumLen (j + 1)) :
    let u := (x - D.cumLen j) / D.edgeLen j
    D.sidePt x = ((1 - u) * (D.sideVert j).1 + u * (D.sideVert (j + 1)).1,
                  (1 - u) * (D.sideVert j).2 + u * (D.sideVert (j + 1)).2) := by
  intro u
  have hxL : x ≤ D.L_U := hx2.trans (D.cumLen_strictMono.monotone (by omega))
  have htail : max (x - D.L_U) 0 = 0 := max_eq_right (by linarith)
  have hseg : ∀ i ∈ Finset.range (2 * D.k),
      segAmt (D.cumLen i) (D.edgeLen i) x / D.edgeLen i =
        if i < j then 1 else if i = j then u else 0 := by
    intro i _
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceIte]
      have h1 : D.cumLen i + D.edgeLen i ≤ x := by
        rw [← D.cumLen_succ]
        exact (D.cumLen_strictMono.monotone (by omega)).trans hx1
      rw [segAmt_eq_len h1, div_self (D.edgeLen_pos i).ne']
    · by_cases heq : i = j
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        rw [segAmt_eq_sub hx1 (by rwa [← D.cumLen_succ])]
      · simp only [hlt, heq, ↓reduceIte]
        have h1 : x ≤ D.cumLen i := hx2.trans (D.cumLen_strictMono.monotone (by omega))
        rw [segAmt_eq_zero (D.edgeLen_pos i).le h1, zero_div]
  dsimp only [sidePt]
  rw [htail, zero_div, zero_mul, add_zero, zero_mul, add_zero]
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ i ∈ Finset.range (2 * D.k), (if i < j then 1 else if i = j then u else 0) * f i =
      (∑ i ∈ Finset.range j, f i) + u * f j := by
    intro f
    have hr1 : Finset.range (2 * D.k) = Finset.range (j + 1) ∪ Finset.Ico (j + 1) (2 * D.k) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) (2 * D.k)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hr1, Finset.sum_union hdisj]
    have h2 : ∑ i ∈ Finset.Ico (j + 1) (2 * D.k),
        (if i < j then 1 else if i = j then u else 0) * f i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi; rw [Finset.mem_Ico] at hi
      have h1 : ¬ i < j := by omega
      have h2 : i ≠ j := by omega
      simp [h1, h2]
    rw [h2, add_zero, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : i < j := Finset.mem_range.mp hi
      simp [hlt]
    · simp
  ext
  · dsimp only
    rw [Finset.sum_congr rfl fun i hi => by rw [hseg i hi], hsplit]
    dsimp only [sideVert, sideVertX]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  · dsimp only
    rw [Finset.sum_congr rfl fun i hi => by rw [hseg i hi], hsplit]
    dsimp only [sideVert, sideVertY]
    rw [Finset.sum_range_succ]; push_cast; ring

lemma sidePt_at_vert {j : ℕ} (hj : j ≤ 2 * D.k) : D.sidePt (D.cumLen j) = D.sideVert j := by
  by_cases hlt : j < 2 * D.k
  · have h := D.sidePt_on_edge hlt le_rfl (D.cumLen_strictMono.monotone (Nat.le_succ j))
    simpa using h
  · have heq : j = 2 * D.k := by omega
    subst heq
    have h1 : 2 * D.k - 1 < 2 * D.k := by have := D.hk; omega
    have h2 : 2 * D.k - 1 + 1 = 2 * D.k := by have := D.hk; omega
    have h := D.sidePt_on_edge h1 (D.cumLen_strictMono.monotone (Nat.sub_le (2 * D.k) 1)) (by rw [h2])
    have hu : (D.cumLen (2 * D.k) - D.cumLen (2 * D.k - 1)) / D.edgeLen (2 * D.k - 1) = 1 := by
      have : D.cumLen (2 * D.k) = D.cumLen (2 * D.k - 1) + D.edgeLen (2 * D.k - 1) := by
        rw [← D.cumLen_succ, h2]
      rw [this, add_sub_cancel_left, div_self (D.edgeLen_pos _).ne']
    rw [hu, h2] at h
    simpa using h

lemma sidePt_zero : D.sidePt 0 = (0, 0) := by
  have h := D.sidePt_at_vert (j := 0) (Nat.zero_le _)
  rw [D.cumLen_zero] at h
  simpa [sideVert, sideVertX_zero, sideVertY_zero] using h

lemma sidePt_L_U : D.sidePt D.L_U = ((D.S : ℝ), 0) := by
  have h := D.sidePt_at_vert (j := 2 * D.k) le_rfl
  simpa [L_U, sideVert, sideVertX_end, sideVertY_end] using h

lemma sidePt_cone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    let dx := (D.sidePt y).1 - (D.sidePt x).1
    let dy := (D.sidePt y).2 - (D.sidePt x).2
    (y - x) / Real.sqrt (1 + D.eps ^ 2) ≤ dx ∧ |dy| ≤ D.eps * dx ∧
      dx ^ 2 + dy ^ 2 ≤ (y - x) ^ 2 := by
  intro dx dy
  let Δ : Fin (2 * D.k + 1) → ℝ := fun i =>
    if h : i.val < 2 * D.k then
      segAmt (D.cumLen i.val) (D.edgeLen i.val) y - segAmt (D.cumLen i.val) (D.edgeLen i.val) x
    else
      max (y - D.L_U) 0 - max (x - D.L_U) 0
  let idx : Fin (2 * D.k + 1) → ℕ := fun i =>
    if i.val < 2 * D.k then i.val else 2 * D.k - 1
  have hidx_lt : ∀ i, idx i < 2 * D.k := by
    intro i; dsimp only [idx]; split_ifs with h
    · exact h
    · have := D.hk; omega
  have hΔ_nn : ∀ i, 0 ≤ Δ i := by
    intro i; dsimp only [Δ]; split_ifs
    · linarith [segAmt_mono (a := D.cumLen i.val) (L := D.edgeLen i.val) hxy]
    · have : max (x - D.L_U) 0 ≤ max (y - D.L_U) 0 := max_le_max_right 0 (by linarith)
      linarith
  have hsum_Δ : ∑ i : Fin (2 * D.k + 1), Δ i = y - x := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin (2 * D.k), Δ i.castSucc =
        (∑ j ∈ Finset.range (2 * D.k), segAmt (D.cumLen j) (D.edgeLen j) y) -
        (∑ j ∈ Finset.range (2 * D.k), segAmt (D.cumLen j) (D.edgeLen j) x) := by
      rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Δ, i.isLt]
    have h2 : Δ (Fin.last (2 * D.k)) = max (y - D.L_U) 0 - max (x - D.L_U) 0 := by
      simp [Δ]
    rw [h1, h2]
    have hy := D.sum_segAmt_add_tail (2 * D.k) y
    have hx' := D.sum_segAmt_add_tail (2 * D.k) x
    rw [max_eq_left (by linarith : 0 ≤ y)] at hy
    rw [max_eq_left hx] at hx'
    dsimp only [L_U]
    linarith
  have hdx_eq : dx = ∑ i : Fin (2 * D.k + 1), Δ i * ((D.A : ℝ) / D.edgeLen (idx i)) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin (2 * D.k), Δ i.castSucc * ((D.A : ℝ) / D.edgeLen (idx i.castSucc)) =
        (∑ j ∈ Finset.range (2 * D.k), (segAmt (D.cumLen j) (D.edgeLen j) y / D.edgeLen j) * (D.A : ℝ)) -
        (∑ j ∈ Finset.range (2 * D.k), (segAmt (D.cumLen j) (D.edgeLen j) x / D.edgeLen j) * (D.A : ℝ)) := by
      rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Δ, idx, Fin.val_castSucc, i.isLt, ↓reduceDIte, ↓reduceIte]
      ring
    have h2 : Δ (Fin.last (2 * D.k)) * ((D.A : ℝ) / D.edgeLen (idx (Fin.last (2 * D.k)))) =
        (max (y - D.L_U) 0 / D.edgeLen (2 * D.k - 1)) * (D.A : ℝ) -
        (max (x - D.L_U) 0 / D.edgeLen (2 * D.k - 1)) * (D.A : ℝ) := by
      simp only [Δ, idx, Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      ring
    rw [h1, h2]
    dsimp only [dx, sidePt]
    ring
  have hdy_eq : dy = ∑ i : Fin (2 * D.k + 1), Δ i * ((D.edgeDy (idx i) : ℝ) / D.edgeLen (idx i)) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin (2 * D.k), Δ i.castSucc * ((D.edgeDy (idx i.castSucc) : ℝ) / D.edgeLen (idx i.castSucc)) =
        (∑ j ∈ Finset.range (2 * D.k), (segAmt (D.cumLen j) (D.edgeLen j) y / D.edgeLen j) * (D.edgeDy j : ℝ)) -
        (∑ j ∈ Finset.range (2 * D.k), (segAmt (D.cumLen j) (D.edgeLen j) x / D.edgeLen j) * (D.edgeDy j : ℝ)) := by
      rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Δ, idx, Fin.val_castSucc, i.isLt, ↓reduceDIte, ↓reduceIte]
      ring
    have h2 : Δ (Fin.last (2 * D.k)) * ((D.edgeDy (idx (Fin.last (2 * D.k))) : ℝ) / D.edgeLen (idx (Fin.last (2 * D.k)))) =
        (max (y - D.L_U) 0 / D.edgeLen (2 * D.k - 1)) * (D.edgeDy (2 * D.k - 1) : ℝ) -
        (max (x - D.L_U) 0 / D.edgeLen (2 * D.k - 1)) * (D.edgeDy (2 * D.k - 1) : ℝ) := by
      simp only [Δ, idx, Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      ring
    rw [h1, h2]
    dsimp only [dy, sidePt]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdx_eq, ← hsum_Δ, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hle := (D.edgeLen_bounds (hidx_lt i)).2
    have hpos_s : 0 < Real.sqrt (1 + D.eps ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hfrac : 1 / Real.sqrt (1 + D.eps ^ 2) ≤ (D.A : ℝ) / D.edgeLen (idx i) := by
      rw [div_le_div_iff₀ hpos_s (D.edgeLen_pos _)]
      linarith
    calc Δ i / Real.sqrt (1 + D.eps ^ 2) = Δ i * (1 / Real.sqrt (1 + D.eps ^ 2)) := by ring
      _ ≤ Δ i * ((D.A : ℝ) / D.edgeLen (idx i)) := mul_le_mul_of_nonneg_left hfrac (hΔ_nn i)
  · rw [hdy_eq, hdx_eq, Finset.mul_sum]
    calc |∑ i : Fin (2 * D.k + 1), Δ i * ((D.edgeDy (idx i) : ℝ) / D.edgeLen (idx i))|
        ≤ ∑ i : Fin (2 * D.k + 1), |Δ i * ((D.edgeDy (idx i) : ℝ) / D.edgeLen (idx i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (2 * D.k + 1), D.eps * (Δ i * ((D.A : ℝ) / D.edgeLen (idx i))) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (hΔ_nn i), abs_div, abs_of_pos (D.edgeLen_pos _)]
          have habs := D.edgeDy_abs_le (hidx_lt i)
          have hdiv : |(D.edgeDy (idx i) : ℝ)| / D.edgeLen (idx i) ≤
              D.eps * ((D.A : ℝ) / D.edgeLen (idx i)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right habs (D.edgeLen_pos _).le
          calc Δ i * (|(D.edgeDy (idx i) : ℝ)| / D.edgeLen (idx i))
              ≤ Δ i * (D.eps * ((D.A : ℝ) / D.edgeLen (idx i))) :=
                mul_le_mul_of_nonneg_left hdiv (hΔ_nn i)
            _ = D.eps * (Δ i * ((D.A : ℝ) / D.edgeLen (idx i))) := by ring
  · rw [hdx_eq, hdy_eq, ← hsum_Δ]
    apply sum_unit_vec_norm_sq Finset.univ Δ
      (fun i => (D.A : ℝ) / D.edgeLen (idx i))
      (fun i => (D.edgeDy (idx i) : ℝ) / D.edgeLen (idx i))
      (fun i _ => hΔ_nn i)
    intro i _
    have hpos := (D.edgeLen_pos (idx i)).ne'
    have hsq := D.edgeLen_sq (idx i)
    field_simp [hpos]
    linarith

lemma sidePt_dist_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) ^ 2 / (1 + D.eps ^ 2) ≤ squaredDistance (D.sidePt x) (D.sidePt y) ∧
      squaredDistance (D.sidePt x) (D.sidePt y) ≤ (y - x) ^ 2 := by
  rcases D.sidePt_cone hx hxy with ⟨hdx, _, hnorm⟩
  have hsd : squaredDistance (D.sidePt x) (D.sidePt y) =
      ((D.sidePt y).1 - (D.sidePt x).1) ^ 2 + ((D.sidePt y).2 - (D.sidePt x).2) ^ 2 := by
    dsimp only [squaredDistance]; ring
  rw [hsd]
  refine ⟨?_, hnorm⟩
  have hnn : 0 ≤ (y - x) / Real.sqrt (1 + D.eps ^ 2) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hsq : ((y - x) / Real.sqrt (1 + D.eps ^ 2)) ^ 2 ≤ ((D.sidePt y).1 - (D.sidePt x).1) ^ 2 :=
    sq_le_sq' (by linarith) hdx
  rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith

lemma sidePt_symm {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ D.L_U) :
    (D.sidePt (D.L_U - x)).1 = (D.S : ℝ) - (D.sidePt x).1 ∧
      (D.sidePt (D.L_U - x)).2 = (D.sidePt x).2 := by
  have htail1 : max (D.L_U - x - D.L_U) 0 = 0 := max_eq_right (by linarith)
  have htail2 : max (x - D.L_U) 0 = 0 := max_eq_right (by linarith)
  have hseg_symm : ∀ j < 2 * D.k,
      segAmt (D.cumLen (2 * D.k - 1 - j)) (D.edgeLen (2 * D.k - 1 - j)) (D.L_U - x) =
        D.edgeLen j - segAmt (D.cumLen j) (D.edgeLen j) x := by
    intro j hj
    have hlen : D.edgeLen (2 * D.k - 1 - j) = D.edgeLen j := D.edgeLen_symm hj
    have hcum : D.cumLen (2 * D.k - 1 - j) = D.L_U - (D.cumLen j + D.edgeLen j) := by
      have h1 : 2 * D.k - 1 - j = 2 * D.k - (j + 1) := by omega
      rw [h1, D.cumLen_symm (by omega), D.cumLen_succ]
    rw [hlen, hcum]
    dsimp only [segAmt]
    have hL := (D.edgeLen_pos j).le
    have hsub : D.L_U - x - (D.L_U - (D.cumLen j + D.edgeLen j)) = D.cumLen j + D.edgeLen j - x := by ring
    rw [hsub]
    rcases le_total x (D.cumLen j) with h1 | h1
    · rw [max_eq_left (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith), min_eq_left hL]
      ring
    · rcases le_total x (D.cumLen j + D.edgeLen j) with h2 | h2
      · rw [max_eq_left (by linarith), min_eq_left (by linarith),
          max_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [max_eq_right (by linarith), min_eq_left hL,
          max_eq_left (by linarith), min_eq_right (by linarith)]
        ring
  have hpair : ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range (2 * D.k), f j = ∑ j ∈ Finset.range (2 * D.k), f (2 * D.k - 1 - j) := by
    intro f
    refine Finset.sum_bij (fun i _ => 2 * D.k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨2 * D.k - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi; congr 1; omega
  dsimp only [sidePt]
  rw [htail1, htail2, zero_div, zero_mul, add_zero, zero_mul, add_zero]
  constructor
  · rw [hpair]
    have h1 : ∑ j ∈ Finset.range (2 * D.k),
        (segAmt (D.cumLen (2 * D.k - 1 - j)) (D.edgeLen (2 * D.k - 1 - j)) (D.L_U - x) /
          D.edgeLen (2 * D.k - 1 - j)) * (D.A : ℝ) =
        ∑ j ∈ Finset.range (2 * D.k),
          ((D.A : ℝ) - (segAmt (D.cumLen j) (D.edgeLen j) x / D.edgeLen j) * (D.A : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [hseg_symm j hj', D.edgeLen_symm hj']
      have hne := (D.edgeLen_pos j).ne'
      field_simp [hne]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hS : (2 * D.k : ℕ) * (D.A : ℝ) = (D.S : ℝ) := by dsimp only [S]; push_cast; ring
    linarith
  · rw [hpair]
    have h1 : ∑ j ∈ Finset.range (2 * D.k),
        (segAmt (D.cumLen (2 * D.k - 1 - j)) (D.edgeLen (2 * D.k - 1 - j)) (D.L_U - x) /
          D.edgeLen (2 * D.k - 1 - j)) * (D.edgeDy (2 * D.k - 1 - j) : ℝ) =
        ∑ j ∈ Finset.range (2 * D.k),
          (-(D.edgeDy j : ℝ) + (segAmt (D.cumLen j) (D.edgeLen j) x / D.edgeLen j) * (D.edgeDy j : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [hseg_symm j hj', D.edgeLen_symm hj', D.edgeDy_symm hj']
      have hne := (D.edgeLen_pos j).ne'
      push_cast
      field_simp [hne]
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsum0 : ∑ j ∈ Finset.range (2 * D.k), (D.edgeDy j : ℝ) = 0 := by
      have := D.sideVertY_end
      dsimp only [sideVertY] at this
      exact_mod_cast this
    linarith

lemma sidePt_coords_bounds {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ D.L_U) :
    0 ≤ (D.sidePt x).1 ∧ (D.sidePt x).1 ≤ (D.S : ℝ) ∧ (D.sidePt x).2 ≤ 0 ∧
      |(D.sidePt x).2| ≤ D.eps * (D.sidePt x).1 ∧
      |(D.sidePt x).2| ≤ D.eps * ((D.S : ℝ) - (D.sidePt x).1) := by
  have hc1 := D.sidePt_cone le_rfl hx0
  rw [D.sidePt_zero] at hc1
  have hc2 := D.sidePt_cone hx0 hxL
  rw [D.sidePt_L_U] at hc2
  have hdx1 : 0 ≤ (D.sidePt x).1 := by
    have : 0 ≤ (x - 0) / Real.sqrt (1 + D.eps ^ 2) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith [hc1.1]
  have hdx2 : (D.sidePt x).1 ≤ (D.S : ℝ) := by
    have : 0 ≤ (D.L_U - x) / Real.sqrt (1 + D.eps ^ 2) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith [hc2.1]
  have hy_nonpos : (D.sidePt x).2 ≤ 0 := by
    -- x lies in some edge [cumLen j, cumLen (j+1)], convex combination of two vertices with y ≤ 0
    have hex : ∃ j < 2 * D.k, D.cumLen j ≤ x ∧ x ≤ D.cumLen (j + 1) := by
      by_contra hno
      push Not at hno
      have hlt : ∀ j ≤ 2 * D.k, D.cumLen j < x := by
        intro j
        induction j with
        | zero => intro _; rw [D.cumLen_zero]; by_contra hle; push Not at hle
                  have hx0' : x = 0 := le_antisymm hle hx0
                  have := hno 0 (by have := D.hk; omega) (by rw [hx0', D.cumLen_zero])
                  linarith [D.cumLen_nonneg 1]
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          exact hno j (by omega) h1.le
      have := hlt (2 * D.k) le_rfl
      dsimp only [L_U] at hxL
      linarith
    rcases hex with ⟨j, hj, h1, h2⟩
    have heq := D.sidePt_on_edge hj h1 h2
    rw [heq]
    dsimp only [sideVert]
    have hu0 : 0 ≤ (x - D.cumLen j) / D.edgeLen j := div_nonneg (by linarith) (D.edgeLen_pos j).le
    have hu1 : (x - D.cumLen j) / D.edgeLen j ≤ 1 := by
      rw [div_le_one (D.edgeLen_pos j)]; linarith [D.cumLen_succ j]
    have hy0 : (D.sideVertY j : ℝ) ≤ 0 := by exact_mod_cast D.sideVertY_nonpos hj.le
    have hy1 : (D.sideVertY (j + 1) : ℝ) ≤ 0 := by exact_mod_cast D.sideVertY_nonpos hj
    nlinarith
  have habs1 : |(D.sidePt x).2| ≤ D.eps * (D.sidePt x).1 := by
    simpa using hc1.2.1
  have habs2 : |(D.sidePt x).2| ≤ D.eps * ((D.S : ℝ) - (D.sidePt x).1) := by
    have := hc2.2.1
    simpa [abs_neg] using this
  exact ⟨hdx1, hdx2, hy_nonpos, habs1, habs2⟩

-- Full boundary parameterization on [0, 4 * L_U)
noncomputable def bdryPt (s : ℝ) : Point :=
  if s < D.L_U then D.rot 0 (D.sidePt s)
  else if s < 2 * D.L_U then D.rot 1 (D.sidePt (s - D.L_U))
  else if s < 3 * D.L_U then D.rot 2 (D.sidePt (s - 2 * D.L_U))
  else D.rot 3 (D.sidePt (s - 3 * D.L_U))

lemma bdryPt_side (r : ℕ) (hr : r < 4) {x : ℝ} (hx0 : 0 ≤ x) (hxL : x < D.L_U) :
    D.bdryPt ((r : ℝ) * D.L_U + x) = D.rot r (D.sidePt x) := by
  have hL := D.L_U_pos
  dsimp only [bdryPt]
  interval_cases r
  · simp [hxL]
  · push_cast; rw [if_neg (by linarith), if_pos (by linarith)]; congr 1; ring_nf
  · push_cast; rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]; congr 1; ring_nf
  · push_cast; rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; congr 1; ring_nf

lemma bdryPt_mem_frontier {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s < 4 * D.L_U) :
    D.bdryPt s ∈ frontier (region D.toInput) := by
  have hside : ∀ r < 4, ∀ x ∈ Set.Icc 0 D.L_U, D.rot r (D.sidePt x) ∈ frontier (region D.toInput) := by
    intro r hr x hx
    have hex : ∃ j < 2 * D.k, D.cumLen j ≤ x ∧ x ≤ D.cumLen (j + 1) := by
      by_contra hno
      push Not at hno
      have hlt : ∀ j ≤ 2 * D.k, D.cumLen j < x := by
        intro j
        induction j with
        | zero =>
          intro _; rw [D.cumLen_zero]
          by_contra hle; push Not at hle
          have hx0' : x = 0 := le_antisymm hle hx.1
          have := hno 0 (by have := D.hk; omega) (by rw [hx0', D.cumLen_zero])
          linarith [D.cumLen_nonneg 1]
        | succ j ih =>
          intro hj
          exact hno j (by omega) (ih (by omega)).le
      have := hlt (2 * D.k) le_rfl
      dsimp only [L_U] at hx
      linarith [hx.2]
    rcases hex with ⟨j, hj, h1, h2⟩
    rw [D.mem_frontier_iff_edge]
    refine ⟨r * (2 * D.k) + j, by have : r * (2 * D.k) ≤ 3 * (2 * D.k) := Nat.mul_le_mul_right _ (by omega); omega, (x - D.cumLen j) / D.edgeLen j, ?_, ?_⟩
    · constructor
      · exact div_nonneg (by linarith) (D.edgeLen_pos j).le
      · rw [div_le_one (D.edgeLen_pos j)]; linarith [D.cumLen_succ j]
    · rw [D.sidePt_on_edge hj h1 h2, D.rot_affine r _ _ (by ring),
        ← D.vert_on_side r j hj.le, ← D.vert_on_side r (j + 1) hj]
      have hidx : r * (2 * D.k) + j + 1 = r * (2 * D.k) + (j + 1) := by ring
      rw [hidx]
  dsimp only [bdryPt]
  split_ifs with h1 h2 h3
  · exact hside 0 (by omega) s ⟨hs0, h1.le⟩
  · exact hside 1 (by omega) (s - D.L_U) ⟨by linarith, by linarith⟩
  · exact hside 2 (by omega) (s - 2 * D.L_U) ⟨by linarith, by linarith⟩
  · exact hside 3 (by omega) (s - 3 * D.L_U) ⟨by linarith, by linarith⟩

lemma mem_frontier_exists_bdryPt {p : Point} (hp : p ∈ frontier (region D.toInput)) :
    ∃ s ∈ Set.Ico 0 (4 * D.L_U), D.bdryPt s = p := by
  rw [D.mem_frontier_iff_edge] at hp
  rcases hp with ⟨idx, hidx, u, hu, rfl⟩
  let r := idx / (2 * D.k)
  let j := idx % (2 * D.k)
  have hj : j < 2 * D.k := Nat.mod_lt _ (by have := D.hk; omega)
  have hr : r < 4 := Nat.div_lt_of_lt_mul (by linarith : idx < 2 * D.k * 4)
  have hidx_eq : idx = r * (2 * D.k) + j := by
    have := Nat.div_add_mod idx (2 * D.k); dsimp only [r, j]; linarith
  let x := D.cumLen j + u * D.edgeLen j
  have hx1 : D.cumLen j ≤ x := by
    dsimp only [x]; nlinarith [hu.1, D.edgeLen_pos j]
  have hx2 : x ≤ D.cumLen (j + 1) := by
    dsimp only [x]; rw [D.cumLen_succ]; nlinarith [hu.2, D.edgeLen_pos j]
  have hx0 : 0 ≤ x := (D.cumLen_nonneg j).trans hx1
  have hxL : x ≤ D.L_U := hx2.trans (D.cumLen_strictMono.monotone (by omega))
  have hpt : D.rot r (D.sidePt x) =
      ((1 - u) * (D.vert idx).1 + u * (D.vert (idx + 1)).1,
       (1 - u) * (D.vert idx).2 + u * (D.vert (idx + 1)).2) := by
    have hu_eq : (x - D.cumLen j) / D.edgeLen j = u := by
      dsimp only [x]; field_simp [(D.edgeLen_pos j).ne']; ring
    rw [D.sidePt_on_edge hj hx1 hx2, hu_eq, D.rot_affine r _ _ (by ring),
      ← D.vert_on_side r j hj.le, ← D.vert_on_side r (j + 1) hj]
    have h1 : r * (2 * D.k) + j = idx := hidx_eq.symm
    have h2 : r * (2 * D.k) + (j + 1) = idx + 1 := by omega
    rw [h1, h2]
  by_cases hxlt : x < D.L_U
  · refine ⟨(r : ℝ) * D.L_U + x, ⟨?_, ?_⟩, ?_⟩
    · have : (0 : ℝ) ≤ (r : ℝ) * D.L_U := mul_nonneg (Nat.cast_nonneg _) D.L_U_pos.le
      linarith
    · have hr3 : (r : ℝ) ≤ 3 := by exact_mod_cast (by omega : r ≤ 3)
      nlinarith [D.L_U_pos]
    · rw [D.bdryPt_side r hr hx0 hxlt, hpt]
  · have hx_eq : x = D.L_U := le_antisymm hxL (not_lt.mp hxlt)
    have hrot_end : D.rot r (D.sidePt x) = D.rot ((r + 1) % 4) (D.sidePt 0) := by
      rw [hx_eq, show D.L_U = D.cumLen (2 * D.k) from rfl, D.sidePt_at_vert (j := 2 * D.k) le_rfl, D.rot_sideVert_end r,
        ← D.rot_mod (r + 1), ← D.cumLen_zero, ← D.sidePt_at_vert (j := 0) (Nat.zero_le _)]
    refine ⟨(((r + 1) % 4 : ℕ) : ℝ) * D.L_U + 0, ⟨?_, ?_⟩, ?_⟩
    · have : (0 : ℝ) ≤ (((r + 1) % 4 : ℕ) : ℝ) * D.L_U := mul_nonneg (Nat.cast_nonneg _) D.L_U_pos.le
      linarith
    · have hr3 : (((r + 1) % 4 : ℕ) : ℝ) ≤ 3 := by
        exact_mod_cast (by have := Nat.mod_lt (r + 1) (by omega : 0 < 4); omega : (r + 1) % 4 ≤ 3)
      nlinarith [D.L_U_pos]
    · rw [D.bdryPt_side ((r + 1) % 4) (Nat.mod_lt _ (by omega)) le_rfl D.L_U_pos, ← hrot_end, hpt]

-- Reflection across diagonal y = x preserves the boundary and reverses orientation!
def diagRefl (p : Point) : Point := (p.2, p.1)

lemma diagRefl_isometry (p q : Point) :
    squaredDistance (diagRefl p) (diagRefl q) = squaredDistance p q := by
  dsimp only [diagRefl, squaredDistance]; ring

lemma diagRefl_bdryPt {s : ℝ} (hs0 : 0 < s) (hs4 : s < 4 * D.L_U) :
    diagRefl (D.bdryPt s) = D.bdryPt (4 * D.L_U - s) := by
  have hL := D.L_U_pos
  have hstep : ∀ (r : ℕ) (hr : r < 4) (x : ℝ), 0 < x → x < D.L_U →
      diagRefl (D.rot r (D.sidePt x)) = D.rot (3 - r) (D.sidePt (D.L_U - x)) := by
    intro r hr x hx0 hxL
    rcases D.sidePt_symm hx0.le hxL.le with ⟨h1, h2⟩
    dsimp only [diagRefl, rot]
    interval_cases r <;> ext <;> simp [h1, h2]
  have hcorner : ∀ (r : ℕ) (hr : r < 4), r ≠ 0 →
      diagRefl (D.rot r (D.sidePt 0)) = D.rot (4 - r) (D.sidePt 0) := by
    intro r hr hne
    rw [D.sidePt_zero]
    dsimp only [diagRefl, rot]
    interval_cases r <;> simp at hne ⊢
  -- Split by which side s lies in
  by_cases h1 : s < D.L_U
  · rw [show s = (0 : ℕ) * D.L_U + s by simp, D.bdryPt_side 0 (by omega) hs0.le h1]
    have h4 : 4 * D.L_U - ((0 : ℕ) * D.L_U + s) = (3 : ℕ) * D.L_U + (D.L_U - s) := by push_cast; ring
    rw [h4, D.bdryPt_side 3 (by omega) (by linarith) (by linarith)]
    exact hstep 0 (by omega) s hs0 h1
  · by_cases h1e : s = D.L_U
    · subst h1e
      have hlhs : D.bdryPt D.L_U = D.rot 1 (D.sidePt 0) := by
        rw [show D.L_U = (1 : ℕ) * D.L_U + 0 by simp]
        exact D.bdryPt_side 1 (by omega) le_rfl hL
      have hrhs : D.bdryPt (4 * D.L_U - D.L_U) = D.rot 3 (D.sidePt 0) := by
        rw [show 4 * D.L_U - D.L_U = (3 : ℕ) * D.L_U + 0 by push_cast; ring]
        exact D.bdryPt_side 3 (by omega) le_rfl hL
      rw [hlhs, hrhs]
      exact hcorner 1 (by omega) (by omega)
    · by_cases h2 : s < 2 * D.L_U
      · have hs1 : 0 < s - D.L_U := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e))
        rw [show s = (1 : ℕ) * D.L_U + (s - D.L_U) by push_cast; ring,
          D.bdryPt_side 1 (by omega) hs1.le (by linarith)]
        have h4 : 4 * D.L_U - ((1 : ℕ) * D.L_U + (s - D.L_U)) = (2 : ℕ) * D.L_U + (D.L_U - (s - D.L_U)) := by
          push_cast; ring
        rw [h4, D.bdryPt_side 2 (by omega) (by linarith) (by linarith)]
        exact hstep 1 (by omega) (s - D.L_U) hs1 (by linarith)
      · by_cases h2e : s = 2 * D.L_U
        · subst h2e
          have hlhs : D.bdryPt (2 * D.L_U) = D.rot 2 (D.sidePt 0) := by
            rw [show 2 * D.L_U = (2 : ℕ) * D.L_U + 0 by push_cast; ring]
            exact D.bdryPt_side 2 (by omega) le_rfl hL
          have hrhs : D.bdryPt (4 * D.L_U - 2 * D.L_U) = D.rot 2 (D.sidePt 0) := by
            rw [show 4 * D.L_U - 2 * D.L_U = (2 : ℕ) * D.L_U + 0 by push_cast; ring]
            exact D.bdryPt_side 2 (by omega) le_rfl hL
          rw [hlhs, hrhs]
          exact hcorner 2 (by omega) (by omega)
        · by_cases h3 : s < 3 * D.L_U
          · have hs2 : 0 < s - 2 * D.L_U := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2e))
            rw [show s = (2 : ℕ) * D.L_U + (s - 2 * D.L_U) by push_cast; ring,
              D.bdryPt_side 2 (by omega) hs2.le (by linarith)]
            have h4 : 4 * D.L_U - ((2 : ℕ) * D.L_U + (s - 2 * D.L_U)) =
                (1 : ℕ) * D.L_U + (D.L_U - (s - 2 * D.L_U)) := by push_cast; ring
            rw [h4, D.bdryPt_side 1 (by omega) (by linarith) (by linarith)]
            exact hstep 2 (by omega) (s - 2 * D.L_U) hs2 (by linarith)
          · by_cases h3e : s = 3 * D.L_U
            · subst h3e
              have hlhs : D.bdryPt (3 * D.L_U) = D.rot 3 (D.sidePt 0) := by
                rw [show 3 * D.L_U = (3 : ℕ) * D.L_U + 0 by push_cast; ring]
                exact D.bdryPt_side 3 (by omega) le_rfl hL
              have hrhs : D.bdryPt (4 * D.L_U - 3 * D.L_U) = D.rot 1 (D.sidePt 0) := by
                rw [show 4 * D.L_U - 3 * D.L_U = (1 : ℕ) * D.L_U + 0 by push_cast; ring]
                exact D.bdryPt_side 1 (by omega) le_rfl hL
              rw [hlhs, hrhs]
              exact hcorner 3 (by omega) (by omega)
            · have hs3 : 0 < s - 3 * D.L_U := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h3e))
              rw [show s = (3 : ℕ) * D.L_U + (s - 3 * D.L_U) by push_cast; ring,
                D.bdryPt_side 3 (by omega) hs3.le (by linarith)]
              have h4 : 4 * D.L_U - ((3 : ℕ) * D.L_U + (s - 3 * D.L_U)) =
                  (0 : ℕ) * D.L_U + (D.L_U - (s - 3 * D.L_U)) := by push_cast; ring
              rw [h4, D.bdryPt_side 0 (by omega) (by linarith) (by linarith)]
              exact hstep 3 (by omega) (s - 3 * D.L_U) hs3 (by linarith)

-- Fundamental cone inner-product monotonicity & contraction lemmas
lemma cone_dot_ge {u₁ u₂ v₁ v₂ : ℝ} (hu1 : 0 ≤ u₁) (_hv1 : 0 ≤ v₁)
    (hu : |u₂| ≤ D.eps * u₁) (hv : |v₂| ≤ D.eps * v₁) :
    (1 - D.eps ^ 2) * (u₁ * v₁) ≤ u₁ * v₁ + u₂ * v₂ := by
  have h1 : |u₂ * v₂| ≤ D.eps ^ 2 * (u₁ * v₁) := by
    rw [abs_mul]
    have hmul := mul_le_mul hu hv (abs_nonneg v₂) (mul_nonneg D.eps_pos.le hu1)
    nlinarith
  linarith [(abs_le.mp h1).1]

lemma sidePt_dist_strictMono_right {x y₁ y₂ : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y₁) (hy : y₁ < y₂) :
    squaredDistance (D.sidePt x) (D.sidePt y₁) < squaredDistance (D.sidePt x) (D.sidePt y₂) := by
  have hc1 := D.sidePt_cone hx hxy
  have hc2 := D.sidePt_cone (hx.trans hxy) hy.le
  set u₁ := (D.sidePt y₁).1 - (D.sidePt x).1
  set u₂ := (D.sidePt y₁).2 - (D.sidePt x).2
  set w₁ := (D.sidePt y₂).1 - (D.sidePt y₁).1
  set w₂ := (D.sidePt y₂).2 - (D.sidePt y₁).2
  have hu1 : 0 ≤ u₁ := le_trans (div_nonneg (by linarith) (Real.sqrt_nonneg _)) hc1.1
  have hw1 : 0 < w₁ := lt_of_lt_of_le (div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))) hc2.1
  have hdot := D.cone_dot_ge hu1 hw1.le hc1.2.1 hc2.2.1
  have heps : D.eps ^ 2 < 1 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
  have hdiff : squaredDistance (D.sidePt x) (D.sidePt y₂) - squaredDistance (D.sidePt x) (D.sidePt y₁) =
      (w₁ ^ 2 + w₂ ^ 2) + 2 * (u₁ * w₁ + u₂ * w₂) := by
    dsimp only [squaredDistance, u₁, u₂, w₁, w₂]; ring
  have hpos1 : 0 < w₁ ^ 2 + w₂ ^ 2 := by positivity
  have hnn2 : 0 ≤ u₁ * w₁ + u₂ * w₂ := le_trans (mul_nonneg (by linarith) (mul_nonneg hu1 hw1.le)) hdot
  linarith

lemma cone_step_comparison {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (h12 : x₁ ≤ x₂)
    (hy₁ : x₁ < y₁) (hy₂ : x₂ < y₂)
    (hdist : squaredDistance (D.sidePt x₁) (D.sidePt y₁) ≤ squaredDistance (D.sidePt x₂) (D.sidePt y₂)) :
    y₁ ≤ y₂ ∧
      ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ 2 * squaredDistance (D.sidePt x₁) (D.sidePt x₂) ≤
        squaredDistance (D.sidePt y₁) (D.sidePt y₂) := by
  have heps : D.eps ^ 2 < 1 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
  have hcu := D.sidePt_cone hx₁ hy₁.le
  have hcv := D.sidePt_cone (hx₁.trans h12) hy₂.le
  have hca := D.sidePt_cone hx₁ h12
  set u₁ := (D.sidePt y₁).1 - (D.sidePt x₁).1
  set u₂ := (D.sidePt y₁).2 - (D.sidePt x₁).2
  set v₁ := (D.sidePt y₂).1 - (D.sidePt x₂).1
  set v₂ := (D.sidePt y₂).2 - (D.sidePt x₂).2
  set a₁ := (D.sidePt x₂).1 - (D.sidePt x₁).1
  set a₂ := (D.sidePt x₂).2 - (D.sidePt x₁).2
  set b₁ := (D.sidePt y₂).1 - (D.sidePt y₁).1
  set b₂ := (D.sidePt y₂).2 - (D.sidePt y₁).2
  have hu1 : 0 < u₁ := lt_of_lt_of_le (div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))) hcu.1
  have hv1 : 0 < v₁ := lt_of_lt_of_le (div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))) hcv.1
  have ha1 : 0 ≤ a₁ := le_trans (div_nonneg (by linarith) (Real.sqrt_nonneg _)) hca.1
  have hsum_cone : |u₂ + v₂| ≤ D.eps * (u₁ + v₁) := by
    calc |u₂ + v₂| ≤ |u₂| + |v₂| := abs_add_le _ _
      _ ≤ D.eps * u₁ + D.eps * v₁ := add_le_add hcu.2.1 hcv.2.1
      _ = D.eps * (u₁ + v₁) := by ring
  have hid : squaredDistance (D.sidePt x₂) (D.sidePt y₂) - squaredDistance (D.sidePt x₁) (D.sidePt y₁) =
      (u₁ + v₁) * (b₁ - a₁) + (u₂ + v₂) * (b₂ - a₂) := by
    dsimp only [squaredDistance, u₁, u₂, v₁, v₂, a₁, a₂, b₁, b₂]; ring
  have hge0 : 0 ≤ (u₁ + v₁) * b₁ + (u₂ + v₂) * b₂ - ((u₁ + v₁) * a₁ + (u₂ + v₂) * a₂) := by
    linarith
  have hy_le : y₁ ≤ y₂ := by
    by_contra hlt
    push Not at hlt
    have hcb' := D.sidePt_cone (hx₁.trans (h12.trans hy₂.le)) hlt.le
    have hb1' : 0 < -b₁ := by
      have := lt_of_lt_of_le (div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))) hcb'.1
      dsimp only [b₁]; linarith
    have hb_cone' : |-b₂| ≤ D.eps * (-b₁) := by
      have := hcb'.2.1; dsimp only [b₁, b₂] at *; simpa [neg_sub] using this
    have hd1 := D.cone_dot_ge (by linarith : 0 ≤ u₁ + v₁) hb1'.le hsum_cone hb_cone'
    have hd2 := D.cone_dot_ge (by linarith : 0 ≤ u₁ + v₁) ha1 hsum_cone hca.2.1
    have hpos : 0 < (u₁ + v₁) * (-b₁) + (u₂ + v₂) * (-b₂) :=
      lt_of_lt_of_le (mul_pos (by linarith) (mul_pos (by linarith) hb1')) hd1
    have hnn : 0 ≤ (u₁ + v₁) * a₁ + (u₂ + v₂) * a₂ :=
      le_trans (mul_nonneg (by linarith) (mul_nonneg (by linarith) ha1)) hd2
    linarith
  refine ⟨hy_le, ?_⟩
  have hd_a := D.cone_dot_ge (by linarith : 0 ≤ u₁ + v₁) ha1 hsum_cone hca.2.1
  have hd_b_ge : (1 - D.eps ^ 2) * ((u₁ + v₁) * a₁) ≤ (u₁ + v₁) * b₁ + (u₂ + v₂) * b₂ := by linarith
  have hcs : ((u₁ + v₁) * b₁ + (u₂ + v₂) * b₂) ^ 2 ≤
      ((u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    have hsq : 0 ≤ ((u₁ + v₁) * b₂ - (u₂ + v₂) * b₁) ^ 2 := sq_nonneg _
    have hid2 : ((u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2) * (b₁ ^ 2 + b₂ ^ 2) -
        ((u₁ + v₁) * b₁ + (u₂ + v₂) * b₂) ^ 2 = ((u₁ + v₁) * b₂ - (u₂ + v₂) * b₁) ^ 2 := by ring
    linarith only [hsq, hid2]
  have hnorm_uv : (u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2 ≤ (1 + D.eps ^ 2) * (u₁ + v₁) ^ 2 := by
    have hsq : (u₂ + v₂) ^ 2 ≤ (D.eps * (u₁ + v₁)) ^ 2 := by
      rw [← sq_abs (u₂ + v₂)]
      exact sq_le_sq' (by linarith [abs_nonneg (u₂ + v₂), mul_nonneg D.eps_pos.le (by linarith : 0 ≤ u₁ + v₁)]) hsum_cone
    have heq : (D.eps * (u₁ + v₁)) ^ 2 = D.eps ^ 2 * (u₁ + v₁) ^ 2 := by ring
    linarith only [hsq, heq]
  have hnorm_a : a₁ ^ 2 + a₂ ^ 2 ≤ (1 + D.eps ^ 2) * a₁ ^ 2 := by
    have hsq : a₂ ^ 2 ≤ (D.eps * a₁) ^ 2 := by
      rw [← sq_abs a₂]
      exact sq_le_sq' (by linarith [abs_nonneg a₂, mul_nonneg D.eps_pos.le ha1]) hca.2.1
    have heq : (D.eps * a₁) ^ 2 = D.eps ^ 2 * a₁ ^ 2 := by ring
    linarith only [hsq, heq]
  have hlhs_nn : 0 ≤ (1 - D.eps ^ 2) * ((u₁ + v₁) * a₁) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) ha1)
  have hsq_b : ((1 - D.eps ^ 2) * ((u₁ + v₁) * a₁)) ^ 2 ≤
      ((u₁ + v₁) * b₁ + (u₂ + v₂) * b₂) ^ 2 := sq_le_sq' (by linarith only [hlhs_nn, hd_b_ge]) hd_b_ge
  have hchain : (1 - D.eps ^ 2) ^ 2 * (u₁ + v₁) ^ 2 * a₁ ^ 2 ≤
      (1 + D.eps ^ 2) * (u₁ + v₁) ^ 2 * (b₁ ^ 2 + b₂ ^ 2) := by
    have h1 : (1 - D.eps ^ 2) ^ 2 * (u₁ + v₁) ^ 2 * a₁ ^ 2 =
        ((1 - D.eps ^ 2) * ((u₁ + v₁) * a₁)) ^ 2 := by ring
    rw [h1]
    exact hsq_b.trans (hcs.trans (mul_le_mul_of_nonneg_right hnorm_uv (by positivity)))
  have huv_pos : 0 < (u₁ + v₁) ^ 2 := by positivity
  have hcancel : (1 - D.eps ^ 2) ^ 2 * a₁ ^ 2 ≤ (1 + D.eps ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    have hchain' : (u₁ + v₁) ^ 2 * ((1 - D.eps ^ 2) ^ 2 * a₁ ^ 2) ≤
        (u₁ + v₁) ^ 2 * ((1 + D.eps ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) := by
      calc (u₁ + v₁) ^ 2 * ((1 - D.eps ^ 2) ^ 2 * a₁ ^ 2)
          = (1 - D.eps ^ 2) ^ 2 * (u₁ + v₁) ^ 2 * a₁ ^ 2 := by ring
        _ ≤ (1 + D.eps ^ 2) * (u₁ + v₁) ^ 2 * (b₁ ^ 2 + b₂ ^ 2) := hchain
        _ = (u₁ + v₁) ^ 2 * ((1 + D.eps ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) := by ring
    exact le_of_mul_le_mul_left hchain' huv_pos
  have hsd_a : squaredDistance (D.sidePt x₁) (D.sidePt x₂) = a₁ ^ 2 + a₂ ^ 2 := by
    dsimp only [squaredDistance, a₁, a₂]; ring
  have hsd_b : squaredDistance (D.sidePt y₁) (D.sidePt y₂) = b₁ ^ 2 + b₂ ^ 2 := by
    dsimp only [squaredDistance, b₁, b₂]; ring
  rw [hsd_a, hsd_b, div_pow]
  have hden : (0 : ℝ) < (1 + D.eps ^ 2) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  calc (1 - D.eps ^ 2) ^ 2 * (a₁ ^ 2 + a₂ ^ 2)
      ≤ (1 - D.eps ^ 2) ^ 2 * ((1 + D.eps ^ 2) * a₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_a (sq_nonneg _)
    _ = (1 + D.eps ^ 2) * ((1 - D.eps ^ 2) ^ 2 * a₁ ^ 2) := by ring
    _ ≤ (1 + D.eps ^ 2) * ((1 + D.eps ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcancel (by positivity)
    _ = (b₁ ^ 2 + b₂ ^ 2) * (1 + D.eps ^ 2) ^ 2 := by ring

-- Greedy step along side 0 (extended ray)
lemma exists_greedyStep {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    ∃ y > x, squaredDistance (D.sidePt x) (D.sidePt y) = d ^ 2 := by
  let f : ℝ → ℝ := fun y => squaredDistance (D.sidePt x) (D.sidePt y)
  have hf_cont : Continuous f := by
    dsimp only [f, squaredDistance]
    have := D.sidePt_continuous
    fun_prop
  have hf0 : f x = 0 := by simp [f, squaredDistance]
  have hf_hi : d ^ 2 ≤ f (x + 2 * d) := by
    have h1 := (D.sidePt_dist_bounds hx (by linarith : x ≤ x + 2 * d)).1
    have heps : 1 + D.eps ^ 2 ≤ 4 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
    have h2 : d ^ 2 ≤ (x + 2 * d - x) ^ 2 / (1 + D.eps ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact h2.trans h1
  have hmem : d ^ 2 ∈ Set.Icc (f x) (f (x + 2 * d)) := ⟨by rw [hf0]; positivity, hf_hi⟩
  rcases intermediate_value_Icc (by linarith : x ≤ x + 2 * d) hf_cont.continuousOn hmem with
    ⟨y, hy_icc, hy_eq⟩
  refine ⟨y, ?_, hy_eq⟩
  rcases eq_or_lt_of_le hy_icc.1 with rfl | hlt
  · rw [hf0] at hy_eq; nlinarith
  · exact hlt

noncomputable def greedyStep (d x : ℝ) : ℝ :=
  if h : 0 < d ∧ 0 ≤ x then Classical.choose (D.exists_greedyStep h.1 h.2) else x

lemma greedyStep_spec {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    x < D.greedyStep d x ∧ squaredDistance (D.sidePt x) (D.sidePt (D.greedyStep d x)) = d ^ 2 := by
  dsimp only [greedyStep]
  rw [dif_pos ⟨hd, hx⟩]
  exact Classical.choose_spec (D.exists_greedyStep hd hx)

lemma greedyStep_unique {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hxy : x < y)
    (hdist : squaredDistance (D.sidePt x) (D.sidePt y) = d ^ 2) :
    y = D.greedyStep d x := by
  rcases D.greedyStep_spec hd hx with ⟨hgt, hsd⟩
  rcases lt_trichotomy y (D.greedyStep d x) with hlt | heq | hgt'
  · have := D.sidePt_dist_strictMono_right hx hxy.le hlt; linarith
  · exact heq
  · have := D.sidePt_dist_strictMono_right hx hgt.le hgt'; linarith

lemma greedyStep_bounds {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    x + d ≤ D.greedyStep d x ∧ D.greedyStep d x ≤ x + d * Real.sqrt (1 + D.eps ^ 2) := by
  rcases D.greedyStep_spec hd hx with ⟨hgt, hsd⟩
  rcases D.sidePt_dist_bounds hx hgt.le with ⟨hlo, hhi⟩
  rw [hsd] at hlo hhi
  constructor
  · nlinarith
  · have hsq : (D.greedyStep d x - x) ^ 2 ≤ (d * Real.sqrt (1 + D.eps ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (div_le_iff₀ (by positivity)).mp hlo
    have hrhs : 0 ≤ d * Real.sqrt (1 + D.eps ^ 2) := mul_nonneg hd.le (Real.sqrt_nonneg _)
    nlinarith

lemma greedyStep_lipschitz {d₁ d₂ x₁ x₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    |D.greedyStep d₂ x₂ - D.greedyStep d₁ x₁| ≤ 2 * |d₂ - d₁| + 2 * |x₂ - x₁| := by
  -- Bound via triangle inequality through (d₁, x₂):
  -- Part 1: fixed x = x₂, vary d₁ -> d₂
  have hvar_d : ∀ {a b x : ℝ}, 0 < a → a ≤ b → 0 ≤ x →
      0 ≤ D.greedyStep b x - D.greedyStep a x ∧
        D.greedyStep b x - D.greedyStep a x ≤ 2 * (b - a) := by
    intro a b x ha hab hx
    rcases D.greedyStep_spec ha hx with ⟨hga, hsda⟩
    rcases D.greedyStep_spec (ha.trans_le hab) hx with ⟨hgb, hsdb⟩
    have hle : D.greedyStep a x ≤ D.greedyStep b x := by
      by_contra hlt; push Not at hlt
      have := D.sidePt_dist_strictMono_right hx hgb.le hlt
      nlinarith
    refine ⟨by linarith, ?_⟩
    have hcu := D.sidePt_cone hx hga.le
    have hcv := D.sidePt_cone hx hgb.le
    have hcb := D.sidePt_cone (hx.trans hga.le) hle
    set u₁ := (D.sidePt (D.greedyStep a x)).1 - (D.sidePt x).1
    set u₂ := (D.sidePt (D.greedyStep a x)).2 - (D.sidePt x).2
    set v₁ := (D.sidePt (D.greedyStep b x)).1 - (D.sidePt x).1
    set v₂ := (D.sidePt (D.greedyStep b x)).2 - (D.sidePt x).2
    set b₁ := (D.sidePt (D.greedyStep b x)).1 - (D.sidePt (D.greedyStep a x)).1
    set b₂ := (D.sidePt (D.greedyStep b x)).2 - (D.sidePt (D.greedyStep a x)).2
    have hu1 : 0 ≤ u₁ := le_trans (div_nonneg (by linarith) (Real.sqrt_nonneg _)) hcu.1
    have hv1 : 0 ≤ v₁ := le_trans (div_nonneg (by linarith) (Real.sqrt_nonneg _)) hcv.1
    have hb1 : 0 ≤ b₁ := le_trans (div_nonneg (by linarith) (Real.sqrt_nonneg _)) hcb.1
    have hsum_cone : |u₂ + v₂| ≤ D.eps * (u₁ + v₁) := by
      calc |u₂ + v₂| ≤ |u₂| + |v₂| := abs_add_le _ _
        _ ≤ D.eps * u₁ + D.eps * v₁ := add_le_add hcu.2.1 hcv.2.1
        _ = D.eps * (u₁ + v₁) := by ring
    have hdiff : b ^ 2 - a ^ 2 = (u₁ + v₁) * b₁ + (u₂ + v₂) * b₂ := by
      rw [← hsdb, ← hsda]
      dsimp only [squaredDistance, u₁, u₂, v₁, v₂, b₁, b₂]; ring
    have hdot := D.cone_dot_ge (by linarith : 0 ≤ u₁ + v₁) hb1 hsum_cone hcb.2.1
    have hu_lb : a / Real.sqrt (1 + D.eps ^ 2) ≤ u₁ := by
      have ha_le : a ≤ D.greedyStep a x - x := by linarith [(D.greedyStep_bounds ha hx).1]
      exact (div_le_div_of_nonneg_right ha_le (Real.sqrt_nonneg _)).trans hcu.1
    have hv_lb : b / Real.sqrt (1 + D.eps ^ 2) ≤ v₁ := by
      have hb_le : b ≤ D.greedyStep b x - x := by linarith [(D.greedyStep_bounds (ha.trans_le hab) hx).1]
      exact (div_le_div_of_nonneg_right hb_le (Real.sqrt_nonneg _)).trans hcv.1
    have huv_lb : (a + b) / Real.sqrt (1 + D.eps ^ 2) ≤ u₁ + v₁ := by
      rw [add_div]; linarith
    have hprod_lb : ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) * (a + b) * (D.greedyStep b x - D.greedyStep a x) ≤
        b ^ 2 - a ^ 2 := by
      have h1 : (a + b) / Real.sqrt (1 + D.eps ^ 2) * ((D.greedyStep b x - D.greedyStep a x) / Real.sqrt (1 + D.eps ^ 2)) ≤
          (u₁ + v₁) * b₁ :=
        mul_le_mul huv_lb hcb.1 (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
      have h2 : (a + b) / Real.sqrt (1 + D.eps ^ 2) * ((D.greedyStep b x - D.greedyStep a x) / Real.sqrt (1 + D.eps ^ 2)) =
          (a + b) * (D.greedyStep b x - D.greedyStep a x) / (1 + D.eps ^ 2) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
      have heps : 0 ≤ 1 - D.eps ^ 2 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
      rw [hdiff]
      calc ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) * (a + b) * (D.greedyStep b x - D.greedyStep a x)
          = (1 - D.eps ^ 2) * ((a + b) * (D.greedyStep b x - D.greedyStep a x) / (1 + D.eps ^ 2)) := by ring
        _ = (1 - D.eps ^ 2) * ((a + b) / Real.sqrt (1 + D.eps ^ 2) *
              ((D.greedyStep b x - D.greedyStep a x) / Real.sqrt (1 + D.eps ^ 2))) := by rw [h2]
        _ ≤ (1 - D.eps ^ 2) * ((u₁ + v₁) * b₁) := mul_le_mul_of_nonneg_left h1 heps
        _ ≤ (u₁ + v₁) * b₁ + (u₂ + v₂) * b₂ := hdot
    have hab_pos : 0 < a + b := by linarith
    have heps_ratio : (1 : ℝ) / 2 ≤ (1 - D.eps ^ 2) / (1 + D.eps ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [D.eps_pos, D.eps_lt_inv_100]
    have hhalf : (1 / 2) * (a + b) * (D.greedyStep b x - D.greedyStep a x) ≤ (a + b) * (b - a) := by
      have h1 : (1 / 2) * (a + b) * (D.greedyStep b x - D.greedyStep a x) ≤
          ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) * (a + b) * (D.greedyStep b x - D.greedyStep a x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heps_ratio hab_pos.le) (by linarith)
      have h2 : b ^ 2 - a ^ 2 = (a + b) * (b - a) := by ring
      linarith only [h1, hprod_lb, h2]
    have hmul : (a + b) * (D.greedyStep b x - D.greedyStep a x) ≤ (a + b) * (2 * (b - a)) := by
      linarith only [hhalf]
    exact le_of_mul_le_mul_left hmul hab_pos
  -- Part 2: fixed d = d₁, vary x₁ -> x₂
  have hvar_x : ∀ {d a b : ℝ}, 0 < d → 0 ≤ a → a ≤ b →
      0 ≤ D.greedyStep d b - D.greedyStep d a ∧
        D.greedyStep d b - D.greedyStep d a ≤ 2 * (b - a) := by
    intro d a b hd ha hab
    rcases D.greedyStep_spec hd ha with ⟨hga, hsda⟩
    rcases D.greedyStep_spec hd (ha.trans hab) with ⟨hgb, hsdb⟩
    have hcomp := D.cone_step_comparison ha hab hga hgb (by rw [hsda, hsdb])
    refine ⟨by linarith [hcomp.1], ?_⟩
    -- Use symmetric cone_step_comparison argument to upper-bound b in terms of a!
    have hcu := D.sidePt_cone ha hga.le
    have hcv := D.sidePt_cone (ha.trans hab) hgb.le
    have hca := D.sidePt_cone ha hab
    have hcb := D.sidePt_cone (ha.trans hga.le) hcomp.1
    set u₁ := (D.sidePt (D.greedyStep d a)).1 - (D.sidePt a).1
    set u₂ := (D.sidePt (D.greedyStep d a)).2 - (D.sidePt a).2
    set v₁ := (D.sidePt (D.greedyStep d b)).1 - (D.sidePt b).1
    set v₂ := (D.sidePt (D.greedyStep d b)).2 - (D.sidePt b).2
    set a₁ := (D.sidePt b).1 - (D.sidePt a).1
    set a₂ := (D.sidePt b).2 - (D.sidePt a).2
    set b₁ := (D.sidePt (D.greedyStep d b)).1 - (D.sidePt (D.greedyStep d a)).1
    set b₂ := (D.sidePt (D.greedyStep d b)).2 - (D.sidePt (D.greedyStep d a)).2
    have hu1 : 0 < u₁ := lt_of_lt_of_le (div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))) hcu.1
    have hv1 : 0 < v₁ := lt_of_lt_of_le (div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))) hcv.1
    have hb1 : 0 ≤ b₁ := le_trans (div_nonneg (by linarith [hcomp.1]) (Real.sqrt_nonneg _)) hcb.1
    have hsum_cone : |u₂ + v₂| ≤ D.eps * (u₁ + v₁) := by
      calc |u₂ + v₂| ≤ |u₂| + |v₂| := abs_add_le _ _
        _ ≤ D.eps * u₁ + D.eps * v₁ := add_le_add hcu.2.1 hcv.2.1
        _ = D.eps * (u₁ + v₁) := by ring
    have heq0 : (u₁ + v₁) * b₁ + (u₂ + v₂) * b₂ = (u₁ + v₁) * a₁ + (u₂ + v₂) * a₂ := by
      have hid : squaredDistance (D.sidePt b) (D.sidePt (D.greedyStep d b)) -
          squaredDistance (D.sidePt a) (D.sidePt (D.greedyStep d a)) =
          (u₁ + v₁) * (b₁ - a₁) + (u₂ + v₂) * (b₂ - a₂) := by
        dsimp only [squaredDistance, u₁, u₂, v₁, v₂, a₁, a₂, b₁, b₂]; ring
      rw [hsda, hsdb] at hid; linarith
    have hdot_b := D.cone_dot_ge (by linarith : 0 ≤ u₁ + v₁) hb1 hsum_cone hcb.2.1
    have hcs_a : ((u₁ + v₁) * a₁ + (u₂ + v₂) * a₂) ^ 2 ≤
        ((u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2) * (a₁ ^ 2 + a₂ ^ 2) := by
      have hsq : 0 ≤ ((u₁ + v₁) * a₂ - (u₂ + v₂) * a₁) ^ 2 := sq_nonneg _
      have hid2 : ((u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2) * (a₁ ^ 2 + a₂ ^ 2) -
          ((u₁ + v₁) * a₁ + (u₂ + v₂) * a₂) ^ 2 = ((u₁ + v₁) * a₂ - (u₂ + v₂) * a₁) ^ 2 := by ring
      linarith only [hsq, hid2]
    have hnorm_uv : (u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2 ≤ (1 + D.eps ^ 2) * (u₁ + v₁) ^ 2 := by
      have hsq : (u₂ + v₂) ^ 2 ≤ (D.eps * (u₁ + v₁)) ^ 2 := by
        rw [← sq_abs (u₂ + v₂)]
        exact sq_le_sq' (by linarith [abs_nonneg (u₂ + v₂), mul_nonneg D.eps_pos.le (by linarith : 0 ≤ u₁ + v₁)]) hsum_cone
      have heq : (D.eps * (u₁ + v₁)) ^ 2 = D.eps ^ 2 * (u₁ + v₁) ^ 2 := by ring
      linarith only [hsq, heq]
    have hsq_lhs : ((1 - D.eps ^ 2) * ((u₁ + v₁) * b₁)) ^ 2 ≤
        (1 + D.eps ^ 2) * (u₁ + v₁) ^ 2 * (b - a) ^ 2 := by
      have heps : 0 ≤ 1 - D.eps ^ 2 := by nlinarith only [D.eps_pos, D.eps_lt_inv_100]
      have hnn : 0 ≤ (1 - D.eps ^ 2) * ((u₁ + v₁) * b₁) := mul_nonneg heps (mul_nonneg (by linarith) hb1)
      have h1 : ((1 - D.eps ^ 2) * ((u₁ + v₁) * b₁)) ^ 2 ≤
          ((u₁ + v₁) * b₁ + (u₂ + v₂) * b₂) ^ 2 := sq_le_sq' (by linarith only [hnn, hdot_b]) hdot_b
      rw [heq0] at h1
      exact h1.trans (hcs_a.trans (mul_le_mul hnorm_uv hca.2.2 (by positivity) (by positivity)))
    have huv_pos : 0 < (u₁ + v₁) ^ 2 := by positivity
    have hcancel : (1 - D.eps ^ 2) ^ 2 * b₁ ^ 2 ≤ (1 + D.eps ^ 2) * (b - a) ^ 2 := by
      have hsq' : (u₁ + v₁) ^ 2 * ((1 - D.eps ^ 2) ^ 2 * b₁ ^ 2) ≤
          (u₁ + v₁) ^ 2 * ((1 + D.eps ^ 2) * (b - a) ^ 2) := by
        calc (u₁ + v₁) ^ 2 * ((1 - D.eps ^ 2) ^ 2 * b₁ ^ 2)
            = ((1 - D.eps ^ 2) * ((u₁ + v₁) * b₁)) ^ 2 := by ring
          _ ≤ (1 + D.eps ^ 2) * (u₁ + v₁) ^ 2 * (b - a) ^ 2 := hsq_lhs
          _ = (u₁ + v₁) ^ 2 * ((1 + D.eps ^ 2) * (b - a) ^ 2) := by ring
      exact le_of_mul_le_mul_left hsq' huv_pos
    have hb1_lb : (D.greedyStep d b - D.greedyStep d a) ^ 2 / (1 + D.eps ^ 2) ≤ b₁ ^ 2 := by
      have hnn : 0 ≤ (D.greedyStep d b - D.greedyStep d a) / Real.sqrt (1 + D.eps ^ 2) :=
        div_nonneg (by linarith [hcomp.1]) (Real.sqrt_nonneg _)
      have hsq := sq_le_sq' (by linarith) hcb.1
      rwa [div_pow, Real.sq_sqrt (by positivity)] at hsq
    have hfin : (1 - D.eps ^ 2) ^ 2 * (D.greedyStep d b - D.greedyStep d a) ^ 2 ≤
        (1 + D.eps ^ 2) ^ 2 * (b - a) ^ 2 := by
      have h1 : (1 - D.eps ^ 2) ^ 2 * ((D.greedyStep d b - D.greedyStep d a) ^ 2 / (1 + D.eps ^ 2)) ≤
          (1 + D.eps ^ 2) * (b - a) ^ 2 :=
        (mul_le_mul_of_nonneg_left hb1_lb (sq_nonneg _)).trans hcancel
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
      linarith only [h1]
    have hratio : (1 + D.eps ^ 2) ^ 2 ≤ 4 * (1 - D.eps ^ 2) ^ 2 := by
      nlinarith only [D.eps_pos, D.eps_lt_inv_100]
    have hsq_fin : (D.greedyStep d b - D.greedyStep d a) ^ 2 ≤ (2 * (b - a)) ^ 2 := by
      have h1 : 0 < (1 - D.eps ^ 2) ^ 2 := by
        have : 0 < 1 - D.eps ^ 2 := by nlinarith only [D.eps_pos, D.eps_lt_inv_100]
        positivity
      have h2 : (1 - D.eps ^ 2) ^ 2 * (D.greedyStep d b - D.greedyStep d a) ^ 2 ≤
          (1 - D.eps ^ 2) ^ 2 * (2 * (b - a)) ^ 2 := by
        calc (1 - D.eps ^ 2) ^ 2 * (D.greedyStep d b - D.greedyStep d a) ^ 2
            ≤ (1 + D.eps ^ 2) ^ 2 * (b - a) ^ 2 := hfin
          _ ≤ (4 * (1 - D.eps ^ 2) ^ 2) * (b - a) ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
          _ = (1 - D.eps ^ 2) ^ 2 * (2 * (b - a)) ^ 2 := by ring
      exact le_of_mul_le_mul_left h2 h1
    nlinarith only [hsq_fin, hcomp.1, hab]
  have htri : |D.greedyStep d₂ x₂ - D.greedyStep d₁ x₁| ≤
      |D.greedyStep d₂ x₂ - D.greedyStep d₁ x₂| + |D.greedyStep d₁ x₂ - D.greedyStep d₁ x₁| := by
    have : D.greedyStep d₂ x₂ - D.greedyStep d₁ x₁ =
        (D.greedyStep d₂ x₂ - D.greedyStep d₁ x₂) + (D.greedyStep d₁ x₂ - D.greedyStep d₁ x₁) := by ring
    rw [this]; exact abs_add_le _ _
  have hd_bnd : |D.greedyStep d₂ x₂ - D.greedyStep d₁ x₂| ≤ 2 * |d₂ - d₁| := by
    rcases le_total d₁ d₂ with h | h
    · rcases hvar_d hd₁ h hx₂ with ⟨h1, h2⟩
      rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2
    · rcases hvar_d hd₂ h hx₂ with ⟨h1, h2⟩
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm d₂ d₁, abs_of_nonneg (by linarith)]; exact h2
  have hx_bnd : |D.greedyStep d₁ x₂ - D.greedyStep d₁ x₁| ≤ 2 * |x₂ - x₁| := by
    rcases le_total x₁ x₂ with h | h
    · rcases hvar_x hd₁ hx₁ h with ⟨h1, h2⟩
      rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2
    · rcases hvar_x hd₁ hx₂ h with ⟨h1, h2⟩
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm x₂ x₁, abs_of_nonneg (by linarith)]; exact h2
  linarith

lemma greedyStep_iter_nonneg {d : ℝ} (hd : 0 < d) (j : ℕ) :
    0 ≤ (D.greedyStep d)^[j] 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (D.greedyStep_spec hd ih).1.le

lemma greedyStep_iter_bounds {d : ℝ} (hd : 0 < d) (j : ℕ) :
    (j : ℝ) * d ≤ (D.greedyStep d)^[j] 0 ∧
      (D.greedyStep d)^[j] 0 ≤ (j : ℝ) * d * Real.sqrt (1 + D.eps ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hnn := D.greedyStep_iter_nonneg hd j
    rcases D.greedyStep_bounds hd hnn with ⟨h1, h2⟩
    push_cast
    constructor <;> linarith

lemma greedyStep_iter_continuous (j : ℕ) :
    ContinuousOn (fun d => (D.greedyStep d)^[j] 0) (Set.Ioi 0) := by
  induction j with
  | zero =>
    simpa using continuousOn_const
  | succ j ih =>
    have heq : (fun d => (D.greedyStep d)^[j + 1] 0) =
        fun d => D.greedyStep d ((D.greedyStep d)^[j] 0) := by
      ext d; rw [Function.iterate_succ_apply']
    rw [heq]
    rw [Metric.continuousOn_iff]
    intro d hd ε hε
    rw [Metric.continuousOn_iff] at ih
    rcases ih d hd (ε / 4) (by linarith) with ⟨δ₁, hδ₁, hcont₁⟩
    refine ⟨min δ₁ (min (d / 2) (ε / 4)), lt_min hδ₁ (lt_min (by linarith [Set.mem_Ioi.mp hd]) (by linarith)), ?_⟩
    intro d' hd' hdist
    have hd'_pos : 0 < d' := Set.mem_Ioi.mp hd'
    have hd_pos : 0 < d := Set.mem_Ioi.mp hd
    have h1 : dist d' d < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 : dist d' d < ε / 4 := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : dist ((D.greedyStep d')^[j] 0) ((D.greedyStep d)^[j] 0) < ε / 4 := hcont₁ d' hd' h1
    rw [Real.dist_eq] at h2 h3 ⊢
    have hlip := D.greedyStep_lipschitz hd_pos hd'_pos
      (D.greedyStep_iter_nonneg hd_pos j) (D.greedyStep_iter_nonneg hd'_pos j)
    linarith

lemma exists_dStar :
    ∃ d > 0, (D.greedyStep d)^[D.m] 0 = D.L_U := by
  have hm_pos : (0 : ℝ) < D.m := Nat.cast_pos.mpr (by have := D.m_ge_three; omega)
  let lo := D.L_U / (2 * D.m)
  let hi := D.L_U
  have hlo_pos : 0 < lo := div_pos D.L_U_pos (by linarith)
  have hlo_le : lo ≤ hi := by
    dsimp only [lo, hi]
    rw [div_le_iff₀ (by linarith)]
    have hm3 : (3 : ℝ) ≤ D.m := by exact_mod_cast D.m_ge_three
    nlinarith only [D.L_U_pos, hm3]
  have hcont : ContinuousOn (fun d => (D.greedyStep d)^[D.m] 0) (Set.Icc lo hi) :=
    (D.greedyStep_iter_continuous D.m).mono (fun d hd => lt_of_lt_of_le hlo_pos hd.1)
  have hval_lo : (D.greedyStep lo)^[D.m] 0 ≤ D.L_U := by
    have h1 := (D.greedyStep_iter_bounds hlo_pos D.m).2
    have hsq : Real.sqrt (1 + D.eps ^ 2) ≤ 2 := by
      have : 1 + D.eps ^ 2 ≤ 4 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
      calc Real.sqrt (1 + D.eps ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
        _ = 2 := by norm_num
    have h2 : (D.m : ℝ) * lo = D.L_U / 2 := by dsimp only [lo]; field_simp [hm_pos.ne']
    nlinarith [D.L_U_pos]
  have hval_hi : D.L_U ≤ (D.greedyStep hi)^[D.m] 0 := by
    have h1 := (D.greedyStep_iter_bounds D.L_U_pos D.m).1
    have hm3 : (3 : ℝ) ≤ D.m := by exact_mod_cast D.m_ge_three
    nlinarith [D.L_U_pos]
  rcases intermediate_value_Icc hlo_le hcont ⟨hval_lo, hval_hi⟩ with ⟨d, hd_icc, hd_eq⟩
  exact ⟨d, lt_of_lt_of_le hlo_pos hd_icc.1, hd_eq⟩

noncomputable def dStar : ℝ := Classical.choose D.exists_dStar

lemma dStar_pos : 0 < D.dStar := (Classical.choose_spec D.exists_dStar).1

lemma dStar_end : (D.greedyStep D.dStar)^[D.m] 0 = D.L_U :=
  (Classical.choose_spec D.exists_dStar).2

noncomputable def xStar (j : ℕ) : ℝ := (D.greedyStep D.dStar)^[j] 0

lemma xStar_zero : D.xStar 0 = 0 := rfl

lemma xStar_end : D.xStar D.m = D.L_U := D.dStar_end

lemma xStar_succ (j : ℕ) : D.xStar (j + 1) = D.greedyStep D.dStar (D.xStar j) := by
  dsimp only [xStar]; rw [Function.iterate_succ_apply']

lemma xStar_nonneg (j : ℕ) : 0 ≤ D.xStar j := D.greedyStep_iter_nonneg D.dStar_pos j

lemma xStar_strictMono : StrictMono D.xStar := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [D.xStar_succ]
  exact (D.greedyStep_spec D.dStar_pos (D.xStar_nonneg j)).1

lemma xStar_step_dist (j : ℕ) :
    squaredDistance (D.sidePt (D.xStar j)) (D.sidePt (D.xStar (j + 1))) = D.dStar ^ 2 := by
  rw [D.xStar_succ]
  exact (D.greedyStep_spec D.dStar_pos (D.xStar_nonneg j)).2

lemma dStar_bounds :
    D.L_U / ((D.m : ℝ) * Real.sqrt (1 + D.eps ^ 2)) ≤ D.dStar ∧
      D.dStar ≤ D.L_U / (D.m : ℝ) := by
  have hm_pos : (0 : ℝ) < D.m := Nat.cast_pos.mpr (by have := D.m_ge_three; omega)
  have hs_pos : 0 < Real.sqrt (1 + D.eps ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rcases D.greedyStep_iter_bounds D.dStar_pos D.m with ⟨h1, h2⟩
  rw [D.dStar_end] at h1 h2
  constructor
  · rw [div_le_iff₀ (mul_pos hm_pos hs_pos)]; linarith
  · rw [le_div_iff₀ hm_pos]; linarith

lemma dStar_bounds_A :
    (2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) * (1 - D.eps ^ 2) ≤ D.dStar ∧
      D.dStar ≤ (2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) * (1 + D.eps ^ 2) := by
  have hm_pos : (0 : ℝ) < D.m := Nat.cast_pos.mpr (by have := D.m_ge_three; omega)
  have hs_pos : 0 < Real.sqrt (1 + D.eps ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hS : (D.S : ℝ) = 2 * (D.k : ℝ) * (D.A : ℝ) := by dsimp only [S]; push_cast; ring
  have hL := D.L_U_bounds
  have hd := D.dStar_bounds
  have hsq_le : Real.sqrt (1 + D.eps ^ 2) ≤ 1 + D.eps ^ 2 := sqrt_one_add_sq_le D.eps
  constructor
  · have h1 : (D.S : ℝ) / ((D.m : ℝ) * Real.sqrt (1 + D.eps ^ 2)) ≤ D.dStar :=
      (div_le_div_of_nonneg_right hL.1.le (mul_pos hm_pos hs_pos).le).trans hd.1
    have h2 : (1 - D.eps ^ 2) * Real.sqrt (1 + D.eps ^ 2) ≤ 1 := by
      have hsq : ((1 - D.eps ^ 2) * Real.sqrt (1 + D.eps ^ 2)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : (1 - D.eps ^ 2) ^ 2 * (1 + D.eps ^ 2) = 1 - D.eps ^ 2 - D.eps ^ 4 + D.eps ^ 6 := by ring
        rw [this]
        have heps : D.eps ^ 2 < 1 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
        nlinarith [sq_nonneg D.eps, sq_nonneg (D.eps ^ 2)]
      nlinarith [Real.sqrt_nonneg (1 + D.eps ^ 2)]
    have h3 : (2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) * (1 - D.eps ^ 2) ≤
        (D.S : ℝ) / ((D.m : ℝ) * Real.sqrt (1 + D.eps ^ 2)) := by
      rw [hS, le_div_iff₀ (mul_pos hm_pos hs_pos)]
      have hmul : (2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) * (1 - D.eps ^ 2) *
          ((D.m : ℝ) * Real.sqrt (1 + D.eps ^ 2)) =
          (2 * (D.k : ℝ) * (D.A : ℝ)) * ((1 - D.eps ^ 2) * Real.sqrt (1 + D.eps ^ 2)) := by
        field_simp [hm_pos.ne']
      rw [hmul]
      exact mul_le_of_le_one_right (by positivity) h2
    exact h3.trans h1
  · have h1 : D.dStar ≤ (D.S : ℝ) * Real.sqrt (1 + D.eps ^ 2) / (D.m : ℝ) :=
      hd.2.trans (div_le_div_of_nonneg_right hL.2 hm_pos.le)
    refine h1.trans ?_
    rw [hS]
    have heq : (2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) * (1 + D.eps ^ 2) =
        2 * (D.k : ℝ) * (D.A : ℝ) * (1 + D.eps ^ 2) / (D.m : ℝ) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hm_pos.le

lemma xStar_in_edge {j : ℕ} (hj : j < 2 * D.k) :
    D.cumLen j ≤ D.xStar (2 * j) ∧
      D.xStar (2 * j) < D.xStar (2 * j + 1) ∧
      D.xStar (2 * j + 1) ≤ D.cumLen (j + 1) := by
  have hk := D.hk
  have hm_eq : (D.m : ℝ) = 4 * (D.k : ℝ) - 1 := by
    dsimp only [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm_pos : (0 : ℝ) < D.m := Nat.cast_pos.mpr (by have := D.m_ge_three; omega)
  have hmid : D.xStar (2 * j) < D.xStar (2 * j + 1) := D.xStar_strictMono (Nat.lt_succ_self _)
  have hcum_bounds : ∀ r ≤ 2 * D.k,
      (r : ℝ) * (D.A : ℝ) ≤ D.cumLen r ∧
        D.cumLen r ≤ (r : ℝ) * (D.A : ℝ) * (1 + D.eps ^ 2) := by
    intro r hr
    have hsq := sqrt_one_add_sq_le D.eps
    constructor
    · dsimp only [cumLen]
      calc (r : ℝ) * (D.A : ℝ) = ∑ _i ∈ Finset.range r, (D.A : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range r, D.edgeLen i := Finset.sum_le_sum fun i hi =>
            (D.edgeLen_bounds (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)).1.le
    · dsimp only [cumLen]
      calc ∑ i ∈ Finset.range r, D.edgeLen i
          ≤ ∑ _i ∈ Finset.range r, ((D.A : ℝ) * (1 + D.eps ^ 2)) :=
            Finset.sum_le_sum fun i hi =>
              (D.edgeLen_bounds (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)).2.trans
                (mul_le_mul_of_nonneg_left hsq D.A_pos_real.le)
        _ = (r : ℝ) * (D.A : ℝ) * (1 + D.eps ^ 2) := by simp; ring
  have heps_tiny : 16 * (D.k : ℝ) ^ 2 * D.eps ^ 2 < 1 / 100 := by
    have h1 := D.eps_le_small
    have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
    have h2 : (D.k : ℝ) * D.eps ≤ 1 / 1000 := by
      have hden : 1000 * ((D.k : ℝ) + 1) ^ 2 ≥ 1000 * (D.k : ℝ) := by nlinarith
      have h3 : (D.k : ℝ) * (1 / (1000 * ((D.k : ℝ) + 1) ^ 2)) ≤ 1 / 1000 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans h3
    have hsq : ((D.k : ℝ) * D.eps) ^ 2 ≤ (1 / 1000) ^ 2 :=
      sq_le_sq' (by nlinarith [D.eps_pos]) h2
    nlinarith
  refine ⟨?_, hmid, ?_⟩
  · by_cases hj0 : j = 0
    · subst hj0; rw [D.cumLen_zero, D.xStar_zero]
    · have hj_pos : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have h1 : (2 * j : ℝ) * D.dStar ≤ D.xStar (2 * j) := by
        simpa [xStar] using (D.greedyStep_iter_bounds D.dStar_pos (2 * j)).1
      have h2 := (hcum_bounds j hj.le).2
      have hd := D.dStar_bounds_A.1
      -- Show j * (1 + eps^2) ≤ 2 * j * (2k / m) * (1 - eps^2)
      -- Multiply by m = 4k - 1: j * (4k - 1) * (1 + eps^2) ≤ 4jk * (1 - eps^2)
      -- i.e. j * (8k - 1) * eps^2 ≤ j, which is (8k - 1) * eps^2 ≤ 1!
      have hcore : (j : ℝ) * (1 + D.eps ^ 2) ≤ (2 * (j : ℝ)) * (2 * (D.k : ℝ) / (D.m : ℝ)) * (1 - D.eps ^ 2) := by
        have heq : (2 * (j : ℝ)) * (2 * (D.k : ℝ) / (D.m : ℝ)) * (1 - D.eps ^ 2) =
            (4 * (j : ℝ) * (D.k : ℝ) * (1 - D.eps ^ 2)) / (D.m : ℝ) := by ring
        rw [heq, le_div_iff₀ hm_pos, hm_eq]
        have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
        nlinarith [sq_nonneg D.eps]
      have hA := D.A_pos_real
      have h3 : (j : ℝ) * (D.A : ℝ) * (1 + D.eps ^ 2) ≤ (2 * (j : ℝ)) * D.dStar := by
        calc (j : ℝ) * (D.A : ℝ) * (1 + D.eps ^ 2)
            = ((j : ℝ) * (1 + D.eps ^ 2)) * (D.A : ℝ) := by ring
          _ ≤ ((2 * (j : ℝ)) * (2 * (D.k : ℝ) / (D.m : ℝ)) * (1 - D.eps ^ 2)) * (D.A : ℝ) :=
              mul_le_mul_of_nonneg_right hcore hA.le
          _ = (2 * (j : ℝ)) * ((2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) * (1 - D.eps ^ 2)) := by ring
          _ ≤ (2 * (j : ℝ)) * D.dStar := mul_le_mul_of_nonneg_left hd (by linarith)
      exact h2.trans (h3.trans (by simpa using h1))
  · by_cases hjl : j = 2 * D.k - 1
    · have h1 : 2 * j + 1 = D.m := by dsimp only [m]; omega
      have h2 : j + 1 = 2 * D.k := by omega
      rw [h1, h2, D.xStar_end]; rfl
    · have hj_le : (j : ℝ) ≤ 2 * (D.k : ℝ) - 2 := by
        have hnat : j + 2 ≤ 2 * D.k := by omega
        have hR : ((j + 2 : ℕ) : ℝ) ≤ ((2 * D.k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      have hsq := sqrt_one_add_sq_le D.eps
      have h1 : D.xStar (2 * j + 1) ≤ ((2 * j + 1 : ℕ) : ℝ) * D.dStar * (1 + D.eps ^ 2) := by
        have hb := (D.greedyStep_iter_bounds D.dStar_pos (2 * j + 1)).2
        exact hb.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg (Nat.cast_nonneg _) D.dStar_pos.le))
      have h2 := (hcum_bounds (j + 1) hj).1
      have hd := D.dStar_bounds_A.2
      -- Show (2j + 1) * (2k / m) * (1 + eps^2)^2 ≤ j + 1
      -- Multiply by m = 4k - 1: (2j + 1) * 2k * (1 + eps^2)^2 ≤ (j + 1) * (4k - 1)
      -- LHS - RHS = (4jk + 2k)(1 + 2eps^2 + eps^4) - (4jk + 4k - j - 1)
      --           = -(2k - j - 1) + (4jk + 2k)(2eps^2 + eps^4) ≤ -1 + 16 k^2 * 3 eps^2 < 0!
      have hcore : ((2 * (j : ℝ) + 1) * (2 * (D.k : ℝ) / (D.m : ℝ))) * (1 + D.eps ^ 2) ^ 2 ≤ (j : ℝ) + 1 := by
        have heq : ((2 * (j : ℝ) + 1) * (2 * (D.k : ℝ) / (D.m : ℝ))) * (1 + D.eps ^ 2) ^ 2 =
            ((2 * (j : ℝ) + 1) * (2 * (D.k : ℝ)) * (1 + D.eps ^ 2) ^ 2) / (D.m : ℝ) := by ring
        rw [heq, div_le_iff₀ hm_pos, hm_eq]
        have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have heps4 : D.eps ^ 4 ≤ D.eps ^ 2 := by
          have : D.eps ^ 2 ≤ 1 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
          nlinarith [sq_nonneg D.eps]
        have hcoeff : (2 * (j : ℝ) + 1) * (2 * (D.k : ℝ)) ≤ 8 * (D.k : ℝ) ^ 2 := by nlinarith
        have hmul_eps : (2 * (j : ℝ) + 1) * (2 * (D.k : ℝ)) * (2 * D.eps ^ 2 + D.eps ^ 4) ≤
            (8 * (D.k : ℝ) ^ 2) * (3 * D.eps ^ 2) :=
          mul_le_mul hcoeff (by linarith only [heps4, sq_nonneg D.eps]) (by positivity) (by positivity)
        have hdiff : (2 * (j : ℝ) + 1) * (2 * (D.k : ℝ)) * (1 + D.eps ^ 2) ^ 2 -
            ((j : ℝ) + 1) * (4 * (D.k : ℝ) - 1) =
            -(2 * (D.k : ℝ) - (j : ℝ) - 1) +
              (2 * (j : ℝ) + 1) * (2 * (D.k : ℝ)) * (2 * D.eps ^ 2 + D.eps ^ 4) := by ring
        linarith only [hdiff, hmul_eps, hj_le, heps_tiny]
      have hA := D.A_pos_real
      have h3 : D.xStar (2 * j + 1) ≤ ((j + 1 : ℕ) : ℝ) * (D.A : ℝ) := by
        calc D.xStar (2 * j + 1)
            ≤ ((2 * j + 1 : ℕ) : ℝ) * D.dStar * (1 + D.eps ^ 2) := h1
          _ ≤ ((2 * j + 1 : ℕ) : ℝ) * ((2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) * (1 + D.eps ^ 2)) *
                (1 + D.eps ^ 2) := by
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
              · positivity
          _ = (((2 * (j : ℝ) + 1) * (2 * (D.k : ℝ) / (D.m : ℝ))) * (1 + D.eps ^ 2) ^ 2) * (D.A : ℝ) := by
              push_cast; ring
          _ ≤ ((j : ℝ) + 1) * (D.A : ℝ) := mul_le_mul_of_nonneg_right hcore hA.le
          _ = ((j + 1 : ℕ) : ℝ) * (D.A : ℝ) := by push_cast; ring
      exact h3.trans h2

-- The canonical optimal placement P*
noncomputable def PStar (i : Fin D.n) : Point :=
  D.bdryPt (((i.val / D.m : ℕ) : ℝ) * D.L_U + D.xStar (i.val % D.m))

lemma PStar_eq_rot (i : Fin D.n) :
    D.PStar i = D.rot (i.val / D.m) (D.sidePt (D.xStar (i.val % D.m))) := by
  have hm := D.m_ge_three
  have hr : i.val / D.m < 4 := Nat.div_lt_of_lt_mul (by have := i.isLt; dsimp only [n] at this; omega)
  have hmod : i.val % D.m < D.m := Nat.mod_lt _ (by omega)
  have hxL : D.xStar (i.val % D.m) < D.L_U := by
    rw [← D.xStar_end]; exact D.xStar_strictMono hmod
  exact D.bdryPt_side (i.val / D.m) hr (D.xStar_nonneg _) hxL

lemma feasible_PStar : Feasible D.toInput D.PStar (D.dStar ^ 2) := by
  have hm := D.m_ge_three
  constructor
  · intro i
    have hr : i.val / D.m < 4 := Nat.div_lt_of_lt_mul (by have := i.isLt; dsimp only [toInput, n] at this; omega)
    have hmod : i.val % D.m < D.m := Nat.mod_lt _ (by omega)
    have hxL : D.xStar (i.val % D.m) < D.L_U := by
      rw [← D.xStar_end]; exact D.xStar_strictMono hmod
    have hr3 : ((i.val / D.m : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : i.val / D.m ≤ 3)
    apply D.bdryPt_mem_frontier
    · have : 0 ≤ ((i.val / D.m : ℕ) : ℝ) * D.L_U := mul_nonneg (Nat.cast_nonneg _) D.L_U_pos.le
      linarith [D.xStar_nonneg (i.val % D.m)]
    · nlinarith [D.L_U_pos]
  · intro i j hij
    rw [D.PStar_eq_rot i, D.PStar_eq_rot j]
    set r₁ := i.val / D.m
    set j₁ := i.val % D.m
    set r₂ := j.val / D.m
    set j₂ := j.val % D.m
    have hr₁ : r₁ < 4 := Nat.div_lt_of_lt_mul (by have := i.isLt; dsimp only [toInput, n] at this; omega)
    have hr₂ : r₂ < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; dsimp only [toInput, n] at this; omega)
    have hj₁ : j₁ < D.m := Nat.mod_lt _ (by omega)
    have hj₂ : j₂ < D.m := Nat.mod_lt _ (by omega)
    -- Rotate by (4 - r₁) so first point is on side 0!
    rw [← D.rot_isometry (4 - r₁), ← D.rot_add, ← D.rot_add]
    have h4r : (4 - r₁ + r₁) % 4 = 0 := by omega
    rw [← D.rot_mod (4 - r₁ + r₁), h4r, D.rot_zero]
    rw [← D.rot_mod (4 - r₁ + r₂)]
    set dr := (4 - r₁ + r₂) % 4
    have hdr : dr < 4 := Nat.mod_lt _ (by omega)
    have hx₁_nn := D.xStar_nonneg j₁
    have hx₂_nn := D.xStar_nonneg j₂
    have hx₁_lt : D.xStar j₁ < D.L_U := by rw [← D.xStar_end]; exact D.xStar_strictMono hj₁
    have hx₂_lt : D.xStar j₂ < D.L_U := by rw [← D.xStar_end]; exact D.xStar_strictMono hj₂
    -- Helper for same side (dr = 0)
    have hsame_side : ∀ {a b : ℕ}, a < b → b ≤ D.m →
        D.dStar ^ 2 ≤ squaredDistance (D.sidePt (D.xStar a)) (D.sidePt (D.xStar b)) := by
      intro a b hab _
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
      · rw [D.xStar_step_dist a]
      · have h1 := D.sidePt_dist_strictMono_right (D.xStar_nonneg a)
          (D.xStar_strictMono (Nat.lt_succ_self a)).le (D.xStar_strictMono hlt)
        rw [D.xStar_step_dist a] at h1
        exact h1.le
    -- Helper for adjacent sides: side 0 and side 1 (dr = 1)
    have hadj : ∀ {a b : ℕ}, a < D.m → b < D.m →
        D.dStar ^ 2 ≤ squaredDistance (D.sidePt (D.xStar a)) (D.rot 1 (D.sidePt (D.xStar b))) := by
      intro a b ha hb
      by_cases hb0 : b = 0
      · subst hb0
        have hrot : D.rot 1 (D.sidePt (D.xStar 0)) = D.sidePt (D.xStar D.m) := by
          rw [D.xStar_zero, D.xStar_end, D.sidePt_zero, D.sidePt_L_U]
          simp [rot]
        rw [hrot]
        exact hsame_side ha le_rfl
      · -- Both points are strictly away from corner C1: distance from C1 is ≥ d* along each side!
        have hxa_le : D.xStar a ≤ D.xStar (D.m - 1) := D.xStar_strictMono.monotone (by omega)
        have hxb_ge : D.xStar 1 ≤ D.xStar b := D.xStar_strictMono.monotone (by omega)
        have hta : D.dStar ≤ D.L_U - D.xStar a := by
          have h1 : D.xStar (D.m - 1) + D.dStar ≤ D.xStar D.m := by
            have : D.m = D.m - 1 + 1 := by omega
            conv_rhs => rw [this, D.xStar_succ]
            exact (D.greedyStep_bounds D.dStar_pos (D.xStar_nonneg _)).1
          rw [D.xStar_end] at h1; linarith
        have hsb : D.dStar ≤ D.xStar b := by
          have h1 : 0 + D.dStar ≤ D.xStar 1 := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, D.xStar_succ, D.xStar_zero]
            exact (D.greedyStep_bounds D.dStar_pos le_rfl).1
          linarith
        have hca := D.sidePt_cone (D.xStar_nonneg a) (D.xStar_strictMono ha).le
        rw [D.xStar_end, D.sidePt_L_U] at hca
        have hcb := D.sidePt_cone le_rfl (D.xStar_nonneg b)
        rw [D.sidePt_zero] at hcb
        have hba := D.sidePt_coords_bounds (D.xStar_nonneg a) (by rw [← D.xStar_end]; exact (D.xStar_strictMono ha).le)
        have hbb := D.sidePt_coords_bounds (D.xStar_nonneg b) (by rw [← D.xStar_end]; exact (D.xStar_strictMono hb).le)
        have hdx : D.dStar / Real.sqrt (1 + D.eps ^ 2) ≤ (D.S : ℝ) - (D.sidePt (D.xStar a)).1 :=
          (div_le_div_of_nonneg_right hta (Real.sqrt_nonneg _)).trans (by simpa using hca.1)
        have hdy : D.dStar / Real.sqrt (1 + D.eps ^ 2) ≤ (D.sidePt (D.xStar b)).1 :=
          (div_le_div_of_nonneg_right hsb (Real.sqrt_nonneg _)).trans (by simpa using hcb.1)
        have h1 : (D.S : ℝ) - (D.sidePt (D.xStar a)).1 ≤
            (D.rot 1 (D.sidePt (D.xStar b))).1 - (D.sidePt (D.xStar a)).1 := by
          simp only [rot]; linarith [hbb.2.2.1]
        have h2 : (D.sidePt (D.xStar b)).1 ≤
            (D.rot 1 (D.sidePt (D.xStar b))).2 - (D.sidePt (D.xStar a)).2 := by
          simp only [rot]; linarith [hba.2.2.1]
        have hnn : 0 ≤ D.dStar / Real.sqrt (1 + D.eps ^ 2) := div_nonneg D.dStar_pos.le (Real.sqrt_nonneg _)
        have hsq1 : (D.dStar / Real.sqrt (1 + D.eps ^ 2)) ^ 2 ≤
            ((D.rot 1 (D.sidePt (D.xStar b))).1 - (D.sidePt (D.xStar a)).1) ^ 2 :=
          sq_le_sq' (by linarith) (hdx.trans h1)
        have hsq2 : (D.dStar / Real.sqrt (1 + D.eps ^ 2)) ^ 2 ≤
            ((D.rot 1 (D.sidePt (D.xStar b))).2 - (D.sidePt (D.xStar a)).2) ^ 2 :=
          sq_le_sq' (by linarith) (hdy.trans h2)
        have hsd : squaredDistance (D.sidePt (D.xStar a)) (D.rot 1 (D.sidePt (D.xStar b))) =
            ((D.rot 1 (D.sidePt (D.xStar b))).1 - (D.sidePt (D.xStar a)).1) ^ 2 +
            ((D.rot 1 (D.sidePt (D.xStar b))).2 - (D.sidePt (D.xStar a)).2) ^ 2 := by
          dsimp only [squaredDistance]; ring
        rw [hsd]
        rw [div_pow, Real.sq_sqrt (by positivity)] at hsq1 hsq2
        have h2ge : D.dStar ^ 2 ≤ 2 * (D.dStar ^ 2 / (1 + D.eps ^ 2)) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          have : D.eps ^ 2 < 1 := by nlinarith [D.eps_pos, D.eps_lt_inv_100]
          nlinarith [sq_nonneg D.dStar]
        linarith
    interval_cases h_dr : dr
    · -- Same side: r₁ = r₂ so j₁ ≠ j₂
      rw [D.rot_zero]
      have hne : j₁ ≠ j₂ := by
        intro heq
        have hr_eq : r₁ = r₂ := by
          have h0 : (4 - r₁ + r₂) % 4 = 0 := h_dr
          clear h_dr
          interval_cases r₁ <;> interval_cases r₂ <;> omega
        have hi_eq : i.val = j.val := by
          rw [← Nat.div_add_mod i.val D.m, ← Nat.div_add_mod j.val D.m]
          change D.m * r₁ + j₁ = D.m * r₂ + j₂
          rw [hr_eq, heq]
        exact hij (Fin.ext hi_eq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsame_side hlt hj₂.le
      · rw [show squaredDistance (D.sidePt (D.xStar j₁)) (D.sidePt (D.xStar j₂)) =
            squaredDistance (D.sidePt (D.xStar j₂)) (D.sidePt (D.xStar j₁)) by
              dsimp only [squaredDistance]; ring]
        exact hsame_side hgt hj₁.le
    · -- Adjacent side 1
      exact hadj hj₁ hj₂
    · -- Opposite side 2: y-gap ≥ S > d*!
      have hb1 := D.sidePt_coords_bounds hx₁_nn hx₁_lt.le
      have hb2 := D.sidePt_coords_bounds hx₂_nn hx₂_lt.le
      have hygap : (D.S : ℝ) ≤ (D.rot 2 (D.sidePt (D.xStar j₂))).2 - (D.sidePt (D.xStar j₁)).2 := by
        simp only [rot]; linarith [hb1.2.2.1, hb2.2.2.1]
      have hd_le_S : D.dStar ≤ D.S := by
        have h1 := D.dStar_bounds.2
        have h2 := D.L_U_bounds.2
        have hm3 : (3 : ℝ) ≤ D.m := by exact_mod_cast D.m_ge_three
        have hsq : Real.sqrt (1 + D.eps ^ 2) ≤ 2 := by
          calc Real.sqrt (1 + D.eps ^ 2) ≤ Real.sqrt 4 :=
                Real.sqrt_le_sqrt (by nlinarith [D.eps_pos, D.eps_lt_inv_100])
            _ = 2 := by norm_num
        have h3 : D.L_U / (D.m : ℝ) ≤ D.S := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [D.S_pos_real]
        exact h1.trans h3
      have hsd : squaredDistance (D.sidePt (D.xStar j₁)) (D.rot 2 (D.sidePt (D.xStar j₂))) =
          ((D.rot 2 (D.sidePt (D.xStar j₂))).1 - (D.sidePt (D.xStar j₁)).1) ^ 2 +
          ((D.rot 2 (D.sidePt (D.xStar j₂))).2 - (D.sidePt (D.xStar j₁)).2) ^ 2 := by
        dsimp only [squaredDistance]; ring
      rw [hsd]
      have hsq : D.dStar ^ 2 ≤ ((D.rot 2 (D.sidePt (D.xStar j₂))).2 - (D.sidePt (D.xStar j₁)).2) ^ 2 :=
        sq_le_sq' (by linarith only [D.dStar_pos, hd_le_S, hygap]) (hd_le_S.trans hygap)
      nlinarith only [hsq, sq_nonneg ((D.rot 2 (D.sidePt (D.xStar j₂))).1 - (D.sidePt (D.xStar j₁)).1)]
    · -- Adjacent side 3: rotate by 1 and swap!
      rw [← D.rot_isometry 1, ← D.rot_add]
      have h4 : (1 + 3) % 4 = 0 := by decide
      rw [← D.rot_mod (1 + 3), h4, D.rot_zero]
      rw [show squaredDistance (D.rot 1 (D.sidePt (D.xStar j₁))) (D.sidePt (D.xStar j₂)) =
          squaredDistance (D.sidePt (D.xStar j₂)) (D.rot 1 (D.sidePt (D.xStar j₁))) by
            dsimp only [squaredDistance]; ring]
      exact hadj hj₂ hj₁

-- Section 4: Uniqueness of the canonical optimal placement P*

lemma xStar_edge_step {j : ℕ} (hj : j < 2 * D.k) :
    D.xStar (2 * j + 1) - D.xStar (2 * j) = D.dStar := by
  rcases D.xStar_in_edge hj with ⟨h1, h2, h3⟩
  have hsd := D.xStar_step_dist (2 * j)
  have hp1 := D.sidePt_on_edge hj h1 (h2.le.trans h3)
  have hp2 := D.sidePt_on_edge hj (h1.trans h2.le) h3
  have hlen_pos := D.edgeLen_pos j
  have hlen_sq := D.edgeLen_sq j
  have hdx : (D.sidePt (D.xStar (2 * j + 1))).1 - (D.sidePt (D.xStar (2 * j))).1 =
      ((D.xStar (2 * j + 1) - D.xStar (2 * j)) / D.edgeLen j) * (D.A : ℝ) := by
    rw [hp1, hp2]
    dsimp only [sideVert, sideVertX]
    push_cast
    field_simp [hlen_pos.ne']
    ring
  have hdy : (D.sidePt (D.xStar (2 * j + 1))).2 - (D.sidePt (D.xStar (2 * j))).2 =
      ((D.xStar (2 * j + 1) - D.xStar (2 * j)) / D.edgeLen j) * (D.edgeDy j : ℝ) := by
    rw [hp1, hp2]
    dsimp only [sideVert, sideVertY]
    rw [Finset.sum_range_succ]
    push_cast
    field_simp [hlen_pos.ne']
    ring
  have hsq : (D.xStar (2 * j + 1) - D.xStar (2 * j)) ^ 2 = D.dStar ^ 2 := by
    have hcalc : squaredDistance (D.sidePt (D.xStar (2 * j))) (D.sidePt (D.xStar (2 * j + 1))) =
        ((D.sidePt (D.xStar (2 * j + 1))).1 - (D.sidePt (D.xStar (2 * j))).1) ^ 2 +
        ((D.sidePt (D.xStar (2 * j + 1))).2 - (D.sidePt (D.xStar (2 * j))).2) ^ 2 := by
      dsimp only [squaredDistance]; ring
    rw [hcalc, hdx, hdy] at hsd
    have hfact : (((D.xStar (2 * j + 1) - D.xStar (2 * j)) / D.edgeLen j) * (D.A : ℝ)) ^ 2 +
        (((D.xStar (2 * j + 1) - D.xStar (2 * j)) / D.edgeLen j) * (D.edgeDy j : ℝ)) ^ 2 =
        (D.xStar (2 * j + 1) - D.xStar (2 * j)) ^ 2 *
          (((D.A : ℝ) ^ 2 + (D.edgeDy j : ℝ) ^ 2) / D.edgeLen j ^ 2) := by
      field_simp [hlen_pos.ne']
    rw [hfact, ← hlen_sq, div_self (pow_ne_zero 2 hlen_pos.ne'), mul_one] at hsd
    exact hsd
  nlinarith only [hsq, h2, D.dStar_pos]

lemma xStar_one_eq_dStar : D.xStar 1 = D.dStar := by
  have h := D.xStar_edge_step (j := 0) (by have := D.hk; omega)
  rw [D.xStar_zero] at h
  linarith

lemma xStar_pred_m : D.xStar (D.m - 1) = D.L_U - D.dStar := by
  have hk := D.hk
  have h := D.xStar_edge_step (j := 2 * D.k - 1) (by omega)
  have h1 : 2 * (2 * D.k - 1) + 1 = D.m := by dsimp only [m]; omega
  have h2 : 2 * (2 * D.k - 1) = D.m - 1 := by dsimp only [m]; omega
  rw [h1, h2, D.xStar_end] at h
  linarith

lemma sidePt_dStar_fst :
    (D.sidePt D.dStar).1 = (D.A : ℝ) * D.dStar / D.edgeLen 0 := by
  have h0 := D.xStar_in_edge (j := 0) (by have := D.hk; omega)
  rw [D.xStar_zero, D.xStar_one_eq_dStar] at h0
  have hp := D.sidePt_on_edge (j := 0) (by have := D.hk; omega) (by rw [D.cumLen_zero]; exact D.dStar_pos.le) h0.2.2
  rw [hp]
  dsimp only [sideVert, sideVertX]
  rw [D.cumLen_zero]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, sub_zero]
  push_cast; ring

lemma corner_dist_upper {t s : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ D.L_U) (hs0 : 0 ≤ s) (hsL : s ≤ D.L_U) :
    squaredDistance (D.sidePt (D.L_U - t)) (D.rot 1 (D.sidePt s)) ≤
      t ^ 2 + s ^ 2 + 4 * D.eps * t * s := by
  set p := D.sidePt (D.L_U - t)
  set q := D.sidePt s
  have hbp := D.sidePt_coords_bounds (x := D.L_U - t) (by linarith) (by linarith)
  have hbq := D.sidePt_coords_bounds (x := s) hs0 hsL
  have hdp := (D.sidePt_dist_bounds (x := D.L_U - t) (y := D.L_U) (by linarith) (by linarith)).2
  have hdq := (D.sidePt_dist_bounds (x := 0) (y := s) le_rfl hs0).2
  rw [D.sidePt_L_U] at hdp
  rw [D.sidePt_zero] at hdq
  set a := (D.S : ℝ) - p.1
  set b := -p.2
  set c := q.1
  set d := -q.2
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith [hbp.2.1]
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith [hbp.2.2.1]
  have hc0 : 0 ≤ c := hbq.1
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith [hbq.2.2.1]
  have hab_sq : a ^ 2 + b ^ 2 ≤ t ^ 2 := by
    have heq : squaredDistance p ((D.S : ℝ), 0) = a ^ 2 + b ^ 2 := by
      dsimp only [squaredDistance, a, b]; ring
    have heq2 : (D.L_U - (D.L_U - t)) ^ 2 = t ^ 2 := by ring
    linarith only [hdp, heq, heq2]
  have hcd_sq : c ^ 2 + d ^ 2 ≤ s ^ 2 := by
    have heq : squaredDistance (0, 0) q = c ^ 2 + d ^ 2 := by
      dsimp only [squaredDistance, c, d]; ring
    have heq2 : (s - 0) ^ 2 = s ^ 2 := by ring
    linarith only [hdq, heq, heq2]
  have ha_le : a ≤ t := by nlinarith only [hab_sq, ha0, ht0, sq_nonneg b]
  have hc_le : c ≤ s := by nlinarith only [hcd_sq, hc0, hs0, sq_nonneg d]
  have hb_le : b ≤ D.eps * t := by
    have hb1 : b = |p.2| := by rw [abs_of_nonpos hbp.2.2.1]
    have hb2 : b ≤ D.eps * a := by rw [hb1]; exact hbp.2.2.2.2
    exact hb2.trans (mul_le_mul_of_nonneg_left ha_le D.eps_pos.le)
  have hd_le : d ≤ D.eps * s := by
    have hd1 : d = |q.2| := by rw [abs_of_nonpos hbq.2.2.1]
    have hd2 : d ≤ D.eps * c := by rw [hd1]; exact hbq.2.2.2.1
    exact hd2.trans (mul_le_mul_of_nonneg_left hc_le D.eps_pos.le)
  have had : a * d ≤ t * (D.eps * s) := mul_le_mul ha_le hd_le hd0 ht0
  have hbc : b * c ≤ (D.eps * t) * s := mul_le_mul hb_le hc_le hc0 (mul_nonneg D.eps_pos.le ht0)
  have hsd : squaredDistance p (D.rot 1 q) = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) + 2 * (a * d + b * c) := by
    dsimp only [squaredDistance, rot, a, b, c, d]; simp only; ring
  rw [hsd]
  linarith only [hab_sq, hcd_sq, had, hbc]

lemma card_downward_closed_fin {N K : ℕ} (S : Finset (Fin N)) (hcard : S.card = K)
    (hdown : ∀ a b : Fin N, a < b → b ∈ S → a ∈ S) :
    ∀ i : Fin N, i ∈ S ↔ i.val < K := by
  let T : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < K)
  have hsub : S ⊆ T := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push Not at hge
    let U : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j ≤ i)
    have hUsub : U ⊆ S := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases eq_or_lt_of_le hj.2 with rfl | hlt
      · exact hi
      · exact hdown j i hlt hi
    have hUcard : U.card = i.val + 1 := by
      have heq : U = Finset.univ.filter (fun j : Fin N => j.val < i.val + 1) := by
        ext j; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      rw [heq]
      have hbij : (Finset.univ.filter (fun j : Fin N => j.val < i.val + 1)).card =
          (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨⟨b, by have := i.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hUsub
    omega
  have hKN : K ≤ N := by
    rw [← hcard]
    exact (Finset.card_le_univ S).trans (by simp)
  have hTcard : T.card = K := by
    have hbij : T.card = (Finset.range K).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hEq : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro i
  rw [hEq]
  simp [T]

lemma at_most_m_per_side (a : Fin (D.m + 1) → ℝ) (ha0 : 0 ≤ a ⟨0, Nat.zero_lt_succ _⟩)
    (ha_mono : StrictMono a) (haL : a ⟨D.m, Nat.lt_succ_self _⟩ < D.L_U)
    (ha_sep : ∀ j : ℕ, (hj : j < D.m) →
      D.dStar ^ 2 ≤ squaredDistance (D.sidePt (a ⟨j, by omega⟩)) (D.sidePt (a ⟨j + 1, by omega⟩))) :
    False := by
  have hle : ∀ j : ℕ, (hj : j ≤ D.m) → D.xStar j ≤ a ⟨j, by omega⟩ := by
    intro j
    induction j with
    | zero => intro _; rw [D.xStar_zero]; exact ha0
    | succ j ih =>
      intro hj
      have hj' : j < D.m := by omega
      have hprev := ih (by omega)
      have hdist : squaredDistance (D.sidePt (D.xStar j)) (D.sidePt (D.xStar (j + 1))) ≤
          squaredDistance (D.sidePt (a ⟨j, by omega⟩)) (D.sidePt (a ⟨j + 1, by omega⟩)) := by
        rw [D.xStar_step_dist j]
        exact ha_sep j hj'
      exact (D.cone_step_comparison (D.xStar_nonneg j) hprev (D.xStar_strictMono (Nat.lt_succ_self j))
        (ha_mono (show (⟨j, by omega⟩ : Fin (D.m + 1)) < ⟨j + 1, by omega⟩ from Nat.lt_succ_self j)) hdist).1
  have hend := hle D.m le_rfl
  rw [D.xStar_end] at hend
  linarith

lemma cone_chain_compare (z : Fin D.m → ℝ) (hz0 : 0 ≤ z ⟨0, by have := D.m_ge_three; omega⟩)
    (hz_mono : StrictMono z)
    (hz_sep : ∀ j : ℕ, (hj : j + 1 < D.m) →
      D.dStar ^ 2 ≤ squaredDistance (D.sidePt (z ⟨j, by omega⟩)) (D.sidePt (z ⟨j + 1, hj⟩))) :
    (∀ j : Fin D.m, D.xStar j.val ≤ z j) ∧
    (∀ j₀ j : Fin D.m, j₀ ≤ j →
      ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (j.val - j₀.val)) *
        squaredDistance (D.sidePt (D.xStar j₀.val)) (D.sidePt (z j₀)) ≤
        squaredDistance (D.sidePt (D.xStar j.val)) (D.sidePt (z j))) := by
  have hle : ∀ (j : ℕ) (hj : j < D.m), D.xStar j ≤ z ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; rw [D.xStar_zero]; exact hz0
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hdist : squaredDistance (D.sidePt (D.xStar j)) (D.sidePt (D.xStar (j + 1))) ≤
          squaredDistance (D.sidePt (z ⟨j, by omega⟩)) (D.sidePt (z ⟨j + 1, hj⟩)) := by
        rw [D.xStar_step_dist j]
        exact hz_sep j hj
      exact (D.cone_step_comparison (D.xStar_nonneg j) hprev (D.xStar_strictMono (Nat.lt_succ_self j))
        (hz_mono (show (⟨j, by omega⟩ : Fin D.m) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)) hdist).1
  refine ⟨fun j => hle j.val j.isLt, ?_⟩
  intro j₀
  have hind : ∀ (d : ℕ) (hd : j₀.val + d < D.m),
      ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * d) *
        squaredDistance (D.sidePt (D.xStar j₀.val)) (D.sidePt (z j₀)) ≤
        squaredDistance (D.sidePt (D.xStar (j₀.val + d))) (D.sidePt (z ⟨j₀.val + d, hd⟩)) := by
    intro d
    induction d with
    | zero =>
      intro hd
      simp only [Nat.mul_zero, pow_zero, one_mul, Nat.add_zero]
      rfl
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hstep := (D.cone_step_comparison (D.xStar_nonneg (j₀.val + d)) (hle (j₀.val + d) (by omega))
        (D.xStar_strictMono (Nat.lt_succ_self _))
        (hz_mono (show (⟨j₀.val + d, by omega⟩ : Fin D.m) < ⟨j₀.val + d + 1, hd⟩ from Nat.lt_succ_self _))
        (by rw [D.xStar_step_dist]; exact hz_sep (j₀.val + d) hd)).2
      have hpow : ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (d + 1)) =
          ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ 2 * ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * d) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprev (sq_nonneg _)).trans hstep
  intro j hj
  have h1 := hind (j.val - j₀.val) (by omega)
  have hidx : j₀.val + (j.val - j₀.val) = j.val := by omega
  have hfin : (⟨j₀.val + (j.val - j₀.val), by omega⟩ : Fin D.m) = j := Fin.ext hidx
  simpa only [hidx, hfin] using h1

lemma bernoulli_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    have hmul : (1 - (N : ℝ) * x) * (1 - x) ≤ (1 - x) ^ N * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : 1 - ((N + 1 : ℕ) : ℝ) * x ≤ (1 - (N : ℝ) * x) * (1 - x) := by
      push_cast
      have hnn : 0 ≤ (N : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg x)
      linarith only [hnn, show (1 - (N : ℝ) * x) * (1 - x) - (1 - ((N : ℝ) + 1) * x) = (N : ℝ) * x ^ 2 by ring]
    exact hquad.trans hmul

def nextSide4 (r : Fin 4) : Fin 4 := ⟨(r.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
def prevSide4 (r : Fin 4) : Fin 4 := ⟨(r.val + 3) % 4, Nat.mod_lt _ (by omega)⟩

lemma prevSide4_nextSide4 (r : Fin 4) : prevSide4 (nextSide4 r) = r := by
  ext; dsimp only [prevSide4, nextSide4]; omega

lemma nextSide4_prevSide4 (r : Fin 4) : nextSide4 (prevSide4 r) = r := by
  ext; dsimp only [prevSide4, nextSide4]; omega

lemma nextSide4_bijective : Function.Bijective nextSide4 :=
  ⟨fun a b h => by have := congrArg prevSide4 h; rwa [prevSide4_nextSide4, prevSide4_nextSide4] at this,
   fun b => ⟨prevSide4 b, nextSide4_prevSide4 b⟩⟩

lemma sideIdx_lt (r : Fin 4) {j : ℕ} (hj : j < D.m) : r.val * D.m + j < D.n := by
  have hr : r.val ≤ 3 := by have := r.isLt; omega
  have hmul : r.val * D.m ≤ 3 * D.m := Nat.mul_le_mul_right D.m hr
  dsimp only [n]; omega

lemma sorted_bdry_decompose (y : Fin D.n → ℝ) (hy_mono : StrictMono y)
    (hy_bnd : ∀ i, 0 ≤ y i ∧ y i < 4 * D.L_U)
    (hy_sep : ∀ i j, i ≠ j → D.dStar ^ 2 ≤ squaredDistance (D.bdryPt (y i)) (D.bdryPt (y j))) :
    ∀ r : Fin 4, ∀ j : Fin D.m,
      let idx : Fin D.n := ⟨r.val * D.m + j.val, D.sideIdx_lt r j.isLt⟩
      (r.val : ℝ) * D.L_U ≤ y idx ∧ y idx < ((r.val + 1 : ℕ) : ℝ) * D.L_U := by
  have hm := D.m_ge_three
  let sideSet (r : Fin 4) : Finset (Fin D.n) :=
    Finset.univ.filter fun i => (r.val : ℝ) * D.L_U ≤ y i ∧ y i < ((r.val + 1 : ℕ) : ℝ) * D.L_U
  have hcard_le : ∀ r : Fin 4, (sideSet r).card ≤ D.m := by
    intro r
    by_contra hgt
    push Not at hgt
    have hge : D.m + 1 ≤ (sideSet r).card := hgt
    let emb : Fin (sideSet r).card ↪o Fin D.n := (sideSet r).orderEmbOfFin rfl
    let a : Fin (D.m + 1) → ℝ := fun j =>
      y (emb ⟨j.val, lt_of_lt_of_le j.isLt hge⟩) - (r.val : ℝ) * D.L_U
    have ha_mem : ∀ j : Fin (D.m + 1), emb ⟨j.val, lt_of_lt_of_le j.isLt hge⟩ ∈ sideSet r :=
      fun j => Finset.orderEmbOfFin_mem (sideSet r) rfl ⟨j.val, lt_of_lt_of_le j.isLt hge⟩
    have ha0 : 0 ≤ a ⟨0, Nat.zero_lt_succ _⟩ := by
      have hm0 := (Finset.mem_filter.mp (ha_mem ⟨0, Nat.zero_lt_succ _⟩)).2.1
      dsimp only [a]; linarith
    have ha_mono : StrictMono a := by
      intro i j hij
      dsimp only [a]
      have h1 : emb ⟨i.val, lt_of_lt_of_le i.isLt hge⟩ < emb ⟨j.val, lt_of_lt_of_le j.isLt hge⟩ :=
        emb.strictMono (show (⟨i.val, _⟩ : Fin (sideSet r).card) < ⟨j.val, _⟩ from hij)
      linarith [hy_mono h1]
    have haL : a ⟨D.m, Nat.lt_succ_self _⟩ < D.L_U := by
      have hml := (Finset.mem_filter.mp (ha_mem ⟨D.m, Nat.lt_succ_self _⟩)).2.2
      dsimp only [a]; push_cast at hml; linarith
    have ha_sep : ∀ j : ℕ, (hj : j < D.m) →
        D.dStar ^ 2 ≤ squaredDistance (D.sidePt (a ⟨j, by omega⟩)) (D.sidePt (a ⟨j + 1, by omega⟩)) := by
      intro j hj
      have hm1 := (Finset.mem_filter.mp (ha_mem ⟨j, by omega⟩)).2
      have hm2 := (Finset.mem_filter.mp (ha_mem ⟨j + 1, by omega⟩)).2
      have ha1_nn : 0 ≤ a ⟨j, by omega⟩ := by dsimp only [a]; linarith [hm1.1]
      have ha1_lt : a ⟨j, by omega⟩ < D.L_U := by dsimp only [a]; push_cast at hm1; linarith [hm1.2]
      have ha2_nn : 0 ≤ a ⟨j + 1, by omega⟩ := by dsimp only [a]; linarith [hm2.1]
      have ha2_lt : a ⟨j + 1, by omega⟩ < D.L_U := by dsimp only [a]; push_cast at hm2; linarith [hm2.2]
      have hp1 : D.bdryPt (y (emb ⟨j, by omega⟩)) = D.rot r.val (D.sidePt (a ⟨j, by omega⟩)) := by
        have : y (emb ⟨j, by omega⟩) = (r.val : ℝ) * D.L_U + a ⟨j, by omega⟩ := by dsimp only [a]; ring
        rw [this]; exact D.bdryPt_side r.val r.isLt ha1_nn ha1_lt
      have hp2 : D.bdryPt (y (emb ⟨j + 1, by omega⟩)) = D.rot r.val (D.sidePt (a ⟨j + 1, by omega⟩)) := by
        have : y (emb ⟨j + 1, by omega⟩) = (r.val : ℝ) * D.L_U + a ⟨j + 1, by omega⟩ := by dsimp only [a]; ring
        rw [this]; exact D.bdryPt_side r.val r.isLt ha2_nn ha2_lt
      have hne : emb ⟨j, by omega⟩ ≠ emb ⟨j + 1, by omega⟩ := by
        intro heq
        have := emb.injective heq
        have := congrArg Fin.val this
        dsimp at this; omega
      have hsep := hy_sep _ _ hne
      rw [hp1, hp2, D.rot_isometry] at hsep
      exact hsep
    exact D.at_most_m_per_side a ha0 ha_mono haL ha_sep
  have hdisj : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → Disjoint (sideSet r₁) (sideSet r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    have hL := D.L_U_pos
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((r₁.val + 1 : ℕ) : ℝ) ≤ (r₂.val : ℝ) := by exact_mod_cast hlt
      have hmul : ((r₁.val + 1 : ℕ) : ℝ) * D.L_U ≤ (r₂.val : ℝ) * D.L_U :=
        mul_le_mul_of_nonneg_right hle hL.le
      linarith only [hm1.2, hm2.1, hmul]
    · have hle : ((r₂.val + 1 : ℕ) : ℝ) ≤ (r₁.val : ℝ) := by exact_mod_cast hgt
      have hmul : ((r₂.val + 1 : ℕ) : ℝ) * D.L_U ≤ (r₁.val : ℝ) * D.L_U :=
        mul_le_mul_of_nonneg_right hle hL.le
      linarith only [hm2.2, hm1.1, hmul]
  have hunion : Finset.univ.biUnion sideSet = (Finset.univ : Finset (Fin D.n)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, sideSet, Finset.mem_filter]
    rcases hy_bnd i with ⟨h0, h4⟩
    by_cases h1 : y i < D.L_U
    · exact ⟨⟨0, by omega⟩, by simp [h0, h1]⟩
    · by_cases h2 : y i < 2 * D.L_U
      · exact ⟨⟨1, by omega⟩, by push_cast; constructor <;> linarith⟩
      · by_cases h3 : y i < 3 * D.L_U
        · exact ⟨⟨2, by omega⟩, by push_cast; constructor <;> linarith⟩
        · exact ⟨⟨3, by omega⟩, by push_cast; constructor <;> linarith⟩
  have hsum_card : ∑ r : Fin 4, (sideSet r).card = 4 * D.m := by
    have h1 := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := sideSet)
      (fun r₁ _ r₂ _ hne => hdisj r₁ r₂ hne)
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hcard_eq : ∀ r : Fin 4, (sideSet r).card = D.m := by
    intro r
    have hsum4 : (sideSet 0).card + (sideSet 1).card + (sideSet 2).card + (sideSet 3).card = 4 * D.m := by
      have := hsum_card
      rw [Fin.sum_univ_four] at this
      exact this
    have h0 := hcard_le 0; have h1 := hcard_le 1; have h2 := hcard_le 2; have h3 := hcard_le 3
    fin_cases r
    · change (sideSet 0).card = D.m; omega
    · change (sideSet 1).card = D.m; omega
    · change (sideSet 2).card = D.m; omega
    · change (sideSet 3).card = D.m; omega
  -- For each cut r ∈ {0, 1, 2, 3, 4}, S_lt r = {i | y i < r * L_U} has card r * D.m
  have hlt_iff : ∀ (r : ℕ) (hr : r ≤ 4) (i : Fin D.n), y i < (r : ℝ) * D.L_U ↔ i.val < r * D.m := by
    intro r hr
    let Slt : Finset (Fin D.n) := Finset.univ.filter fun i => y i < (r : ℝ) * D.L_U
    have hSlt_eq : Slt = (Finset.univ.filter (fun s : Fin 4 => s.val < r)).biUnion sideSet := by
      ext i
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sideSet]
      constructor
      · intro hlt
        have hmem_u : i ∈ Finset.univ.biUnion sideSet := by rw [hunion]; exact Finset.mem_univ i
        rcases Finset.mem_biUnion.mp hmem_u with ⟨s, _, hs⟩
        rw [Finset.mem_filter] at hs
        refine ⟨s, ?_, hs.2⟩
        by_contra hge
        push Not at hge
        have hleR : (r : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hge
        have hmul : (r : ℝ) * D.L_U ≤ (s.val : ℝ) * D.L_U := mul_le_mul_of_nonneg_right hleR D.L_U_pos.le
        linarith only [hlt, hs.2.1, hmul]
      · rintro ⟨s, hs_lt, _, hs_ub⟩
        have hleR : ((s.val + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs_lt
        have hmul : ((s.val + 1 : ℕ) : ℝ) * D.L_U ≤ (r : ℝ) * D.L_U :=
          mul_le_mul_of_nonneg_right hleR D.L_U_pos.le
        linarith only [hs_ub, hmul]
    have hSlt_card : Slt.card = r * D.m := by
      rw [hSlt_eq, Finset.card_biUnion (fun a _ b _ hne => hdisj a b hne)]
      have hcongr : ∑ s ∈ Finset.univ.filter (fun s : Fin 4 => s.val < r), (sideSet s).card =
          ∑ _s ∈ Finset.univ.filter (fun s : Fin 4 => s.val < r), D.m :=
        Finset.sum_congr rfl fun s _ => hcard_eq s
      rw [hcongr, Finset.sum_const, smul_eq_mul]
      have hfc : (Finset.univ.filter (fun s : Fin 4 => s.val < r)).card = r := by
        have hbij : (Finset.univ.filter (fun s : Fin 4 => s.val < r)).card = (Finset.range r).card := by
          refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
          · intro s hs; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hs).2
          · intro s₁ _ s₂ _ h; exact Fin.ext h
          · intro b hb; rw [Finset.mem_range] at hb
            exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [hfc]
    have hdown : ∀ a b : Fin D.n, a < b → b ∈ Slt → a ∈ Slt := by
      intro a b hab hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, lt_trans (hy_mono hab) hb.2⟩
    intro i
    have := card_downward_closed_fin Slt hSlt_card hdown i
    simpa [Slt] using this
  intro r j
  let idx : Fin D.n := ⟨r.val * D.m + j.val, D.sideIdx_lt r j.isLt⟩
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 := (hlt_iff r.val (le_of_lt r.isLt) idx).mp hlt
    dsimp only [idx] at h1
    omega
  · exact (hlt_iff (r.val + 1) r.isLt idx).mpr (by dsimp only [idx]; have := j.isLt; nlinarith)

lemma sorted_bdry_regime_analysis (y : Fin D.n → ℝ) (hy_mono : StrictMono y)
    (hy_bnd : ∀ i, 0 ≤ y i ∧ y i < 4 * D.L_U)
    (hy_sep : ∀ i j, i ≠ j → D.dStar ^ 2 ≤ squaredDistance (D.bdryPt (y i)) (D.bdryPt (y j))) :
    let z : Fin 4 → Fin D.m → ℝ := fun r j =>
      y ⟨r.val * D.m + j.val, D.sideIdx_lt r j.isLt⟩ - (r.val : ℝ) * D.L_U
    let s : Fin 4 → ℝ := fun r => z r ⟨0, by have := D.m_ge_three; omega⟩
    let t : Fin 4 → ℝ := fun r => D.L_U - z (prevSide4 r) ⟨D.m - 1, by have := D.m_ge_three; omega⟩
    (∀ r : Fin 4, s r ≤ (1 / 10) * D.eps * D.dStar → y ⟨1, by have := D.n_ge_two; omega⟩ = D.dStar) ∧
    ((∀ r : Fin 4, s r ≤ (1 / 10) * D.eps * D.dStar) ∨
     (∀ r : Fin 4, t r ≤ (1 / 10) * D.eps * D.dStar ∧ 0 < s r)) := by
  have hm := D.m_ge_three
  have hdecomp := D.sorted_bdry_decompose y hy_mono hy_bnd hy_sep
  let z : Fin 4 → Fin D.m → ℝ := fun r j =>
    y ⟨r.val * D.m + j.val, D.sideIdx_lt r j.isLt⟩ - (r.val : ℝ) * D.L_U
  let s : Fin 4 → ℝ := fun r => z r ⟨0, by omega⟩
  let t : Fin 4 → ℝ := fun r => D.L_U - z (prevSide4 r) ⟨D.m - 1, by omega⟩
  have hz_bnd : ∀ r j, 0 ≤ z r j ∧ z r j < D.L_U := by
    intro r j
    have hd := hdecomp r j
    dsimp only [z]
    push_cast at hd
    constructor <;> linarith [hd.1, hd.2]
  have hz_mono : ∀ r, StrictMono (z r) := by
    intro r j₁ j₂ hlt
    dsimp only [z]
    have h1 : (⟨r.val * D.m + j₁.val, D.sideIdx_lt r j₁.isLt⟩ : Fin D.n) <
        ⟨r.val * D.m + j₂.val, D.sideIdx_lt r j₂.isLt⟩ := by
      change r.val * D.m + j₁.val < r.val * D.m + j₂.val; exact Nat.add_lt_add_left hlt _
    linarith [hy_mono h1]
  have hz_pt : ∀ r j, D.bdryPt (y ⟨r.val * D.m + j.val, D.sideIdx_lt r j.isLt⟩) =
      D.rot r.val (D.sidePt (z r j)) := by
    intro r j
    have hb := hz_bnd r j
    have heq : y ⟨r.val * D.m + j.val, D.sideIdx_lt r j.isLt⟩ =
        (r.val : ℝ) * D.L_U + z r j := by dsimp only [z]; ring
    rw [heq]
    exact D.bdryPt_side r.val r.isLt hb.1 hb.2
  have hz_sep : ∀ r : Fin 4, ∀ j : ℕ, (hj : j + 1 < D.m) →
      D.dStar ^ 2 ≤ squaredDistance (D.sidePt (z r ⟨j, by omega⟩)) (D.sidePt (z r ⟨j + 1, hj⟩)) := by
    intro r j hj
    have hne : (⟨r.val * D.m + j, D.sideIdx_lt r (by omega)⟩ : Fin D.n) ≠
        ⟨r.val * D.m + (j + 1), D.sideIdx_lt r hj⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h1 := hy_sep _ _ hne
    rw [hz_pt r ⟨j, by omega⟩, hz_pt r ⟨j + 1, hj⟩, D.rot_isometry] at h1
    exact h1
  have hchain : ∀ r : Fin 4, (∀ j : Fin D.m, D.xStar j.val ≤ z r j) ∧
      (∀ j₀ j : Fin D.m, j₀ ≤ j →
        ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (j.val - j₀.val)) *
          squaredDistance (D.sidePt (D.xStar j₀.val)) (D.sidePt (z r j₀)) ≤
          squaredDistance (D.sidePt (D.xStar j.val)) (D.sidePt (z r j))) :=
    fun r => D.cone_chain_compare (z r) (hz_bnd r _).1 (hz_mono r) (hz_sep r)
  have hs_bnd : ∀ r, 0 ≤ s r ∧ s r < D.L_U := fun r => hz_bnd r _
  have ht_pos : ∀ r, 0 < t r ∧ t r ≤ D.L_U := by
    intro r
    have hb := hz_bnd (prevSide4 r) ⟨D.m - 1, by omega⟩
    dsimp only [t]
    constructor <;> linarith
  -- t (nextSide4 r) ≤ dStar and (1/2) * s r ≤ dStar - t (nextSide4 r)
  have ht_le_dStar : ∀ r, t r ≤ D.dStar := by
    intro r
    have h1 := (hchain (prevSide4 r)).1 ⟨D.m - 1, by omega⟩
    dsimp only at h1
    rw [D.xStar_pred_m] at h1
    dsimp only [t]; linarith
  have heps_ratio_ge : (1 : ℝ) / 4 ≤ ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) / (1 + D.eps ^ 2) := by
    have he1 : 1 - 2 * D.eps ^ 2 ≤ (1 - D.eps ^ 2) / (1 + D.eps ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 - 2 * D.eps ^ 2) * (1 + D.eps ^ 2) = 1 - D.eps ^ 2 - 2 * D.eps ^ 4 := by ring
      nlinarith only [this, sq_nonneg (D.eps ^ 2)]
    have he2 : 1 - 2 * D.eps ^ 2 ≤ 1 / (1 + D.eps ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 - 2 * D.eps ^ 2) * (1 + D.eps ^ 2) = 1 - D.eps ^ 2 - 2 * D.eps ^ 4 := by ring
      nlinarith only [this, sq_nonneg D.eps, sq_nonneg (D.eps ^ 2)]
    have hnn : 0 ≤ 1 - 2 * D.eps ^ 2 := by nlinarith only [D.eps_pos, D.eps_lt_inv_100]
    have hratio_nn : 0 ≤ (1 - D.eps ^ 2) / (1 + D.eps ^ 2) :=
      div_nonneg (by nlinarith only [D.eps_pos, D.eps_lt_inv_100]) (by positivity)
    have hpow : (1 - 2 * D.eps ^ 2) ^ (2 * (D.m - 1) + 1) ≤
        ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) / (1 + D.eps ^ 2) := by
      rw [pow_succ, div_eq_mul_one_div]
      exact mul_le_mul (pow_le_pow_left₀ hnn he1 _) he2 hnn (pow_nonneg hratio_nn _)
    have hbern := bernoulli_one_sub (x := 2 * D.eps ^ 2) (by positivity) (by nlinarith only [D.eps_pos, D.eps_lt_inv_100])
      (2 * (D.m - 1) + 1)
    have hN_le : ((2 * (D.m - 1) + 1 : ℕ) : ℝ) ≤ 8 * (D.k : ℝ) := by
      have : 2 * (D.m - 1) + 1 ≤ 8 * D.k := by have := D.hk; dsimp only [m]; omega
      exact_mod_cast this
    have hk_eps : (D.k : ℝ) * D.eps ≤ 1 / 1000 := by
      have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
      have h1 := D.eps_le_small
      have h2 : (D.k : ℝ) * (1 / (1000 * ((D.k : ℝ) + 1) ^ 2)) ≤ 1 / 1000 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hk1]
      exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans h2
    have hsmall : ((2 * (D.m - 1) + 1 : ℕ) : ℝ) * (2 * D.eps ^ 2) ≤ 1 / 2 := by
      have hk_eps2 : (D.k : ℝ) * D.eps ^ 2 ≤ (1 / 1000) * (1 / 100) := by
        calc (D.k : ℝ) * D.eps ^ 2 = ((D.k : ℝ) * D.eps) * D.eps := by ring
          _ ≤ (1 / 1000) * (1 / 100) := mul_le_mul hk_eps D.eps_lt_inv_100.le D.eps_pos.le (by norm_num)
      have hmul : ((2 * (D.m - 1) + 1 : ℕ) : ℝ) * (2 * D.eps ^ 2) ≤ 8 * (D.k : ℝ) * (2 * D.eps ^ 2) :=
        mul_le_mul_of_nonneg_right hN_le (by positivity)
      linarith only [hmul, hk_eps2]
    linarith only [hpow, hbern, hsmall]
  have hprop : ∀ r : Fin 4, (1 / 2) * s r ≤ D.dStar - t (nextSide4 r) := by
    intro r
    have hc := (hchain r).2 ⟨0, by omega⟩ ⟨D.m - 1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    dsimp only at hc
    rw [Nat.sub_zero, D.xStar_zero, D.xStar_pred_m] at hc
    have htn : z r ⟨D.m - 1, by omega⟩ = D.L_U - t (nextSide4 r) := by
      dsimp only [t]; rw [prevSide4_nextSide4]; ring
    rw [htn] at hc
    have hlo := (D.sidePt_dist_bounds (x := 0) (y := s r) le_rfl (hs_bnd r).1).1
    have hhi := (D.sidePt_dist_bounds (x := D.L_U - D.dStar) (y := D.L_U - t (nextSide4 r))
      (by have := D.xStar_nonneg (D.m - 1); rw [D.xStar_pred_m] at this; exact this)
      (by linarith [ht_le_dStar (nextSide4 r)])).2
    have h1 : (((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) / (1 + D.eps ^ 2)) * (s r) ^ 2 ≤
        (D.dStar - t (nextSide4 r)) ^ 2 := by
      have hratio_nn : 0 ≤ (1 - D.eps ^ 2) / (1 + D.eps ^ 2) :=
        div_nonneg (by nlinarith only [D.eps_pos, D.eps_lt_inv_100]) (by positivity)
      have hmul1 : ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) * ((s r - 0) ^ 2 / (1 + D.eps ^ 2)) ≤
          ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) * squaredDistance (D.sidePt 0) (D.sidePt (s r)) :=
        mul_le_mul_of_nonneg_left hlo (pow_nonneg hratio_nn _)
      have heq1 : (((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) / (1 + D.eps ^ 2)) * (s r) ^ 2 =
          ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) * ((s r - 0) ^ 2 / (1 + D.eps ^ 2)) := by ring
      have heq2 : (D.L_U - t (nextSide4 r) - (D.L_U - D.dStar)) ^ 2 = (D.dStar - t (nextSide4 r)) ^ 2 := by ring
      rw [heq1]
      exact hmul1.trans (hc.trans (hhi.trans (by rw [heq2])))
    have h2 : ((1 / 2) * s r) ^ 2 ≤ (D.dStar - t (nextSide4 r)) ^ 2 := by
      have hmul : (1 / 4 : ℝ) * (s r) ^ 2 ≤
          (((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1)) / (1 + D.eps ^ 2)) * (s r) ^ 2 :=
        mul_le_mul_of_nonneg_right heps_ratio_ge (sq_nonneg _)
      have heq : ((1 / 2) * s r) ^ 2 = (1 / 4 : ℝ) * (s r) ^ 2 := by ring
      linarith only [heq, hmul, h1]
    nlinarith only [h2, (hs_bnd r).1, ht_le_dStar (nextSide4 r)]
  -- Corner inequality at every corner r
  have hcorner_sq : ∀ r : Fin 4, D.dStar ^ 2 ≤ t r ^ 2 + s r ^ 2 + 4 * D.eps * t r * s r := by
    intro r
    let rp := prevSide4 r
    have hne : (⟨rp.val * D.m + (D.m - 1), D.sideIdx_lt rp (by omega)⟩ : Fin D.n) ≠
        ⟨r.val * D.m + 0, D.sideIdx_lt r (by omega)⟩ := by
      intro h
      have hv := congrArg Fin.val h; dsimp at hv
      have hneq : rp.val ≠ r.val := by dsimp only [rp, prevSide4]; omega
      have h1 : (rp.val * D.m + (D.m - 1)) / D.m = rp.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have h2 : (r.val * D.m) / D.m = r.val := Nat.mul_div_cancel _ (by omega)
      have hdiv := congrArg (· / D.m) hv
      rw [h1, h2] at hdiv
      exact hneq hdiv
    have hsep := hy_sep _ _ hne
    rw [hz_pt rp ⟨D.m - 1, by omega⟩, hz_pt r ⟨0, by omega⟩] at hsep
    rw [← D.rot_isometry (4 - rp.val), ← D.rot_add, ← D.rot_add] at hsep
    have hmod0 : (4 - rp.val + rp.val) % 4 = 0 := by have := rp.isLt; omega
    have hmod1 : (4 - rp.val + r.val) % 4 = 1 := by dsimp only [rp, prevSide4]; have := r.isLt; omega
    rw [← D.rot_mod (4 - rp.val + rp.val), hmod0, D.rot_zero,
      ← D.rot_mod (4 - rp.val + r.val), hmod1] at hsep
    have hzt : z rp ⟨D.m - 1, by omega⟩ = D.L_U - t r := by dsimp only [t, rp]; ring
    rw [hzt] at hsep
    exact hsep.trans (D.corner_dist_upper (ht_pos r).1.le (ht_pos r).2 (hs_bnd r).1 (hs_bnd r).2.le)
  have hsum_ge_dStar : ∀ r : Fin 4, D.dStar ≤ t r + s r := by
    intro r
    have hsq := hcorner_sq r
    have hle : t r ^ 2 + s r ^ 2 + 4 * D.eps * t r * s r ≤ (t r + s r) ^ 2 := by
      have h1 : 4 * D.eps ≤ 2 := by linarith only [D.eps_lt_inv_100]
      have h2 : (4 * D.eps) * (t r * s r) ≤ 2 * (t r * s r) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (ht_pos r).1.le (hs_bnd r).1)
      have hid : (t r + s r) ^ 2 = t r ^ 2 + s r ^ 2 + 2 * (t r * s r) := by ring
      linarith only [h2, hid]
    have hsq2 : D.dStar ^ 2 ≤ (t r + s r) ^ 2 := hsq.trans hle
    nlinarith only [hsq2, D.dStar_pos, (ht_pos r).1, (hs_bnd r).1]
  -- Perimeter waste sum across all 4 sides
  have hside_gap : ∀ r : Fin 4, s r + t (nextSide4 r) ≤ D.L_U - ((D.m : ℝ) - 1) * D.dStar := by
    intro r
    have hstep_arc : ∀ j : ℕ, (hj : j + 1 < D.m) →
        D.dStar ≤ z r ⟨j + 1, hj⟩ - z r ⟨j, by omega⟩ := by
      intro j hj
      have h1 := hz_sep r j hj
      have h2 := (D.sidePt_dist_bounds (hz_bnd r ⟨j, by omega⟩).1
        (hz_mono r (show (⟨j, by omega⟩ : Fin D.m) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)).le).2
      have hsq : D.dStar ^ 2 ≤ (z r ⟨j + 1, hj⟩ - z r ⟨j, by omega⟩) ^ 2 := h1.trans h2
      have hpos : 0 ≤ z r ⟨j + 1, hj⟩ - z r ⟨j, by omega⟩ :=
        sub_nonneg.mpr (hz_mono r (show (⟨j, by omega⟩ : Fin D.m) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)).le
      nlinarith only [hsq, D.dStar_pos, hpos]
    have htele : ∀ (q : ℕ) (hq : q < D.m), (q : ℝ) * D.dStar ≤ z r ⟨q, hq⟩ - s r := by
      intro q
      induction q with
      | zero => intro _; simp [s]
      | succ q ih =>
        intro hq
        have hprev := ih (by omega)
        have hst := hstep_arc q hq
        push_cast; linarith only [hprev, hst]
    have hend := htele (D.m - 1) (by omega)
    have hzm : z r ⟨D.m - 1, by omega⟩ = D.L_U - t (nextSide4 r) := by
      dsimp only [t]; rw [prevSide4_nextSide4]; ring
    have hcast : ((D.m - 1 : ℕ) : ℝ) = (D.m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hzm, hcast] at hend
    linarith only [hend]
  have hwaste_all : ∀ r : Fin 4, s r + t r - D.dStar ≤ 4 * (D.m : ℝ) * D.eps ^ 2 * D.dStar := by
    have hsum_t : ∑ r : Fin 4, t (nextSide4 r) = ∑ r : Fin 4, t r :=
      Fintype.sum_bijective nextSide4 nextSide4_bijective _ _ (fun _ => rfl)
    have hsum_le : ∑ r : Fin 4, (s r + t r - D.dStar) ≤ 4 * (D.L_U - (D.m : ℝ) * D.dStar) := by
      have h1 : ∑ r : Fin 4, (s r + t (nextSide4 r)) ≤
          ∑ _r : Fin 4, (D.L_U - ((D.m : ℝ) - 1) * D.dStar) :=
        Finset.sum_le_sum fun r _ => hside_gap r
      rw [Finset.sum_add_distrib, hsum_t, ← Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : ∑ r : Fin 4, (s r + t r - D.dStar) = (∑ r : Fin 4, (s r + t r)) - 4 * D.dStar := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      push_cast at h1
      linarith only [h1, h2]
    have hLU_gap : D.L_U - (D.m : ℝ) * D.dStar ≤ (D.m : ℝ) * D.eps ^ 2 * D.dStar := by
      have h1 := D.dStar_bounds.1
      have hm_pos : (0 : ℝ) < D.m := Nat.cast_pos.mpr (by omega)
      have hs_pos : 0 < Real.sqrt (1 + D.eps ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ (mul_pos hm_pos hs_pos)] at h1
      have hsq := sqrt_one_add_sq_le D.eps
      have h2 : D.dStar * ((D.m : ℝ) * Real.sqrt (1 + D.eps ^ 2)) ≤
          D.dStar * ((D.m : ℝ) * (1 + D.eps ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hm_pos.le) D.dStar_pos.le
      linarith only [h1, h2]
    intro r
    have hterm : s r + t r - D.dStar ≤ ∑ q : Fin 4, (s q + t q - D.dStar) :=
      Finset.single_le_sum (f := fun q => s q + t q - D.dStar)
        (fun q _ => by linarith only [hsum_ge_dStar q]) (Finset.mem_univ r)
    linarith only [hterm, hsum_le, hLU_gap]
  -- Dichotomy at each corner: s r ≤ (1/10)*eps*dStar OR t r ≤ (1/10)*eps*dStar
  have h24meps : 24 * (D.m : ℝ) * D.eps ≤ 1 / 10 := by
    have hm4k : (D.m : ℝ) ≤ 4 * (D.k : ℝ) := by
      have : D.m ≤ 4 * D.k := by dsimp only [m]; omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < D.k := Nat.cast_pos.mpr D.hk
    have h1 : 24 * (D.m : ℝ) * D.eps ≤ 96 * (D.k : ℝ) * (1 / (1000 * ((D.k : ℝ) + 1) ^ 2)) := by
      have hm1 : 24 * (D.m : ℝ) ≤ 96 * (D.k : ℝ) := by linarith only [hm4k]
      exact mul_le_mul hm1 D.eps_le_small D.eps_pos.le (by positivity)
    have h2 : 96 * (D.k : ℝ) * (1 / (1000 * ((D.k : ℝ) + 1) ^ 2)) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : 0 ≤ ((D.k : ℝ) - 1) ^ 2 := sq_nonneg _
      nlinarith only [hsq, hk_pos]
    exact h1.trans h2
  have hdich : ∀ r : Fin 4, s r ≤ (1 / 10) * D.eps * D.dStar ∨ t r ≤ (1 / 10) * D.eps * D.dStar := by
    intro r
    have hsum_ub : s r + t r ≤ 2 * D.dStar := by
      have h1 := hwaste_all r
      have h4m : 4 * (D.m : ℝ) * D.eps ^ 2 ≤ 1 := by
        have : 4 * (D.m : ℝ) * D.eps ^ 2 = (1 / 6) * (24 * (D.m : ℝ) * D.eps) * D.eps := by ring
        have hmul := mul_le_mul h24meps D.eps_lt_inv_100.le D.eps_pos.le (by norm_num)
        linarith only [this, hmul]
      have hmul2 : (4 * (D.m : ℝ) * D.eps ^ 2) * D.dStar ≤ 1 * D.dStar :=
        mul_le_mul_of_nonneg_right h4m D.dStar_pos.le
      linarith only [h1, hmul2]
    have hprod_le : t r * s r ≤ 12 * (D.m : ℝ) * D.eps ^ 2 * D.dStar ^ 2 := by
      have h1 : (2 - 4 * D.eps) * (t r * s r) ≤ (t r + s r) ^ 2 - D.dStar ^ 2 := by
        have hsq := hcorner_sq r
        have hid : (t r + s r) ^ 2 - (t r ^ 2 + s r ^ 2 + 4 * D.eps * t r * s r) =
            (2 - 4 * D.eps) * (t r * s r) := by ring
        linarith only [hsq, hid]
      have h2 : t r * s r ≤ (2 - 4 * D.eps) * (t r * s r) := by
        have hge : 1 ≤ 2 - 4 * D.eps := by linarith only [D.eps_lt_inv_100]
        have := mul_le_mul_of_nonneg_right hge (mul_nonneg (ht_pos r).1.le (hs_bnd r).1)
        linarith only [this]
      have h3 : (t r + s r) ^ 2 - D.dStar ^ 2 = (t r + s r + D.dStar) * (s r + t r - D.dStar) := by ring
      have h4 : (t r + s r + D.dStar) * (s r + t r - D.dStar) ≤
          (3 * D.dStar) * (4 * (D.m : ℝ) * D.eps ^ 2 * D.dStar) :=
        mul_le_mul (by linarith only [hsum_ub]) (hwaste_all r) (by linarith only [hsum_ge_dStar r])
          (by linarith only [D.dStar_pos])
      linarith only [h1, h2, h3, h4]
    have h24bnd : 24 * (D.m : ℝ) * D.eps ^ 2 * D.dStar ≤ (1 / 10) * D.eps * D.dStar := by
      have h1 : (24 * (D.m : ℝ) * D.eps) * (D.eps * D.dStar) ≤ (1 / 10) * (D.eps * D.dStar) :=
        mul_le_mul_of_nonneg_right h24meps (mul_nonneg D.eps_pos.le D.dStar_pos.le)
      linarith only [h1]
    rcases le_or_gt (D.dStar / 2) (t r) with ht_big | ht_small
    · left
      have h1 : (D.dStar / 2) * s r ≤ t r * s r := mul_le_mul_of_nonneg_right ht_big (hs_bnd r).1
      have h2 : (D.dStar / 2) * s r ≤ (D.dStar / 2) * (24 * (D.m : ℝ) * D.eps ^ 2 * D.dStar) := by
        have heq : (D.dStar / 2) * (24 * (D.m : ℝ) * D.eps ^ 2 * D.dStar) =
            12 * (D.m : ℝ) * D.eps ^ 2 * D.dStar ^ 2 := by ring
        linarith only [h1, hprod_le, heq]
      exact (le_of_mul_le_mul_left h2 (by linarith only [D.dStar_pos])).trans h24bnd
    · right
      have hs_big : D.dStar / 2 ≤ s r := by linarith only [hsum_ge_dStar r, ht_small]
      have h1 : (D.dStar / 2) * t r ≤ t r * s r := by
        have := mul_le_mul_of_nonneg_left hs_big (ht_pos r).1.le; linarith only [this]
      have h2 : (D.dStar / 2) * t r ≤ (D.dStar / 2) * (24 * (D.m : ℝ) * D.eps ^ 2 * D.dStar) := by
        have heq : (D.dStar / 2) * (24 * (D.m : ℝ) * D.eps ^ 2 * D.dStar) =
            12 * (D.m : ℝ) * D.eps ^ 2 * D.dStar ^ 2 := by ring
        linarith only [h1, hprod_le, heq]
      exact (le_of_mul_le_mul_left h2 (by linarith only [D.dStar_pos])).trans h24bnd
  -- Regime T propagates forward around the 4-cycle
  have hT_step : ∀ r : Fin 4, t r ≤ (1 / 10) * D.eps * D.dStar → t (nextSide4 r) ≤ (1 / 10) * D.eps * D.dStar := by
    intro r htr
    have hs_big : (9 / 10) * D.dStar ≤ s r := by
      have h1 : (1 / 10) * D.eps * D.dStar ≤ (1 / 10) * D.dStar :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (le_of_lt (D.eps_lt_inv_100.trans (by norm_num))))
          D.dStar_pos.le
      linarith only [hsum_ge_dStar r, htr, h1]
    have htn_ub : t (nextSide4 r) ≤ (11 / 20) * D.dStar := by
      linarith only [hprop r, hs_big]
    rcases hdich (nextSide4 r) with hs_next | ht_next
    · exfalso
      have h1 : (1 / 10) * D.eps * D.dStar ≤ (1 / 10) * D.dStar :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (le_of_lt (D.eps_lt_inv_100.trans (by norm_num))))
          D.dStar_pos.le
      linarith only [hsum_ge_dStar (nextSide4 r), hs_next, htn_ub, h1, D.dStar_pos]
    · exact ht_next
  have hAll_or : (∀ r : Fin 4, s r ≤ (1 / 10) * D.eps * D.dStar) ∨
      (∀ r : Fin 4, t r ≤ (1 / 10) * D.eps * D.dStar ∧ 0 < s r) := by
    by_cases hS : ∀ r : Fin 4, s r ≤ (1 / 10) * D.eps * D.dStar
    · exact Or.inl hS
    · right
      push Not at hS
      rcases hS with ⟨r₀, hr₀⟩
      have ht0 : t r₀ ≤ (1 / 10) * D.eps * D.dStar := (hdich r₀).resolve_left (not_le.mpr hr₀)
      have ht1 := hT_step r₀ ht0
      have ht2 := hT_step (nextSide4 r₀) ht1
      have ht3 := hT_step (nextSide4 (nextSide4 r₀)) ht2
      have hallT : ∀ r : Fin 4, t r ≤ (1 / 10) * D.eps * D.dStar := by
        intro r
        fin_cases r₀ <;> fin_cases r <;> first | exact ht0 | exact ht1 | exact ht2 | exact ht3
      intro r
      refine ⟨hallT r, ?_⟩
      have h1 : (1 / 10) * D.eps * D.dStar ≤ (1 / 10) * D.dStar :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (le_of_lt (D.eps_lt_inv_100.trans (by norm_num))))
          D.dStar_pos.le
      linarith only [hsum_ge_dStar r, hallT r, h1, D.dStar_pos]
  -- Regime S forces s r = 0 for all r, hence y 1 = dStar!
  refine ⟨?_, hAll_or⟩
  intro r_init hs_init
  have hallS : ∀ r : Fin 4, s r ≤ (1 / 10) * D.eps * D.dStar := by
    rcases hAll_or with hS | hT
    · exact hS
    · exfalso
      have h1 : (1 / 10) * D.eps * D.dStar ≤ (1 / 10) * D.dStar :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (le_of_lt (D.eps_lt_inv_100.trans (by norm_num))))
          D.dStar_pos.le
      linarith only [hsum_ge_dStar r_init, hs_init, (hT r_init).1, h1, D.dStar_pos]
  have hamp : ∀ r : Fin 4, 10 * s r ≤ s (nextSide4 r) := by
    intro r
    let r' := nextSide4 r
    have hdiff_lb : (1 / 2) * D.dStar * s r ≤ D.dStar ^ 2 - t r' ^ 2 := by
      have h1 : D.dStar * ((1 / 2) * s r) ≤ (D.dStar + t r') * (D.dStar - t r') :=
        mul_le_mul (by linarith only [(ht_pos r').1]) (hprop r) (by linarith only [(hs_bnd r).1]) (by linarith only [D.dStar_pos, (ht_pos r').1])
      have hid : (D.dStar + t r') * (D.dStar - t r') = D.dStar ^ 2 - t r' ^ 2 := by ring
      linarith only [h1, hid]
    have hdiff_ub : D.dStar ^ 2 - t r' ^ 2 ≤ s r' * ((1 / 20) * D.dStar) := by
      have h1 : D.dStar ^ 2 - t r' ^ 2 ≤ s r' * (s r' + 4 * D.eps * t r') := by
        have hid : s r' * (s r' + 4 * D.eps * t r') = s r' ^ 2 + 4 * D.eps * t r' * s r' := by ring
        linarith only [hcorner_sq r', hid]
      have hfac : s r' + 4 * D.eps * t r' ≤ (1 / 20) * D.dStar := by
        have h4t : 4 * D.eps * t r' ≤ 4 * D.eps * D.dStar :=
          mul_le_mul_of_nonneg_left (ht_le_dStar r') (by linarith only [D.eps_pos])
        have h5e : 5 * D.eps * D.dStar ≤ (1 / 20) * D.dStar :=
          mul_le_mul_of_nonneg_right (by linarith only [D.eps_lt_inv_100]) D.dStar_pos.le
        linarith only [hallS r', h4t, h5e, mul_nonneg D.eps_pos.le D.dStar_pos.le]
      exact h1.trans (mul_le_mul_of_nonneg_left hfac (hs_bnd r').1)
    have hmul : ((1 / 20) * D.dStar) * (10 * s r) ≤ ((1 / 20) * D.dStar) * s r' := by
      linarith only [hdiff_lb, hdiff_ub]
    exact le_of_mul_le_mul_left hmul (by linarith only [D.dStar_pos])
  have hs_zero : ∀ r : Fin 4, s r = 0 := by
    have h0 := hamp 0; have h1 := hamp 1; have h2 := hamp 2; have h3 := hamp 3
    have hn0 : nextSide4 0 = 1 := rfl
    have hn1 : nextSide4 1 = 2 := rfl
    have hn2 : nextSide4 2 = 3 := rfl
    have hn3 : nextSide4 3 = 0 := rfl
    rw [hn0] at h0; rw [hn1] at h1; rw [hn2] at h2; rw [hn3] at h3
    have hs0 : s 0 = 0 := by linarith only [h0, h1, h2, h3, (hs_bnd 0).1]
    have hs1 : s 1 = 0 := by linarith only [h0, h1, h2, h3, hs0, (hs_bnd 1).1]
    have hs2 : s 2 = 0 := by linarith only [h0, h1, h2, h3, hs1, (hs_bnd 2).1]
    have hs3 : s 3 = 0 := by linarith only [h0, h1, h2, h3, hs2, (hs_bnd 3).1]
    intro r; fin_cases r <;> assumption
  -- Now s 1 = 0 forces t 1 = dStar, hence z 0 (m - 1) = xStar (m - 1), hence z 0 1 = xStar 1 = dStar!
  have ht1_eq : t 1 = D.dStar := by
    have hsq := hcorner_sq 1
    rw [hs_zero 1] at hsq
    have hge : D.dStar ≤ t 1 := by nlinarith only [hsq, D.dStar_pos, (ht_pos 1).1]
    exact le_antisymm (ht_le_dStar 1) hge
  have hz_end : z 0 ⟨D.m - 1, by omega⟩ = D.xStar (D.m - 1) := by
    have hzm : z 0 ⟨D.m - 1, by omega⟩ = D.L_U - t 1 := by
      dsimp only [t]; change z 0 ⟨D.m - 1, by omega⟩ = D.L_U - (D.L_U - z 0 ⟨D.m - 1, by omega⟩); ring
    rw [hzm, ht1_eq, D.xStar_pred_m]
  have hcmp1 := (hchain 0).2 ⟨1, by omega⟩ ⟨D.m - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  dsimp only at hcmp1
  rw [hz_end, show squaredDistance (D.sidePt (D.xStar (D.m - 1))) (D.sidePt (D.xStar (D.m - 1))) = 0 by
    simp [squaredDistance]] at hcmp1
  have hfac_pos : 0 < ((1 - D.eps ^ 2) / (1 + D.eps ^ 2)) ^ (2 * (D.m - 1 - 1)) := by
    have : 0 < (1 - D.eps ^ 2) / (1 + D.eps ^ 2) := div_pos (by nlinarith only [D.eps_pos, D.eps_lt_inv_100]) (by positivity)
    positivity
  have hsd0 : squaredDistance (D.sidePt (D.xStar 1)) (D.sidePt (z 0 ⟨1, by omega⟩)) ≤ 0 := by
    by_contra hpos; push Not at hpos
    have := mul_pos hfac_pos hpos
    linarith only [this, hcmp1]
  have hlb := (D.sidePt_dist_bounds (D.xStar_nonneg 1) ((hchain 0).1 ⟨1, by omega⟩)).1
  have hsq0 : (z 0 ⟨1, by omega⟩ - D.xStar 1) ^ 2 ≤ 0 := by
    have hle := hlb.trans hsd0
    rw [div_le_iff₀ (by positivity), zero_mul] at hle
    exact hle
  have hz01 : z 0 ⟨1, by omega⟩ = D.xStar 1 := by nlinarith only [hsq0]
  have hy1 : y ⟨1, by have := D.n_ge_two; omega⟩ = z 0 ⟨1, by omega⟩ := by
    dsimp only [z]; simp
  rw [hy1, hz01, D.xStar_one_eq_dStar]

lemma sorted_bdry_unique (y : Fin D.n → ℝ) (hy_mono : StrictMono y)
    (hy_bnd : ∀ i, 0 ≤ y i ∧ y i < 4 * D.L_U)
    (hy_sep : ∀ i j, i ≠ j → D.dStar ^ 2 ≤ squaredDistance (D.bdryPt (y i)) (D.bdryPt (y j))) :
    y ⟨1, by have := D.n_ge_two; omega⟩ = D.dStar := by
  have hreg := D.sorted_bdry_regime_analysis y hy_mono hy_bnd hy_sep
  rcases hreg.2 with hS | hT
  · exact hreg.1 0 (hS 0)
  · -- Regime T: reflect by diagRefl to obtain a Regime S placement with s' 0 > 0, contradiction!
    exfalso
    have hy0_pos : 0 < y ⟨0, by have := D.n_ge_two; omega⟩ := by
      have h0 := (hT 0).2
      simpa using h0
    have hy_pos : ∀ i : Fin D.n, 0 < y i := by
      intro i
      rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
      · have hi0 : i = ⟨0, by have := D.n_ge_two; omega⟩ := Fin.ext h0.symm
        rw [hi0]; exact hy0_pos
      · exact lt_trans hy0_pos (hy_mono (show (⟨0, by have := D.n_ge_two; omega⟩ : Fin D.n) < i from hpos))
    let y' : Fin D.n → ℝ := fun i => 4 * D.L_U - y ⟨D.n - 1 - i.val, by have := i.isLt; omega⟩
    have hy'_mono : StrictMono y' := by
      intro i j hij
      dsimp only [y']
      have hlt : (⟨D.n - 1 - j.val, by have := j.isLt; omega⟩ : Fin D.n) <
          ⟨D.n - 1 - i.val, by have := i.isLt; omega⟩ := by
        change D.n - 1 - j.val < D.n - 1 - i.val; have := j.isLt; omega
      linarith [hy_mono hlt]
    have hy'_bnd : ∀ i, 0 ≤ y' i ∧ y' i < 4 * D.L_U := by
      intro i
      have hb := hy_bnd ⟨D.n - 1 - i.val, by have := i.isLt; omega⟩
      have hp := hy_pos ⟨D.n - 1 - i.val, by have := i.isLt; omega⟩
      dsimp only [y']; constructor <;> linarith
    have hy'_sep : ∀ i j, i ≠ j → D.dStar ^ 2 ≤ squaredDistance (D.bdryPt (y' i)) (D.bdryPt (y' j)) := by
      intro i j hij
      let i' : Fin D.n := ⟨D.n - 1 - i.val, by have := i.isLt; omega⟩
      let j' : Fin D.n := ⟨D.n - 1 - j.val, by have := j.isLt; omega⟩
      have hne' : i' ≠ j' := by
        intro h; have hv := congrArg Fin.val h; dsimp only [i', j'] at hv
        have := i.isLt; have := j.isLt
        exact hij (Fin.ext (by omega))
      have hp1 : D.bdryPt (y' i) = diagRefl (D.bdryPt (y i')) :=
        (D.diagRefl_bdryPt (hy_pos i') (hy_bnd i').2).symm
      have hp2 : D.bdryPt (y' j) = diagRefl (D.bdryPt (y j')) :=
        (D.diagRefl_bdryPt (hy_pos j') (hy_bnd j').2).symm
      rw [hp1, hp2, diagRefl_isometry]
      exact hy_sep i' j' hne'
    have hs'0 : y' ⟨0, by have := D.n_ge_two; omega⟩ ≤ (1 / 10) * D.eps * D.dStar := by
      have ht0 := (hT 0).1
      have h3val : (prevSide4 0).val = 3 := rfl
      have hidx : (⟨D.n - 1 - 0, by have := D.n_ge_two; omega⟩ : Fin D.n) =
          ⟨(prevSide4 0).val * D.m + (D.m - 1), D.sideIdx_lt (prevSide4 0) (by have := D.m_ge_three; omega)⟩ := by
        ext; dsimp only [n]; rw [h3val]; have := D.m_ge_three; omega
      have heq : y' ⟨0, by have := D.n_ge_two; omega⟩ =
          D.L_U - (y ⟨(prevSide4 0).val * D.m + (D.m - 1), D.sideIdx_lt (prevSide4 0) (by have := D.m_ge_three; omega)⟩ -
            ((prevSide4 0).val : ℝ) * D.L_U) := by
        dsimp only [y']
        rw [hidx]
        have h3 : ((prevSide4 0).val : ℝ) = 3 := by rw [h3val]; norm_num
        rw [h3]; ring
      rw [heq]; exact ht0
    have hs'0_pos : 0 < y' ⟨0, by have := D.n_ge_two; omega⟩ := by
      dsimp only [y']; linarith [(hy_bnd ⟨D.n - 1 - 0, by have := D.n_ge_two; omega⟩).2]
    have hy'1 := (D.sorted_bdry_regime_analysis y' hy'_mono hy'_bnd hy'_sep).1 0 (by simpa using hs'0)
    -- Wait: y' 1 = dStar AND y' 0 < y' 1, while squaredDistance (bdryPt (y' 0)) (bdryPt (y' 1)) ≥ dStar^2!
    have hsep01 := hy'_sep ⟨0, by have := D.n_ge_two; omega⟩ ⟨1, by have := D.n_ge_two; omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have h0lt1 : y' ⟨0, by have := D.n_ge_two; omega⟩ < D.dStar := by
      rw [← hy'1]
      exact hy'_mono (Fin.mk_lt_mk.mpr (by omega))
    have hd_lt_L : D.dStar < D.L_U := by
      rw [← D.xStar_one_eq_dStar, ← D.xStar_end]
      exact D.xStar_strictMono (by have := D.m_ge_three; omega)
    have hp0 : D.bdryPt (y' ⟨0, by have := D.n_ge_two; omega⟩) = D.sidePt (y' ⟨0, by have := D.n_ge_two; omega⟩) := by
      have := D.bdryPt_side 0 (by omega) hs'0_pos.le (h0lt1.trans hd_lt_L)
      simpa [rot] using this
    have hp1 : D.bdryPt (y' ⟨1, by have := D.n_ge_two; omega⟩) = D.sidePt D.dStar := by
      rw [hy'1]
      have := D.bdryPt_side 0 (by omega) D.dStar_pos.le hd_lt_L
      simpa [rot] using this
    rw [hp0, hp1] at hsep01
    have hdist_ub := (D.sidePt_dist_bounds hs'0_pos.le h0lt1.le).2
    have hsq := hsep01.trans hdist_ub
    nlinarith only [hsq, hs'0_pos, h0lt1, D.dStar_pos]

lemma optimal_contains_sidePt_dStar (Q : Fin D.n → Point) (hQ : Feasible D.toInput Q (D.dStar ^ 2)) :
    ∃ i : Fin D.n, Q i = D.sidePt D.dStar := by
  have hQ_inj : Function.Injective Q := by
    intro i j hij
    by_contra hne
    have h1 := hQ.2 i j hne
    rw [hij] at h1
    simp only [squaredDistance, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at h1
    nlinarith only [h1, D.dStar_pos]
  have hex : ∀ i : Fin D.n, ∃ s ∈ Set.Ico 0 (4 * D.L_U), D.bdryPt s = Q i :=
    fun i => D.mem_frontier_exists_bdryPt (hQ.1 i)
  choose f hf_mem hf_eq using hex
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply hQ_inj
    rw [← hf_eq i, ← hf_eq j, hij]
  let S : Finset ℝ := Finset.univ.image f
  have hcard : S.card = D.n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin D.n ↪o ℝ := S.orderEmbOfFin hcard
  let y : Fin D.n → ℝ := fun i => emb i
  have hy_mem : ∀ i, ∃ j : Fin D.n, f j = y i := by
    intro i
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard i) with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  have hy_bnd : ∀ i, 0 ≤ y i ∧ y i < 4 * D.L_U := by
    intro i
    rcases hy_mem i with ⟨j, hj⟩
    rw [← hj]; exact hf_mem j
  have hy_sep : ∀ i₁ i₂, i₁ ≠ i₂ → D.dStar ^ 2 ≤ squaredDistance (D.bdryPt (y i₁)) (D.bdryPt (y i₂)) := by
    intro i₁ i₂ hne
    rcases hy_mem i₁ with ⟨j₁, hj₁⟩
    rcases hy_mem i₂ with ⟨j₂, hj₂⟩
    have hj_ne : j₁ ≠ j₂ := by
      intro heq; apply hne; apply emb.injective
      change y i₁ = y i₂; rw [← hj₁, ← hj₂, heq]
    rw [← hj₁, ← hj₂, hf_eq j₁, hf_eq j₂]
    exact hQ.2 j₁ j₂ hj_ne
  have hy1 := D.sorted_bdry_unique y emb.strictMono hy_bnd hy_sep
  rcases hy_mem ⟨1, by have := D.n_ge_two; omega⟩ with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [← hf_eq j, hj, hy1]
  have hd_lt_L : D.dStar < D.L_U := by
    rw [← D.xStar_one_eq_dStar, ← D.xStar_end]
    exact D.xStar_strictMono (by have := D.m_ge_three; omega)
  have := D.bdryPt_side 0 (by omega) D.dStar_pos.le hd_lt_L
  simpa [rot] using this

-- Section 5: Telescoping Galois degree lower bound

lemma poly_even_odd_decomp (p : Polynomial ℚ) :
    ∃ pe po : Polynomial ℚ,
      p = pe.comp (Polynomial.X ^ 2) + Polynomial.X * po.comp (Polynomial.X ^ 2) ∧
      2 * pe.natDegree ≤ p.natDegree ∧
      (po ≠ 0 → 2 * po.natDegree + 1 ≤ p.natDegree) := by
  let pe : Polynomial ℚ :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (p.coeff (2 * i))
  let po : Polynomial ℚ :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (p.coeff (2 * i + 1))
  have hpe_coeff : ∀ k : ℕ, pe.coeff k = p.coeff (2 * k) := by
    intro k
    dsimp only [pe]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i hi
        have hi_lt := Finset.mem_range.mp hi
        have hne : i ≠ k := by omega
        simp [hne]
  have hpo_coeff : ∀ k : ℕ, po.coeff k = p.coeff (2 * k + 1) := by
    intro k
    dsimp only [po]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i hi
        have hi_lt := Finset.mem_range.mp hi
        have hne : i ≠ k := by omega
        simp [hne]
  have hpe_comp : pe.comp (Polynomial.X ^ 2) =
      ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff (2 * i)) * Polynomial.X ^ (2 * i) := by
    dsimp only [pe]
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hpo_comp : Polynomial.X * po.comp (Polynomial.X ^ 2) =
      ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff (2 * i + 1)) * Polynomial.X ^ (2 * i + 1) := by
    dsimp only [po]
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    ring
  refine ⟨pe, po, ?_, ?_, ?_⟩
  · ext n
    rw [Polynomial.coeff_add, hpe_comp, hpo_comp, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hodd0 : ∑ i ∈ Finset.range (p.natDegree + 1),
          (if 2 * m = 2 * i + 1 then p.coeff (2 * i + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega)]
      rw [hodd0, add_zero]
      by_cases hm : m < p.natDegree + 1
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hne; rw [if_neg (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro i hi; have := Finset.mem_range.mp hi; rw [if_neg (by omega)]
    · have heven0 : ∑ i ∈ Finset.range (p.natDegree + 1),
          (if 2 * m + 1 = 2 * i then p.coeff (2 * i) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega)]
      rw [heven0, zero_add]
      by_cases hm : m < p.natDegree + 1
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hne; rw [if_neg (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro i hi; have := Finset.mem_range.mp hi; rw [if_neg (by omega)]
  · by_cases hpe0 : pe = 0
    · rw [hpe0]; simp
    · have hne : p.coeff (2 * pe.natDegree) ≠ 0 := by
        rw [← hpe_coeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hpe0
      exact Polynomial.le_natDegree_of_ne_zero hne
  · intro hpo0
    have hne : p.coeff (2 * po.natDegree + 1) ≠ 0 := by
      rw [← hpo_coeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hpo0
    exact Polynomial.le_natDegree_of_ne_zero hne

lemma poly_double_for_dStar {p : Polynomial ℚ} (hp_ne : p ≠ 0)
    (hp_eval : Polynomial.aeval (D.sidePt D.dStar).1 p = 0) :
    ∃ q : Polynomial ℚ, q ≠ 0 ∧ Polynomial.aeval D.dStar q = 0 ∧ q.natDegree ≤ 2 * p.natDegree := by
  rcases poly_even_odd_decomp p with ⟨pe, po, hp_eq, hdeg_e, hdeg_o⟩
  let c : ℚ := (D.A : ℚ) ^ 2 / (D.edgeLenSq 0 : ℚ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hA : (D.A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.A_pos.ne'
    have hN : (D.edgeLenSq 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (D.edgeLenSq_pos 0).ne'
    exact div_ne_zero (pow_ne_zero 2 hA) hN
  let h : Polynomial ℚ := pe ^ 2 - Polynomial.X * po ^ 2
  let g : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ 2
  let q : Polynomial ℚ := h.comp g
  have hh_ne : h ≠ 0 := by
    intro hh0
    have heq : pe ^ 2 = Polynomial.X * po ^ 2 := sub_eq_zero.mp hh0
    by_cases hpo0 : po = 0
    · rw [hpo0, zero_pow (by norm_num), mul_zero] at heq
      have hpe0 : pe = 0 := eq_zero_of_pow_eq_zero heq
      rw [hpe0, hpo0] at hp_eq
      simp at hp_eq
      exact hp_ne hp_eq
    · have hpo_sq_ne : po ^ 2 ≠ 0 := pow_ne_zero 2 hpo0
      have hpe_ne : pe ≠ 0 := by
        intro hpe0
        rw [hpe0, zero_pow (by norm_num)] at heq
        exact (mul_ne_zero Polynomial.X_ne_zero hpo_sq_ne) heq.symm
      have hd1 : (pe ^ 2).natDegree = 2 * pe.natDegree := by
        rw [Polynomial.natDegree_pow]
      have hd2 : (Polynomial.X * po ^ 2).natDegree = 1 + 2 * po.natDegree := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hpo_sq_ne,
          Polynomial.natDegree_X, Polynomial.natDegree_pow]
      have hdeq : (pe ^ 2).natDegree = (Polynomial.X * po ^ 2).natDegree := congrArg Polynomial.natDegree heq
      omega
  have hg_deg : g.natDegree = 2 := by
    dsimp only [g]
    rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_X_pow]
  have hq_ne : q ≠ 0 := by
    dsimp only [q]
    by_cases hdeg0 : h.natDegree = 0
    · have hC : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : h.coeff 0 ≠ 0 := by
        intro h0; rw [h0, map_zero] at hC; exact hh_ne hC
      rw [hC, Polynomial.C_comp]
      exact Polynomial.C_ne_zero.mpr hc0
    · intro hq0
      have hd : (h.comp g).natDegree = 0 := by rw [hq0, Polynomial.natDegree_zero]
      rw [Polynomial.natDegree_comp, hg_deg] at hd
      omega
  have hx1_sq : (D.sidePt D.dStar).1 ^ 2 = (c : ℝ) * D.dStar ^ 2 := by
    rw [D.sidePt_dStar_fst]
    have hlen_ne := (D.edgeLen_pos 0).ne'
    have hsq : D.edgeLen 0 ^ 2 = (D.edgeLenSq 0 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hcR : (c : ℝ) = (D.A : ℝ) ^ 2 / (D.edgeLenSq 0 : ℝ) := by dsimp only [c]; push_cast; rfl
    rw [hcR, div_pow, mul_pow, hsq]
    ring
  have hq_eval : Polynomial.aeval D.dStar q = 0 := by
    dsimp only [q, h, g]
    rw [Polynomial.aeval_comp]
    have hg_eval : Polynomial.aeval D.dStar (Polynomial.C c * Polynomial.X ^ 2) = (D.sidePt D.dStar).1 ^ 2 := by
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      change (c : ℝ) * D.dStar ^ 2 = (D.sidePt D.dStar).1 ^ 2
      exact hx1_sq.symm
    rw [hg_eval]
    simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X]
    have hp_ev2 : Polynomial.aeval ((D.sidePt D.dStar).1 ^ 2) pe +
        (D.sidePt D.dStar).1 * Polynomial.aeval ((D.sidePt D.dStar).1 ^ 2) po = 0 := by
      have h1 := hp_eval
      rw [hp_eq] at h1
      simpa [Polynomial.aeval_comp] using h1
    have hpe_eq : Polynomial.aeval ((D.sidePt D.dStar).1 ^ 2) pe =
        -((D.sidePt D.dStar).1 * Polynomial.aeval ((D.sidePt D.dStar).1 ^ 2) po) := by linarith
    rw [hpe_eq]; ring
  have hh_deg : h.natDegree ≤ p.natDegree := by
    dsimp only [h]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_pow_le).trans hdeg_e
    · by_cases hpo0 : po = 0
      · rw [hpo0, zero_pow (by norm_num), mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have h1 := hdeg_o hpo0
        have h2 : (Polynomial.X * po ^ 2).natDegree = 1 + 2 * po.natDegree := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hpo0),
            Polynomial.natDegree_X, Polynomial.natDegree_pow]
        omega
  have hq_deg : q.natDegree ≤ 2 * p.natDegree := by
    dsimp only [q]
    rw [Polynomial.natDegree_comp, hg_deg]
    omega
  exact ⟨q, hq_ne, hq_eval, hq_deg⟩

lemma complex_sq_eq_real_nonneg {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : z ^ 2 = (r : ℂ)) :
    z.im = 0 ∧ z.re ^ 2 = r := by
  have hre : z.re ^ 2 - z.im ^ 2 = r := by
    have := congrArg Complex.re hz
    simpa [sq, Complex.mul_re] using this
  have him : z.re * z.im + z.im * z.re = 0 := by
    have := congrArg Complex.im hz
    simpa [sq, Complex.mul_im] using this
  have hmul : z.re * z.im = 0 := by linarith only [him]
  rcases mul_eq_zero.mp hmul with hre0 | him0
  · rw [hre0] at hre
    have him0 : z.im = 0 := by nlinarith only [hre, hr]
    exact ⟨him0, by nlinarith only [hre, him0, hre0]⟩
  · exact ⟨him0, by nlinarith only [hre, him0]⟩

def realToComplexAlgHom : ℝ →ₐ[ℚ] ℂ where
  toFun := Complex.ofReal
  map_one' := Complex.ofReal_one
  map_mul' := Complex.ofReal_mul
  map_zero' := Complex.ofReal_zero
  map_add' := Complex.ofReal_add
  commutes' q := by
    change ((q : ℝ) : ℂ) = (q : ℂ)
    simp

lemma xStar_corner_eq {j : ℕ} (hj : j + 1 < 2 * D.k) :
    let b := D.cumLen (j + 1) - D.xStar (2 * j + 1)
    let a := D.xStar (2 * j + 2) - D.cumLen (j + 1)
    let dot := (D.A : ℝ) ^ 2 + (D.edgeDy j : ℝ) * (D.edgeDy (j + 1) : ℝ)
    b ^ 2 + a ^ 2 + 2 * b * a * (dot / (D.edgeLen j * D.edgeLen (j + 1))) = D.dStar ^ 2 := by
  intro b a dot
  have hj0 : j < 2 * D.k := by omega
  rcases D.xStar_in_edge hj0 with ⟨h1, h2, h3⟩
  rcases D.xStar_in_edge hj with ⟨h4, h5, h6⟩
  have hp1 := D.sidePt_on_edge hj0 (h1.trans h2.le) h3
  have hp2 := D.sidePt_on_edge hj h4 (h5.le.trans h6)
  have hL1 := D.edgeLen_pos j
  have hL2 := D.edgeLen_pos (j + 1)
  have hsq1 := D.edgeLen_sq j
  have hsq2 := D.edgeLen_sq (j + 1)
  have hcum := D.cumLen_succ j
  have hu1 : (D.xStar (2 * j + 1) - D.cumLen j) / D.edgeLen j = 1 - b / D.edgeLen j := by
    dsimp only [b]; field_simp [hL1.ne']; linarith
  have hu2 : (D.xStar (2 * j + 2) - D.cumLen (j + 1)) / D.edgeLen (j + 1) = a / D.edgeLen (j + 1) := rfl
  have hdx : (D.sidePt (D.xStar (2 * j + 2))).1 - (D.sidePt (D.xStar (2 * j + 1))).1 =
      (b / D.edgeLen j) * (D.A : ℝ) + (a / D.edgeLen (j + 1)) * (D.A : ℝ) := by
    have h2j2 : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [h2j2] at hp2
    rw [hp1, hp2, hu1, hu2]
    dsimp only [sideVert, sideVertX]
    push_cast; ring
  have hdy : (D.sidePt (D.xStar (2 * j + 2))).2 - (D.sidePt (D.xStar (2 * j + 1))).2 =
      (b / D.edgeLen j) * (D.edgeDy j : ℝ) + (a / D.edgeLen (j + 1)) * (D.edgeDy (j + 1) : ℝ) := by
    have h2j2 : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [h2j2] at hp2
    rw [hp1, hp2, hu1, hu2]
    dsimp only [sideVert, sideVertY]
    have hs1 : (D.sideVertY (j + 1) : ℝ) - (D.sideVertY j : ℝ) = (D.edgeDy j : ℝ) := by
      dsimp only [sideVertY]; rw [Finset.sum_range_succ]; push_cast; ring
    have hs2 : (D.sideVertY (j + 1 + 1) : ℝ) - (D.sideVertY (j + 1) : ℝ) = (D.edgeDy (j + 1) : ℝ) := by
      dsimp only [sideVertY]; rw [Finset.sum_range_succ]; push_cast; ring
    dsimp only [sideVertY] at hs1 hs2 ⊢
    linear_combination (b / D.edgeLen j) * hs1 + (a / D.edgeLen (j + 1)) * hs2
  have hsd := D.xStar_step_dist (2 * j + 1)
  have hstep_eq : 2 * j + 1 + 1 = 2 * j + 2 := by ring
  rw [hstep_eq] at hsd
  have hcalc : squaredDistance (D.sidePt (D.xStar (2 * j + 1))) (D.sidePt (D.xStar (2 * j + 2))) =
      ((D.sidePt (D.xStar (2 * j + 2))).1 - (D.sidePt (D.xStar (2 * j + 1))).1) ^ 2 +
      ((D.sidePt (D.xStar (2 * j + 2))).2 - (D.sidePt (D.xStar (2 * j + 1))).2) ^ 2 := by
    dsimp only [squaredDistance]; ring
  rw [hcalc, hdx, hdy] at hsd
  have hexp : ((b / D.edgeLen j) * (D.A : ℝ) + (a / D.edgeLen (j + 1)) * (D.A : ℝ)) ^ 2 +
      ((b / D.edgeLen j) * (D.edgeDy j : ℝ) + (a / D.edgeLen (j + 1)) * (D.edgeDy (j + 1) : ℝ)) ^ 2 =
      b ^ 2 * (((D.A : ℝ) ^ 2 + (D.edgeDy j : ℝ) ^ 2) / D.edgeLen j ^ 2) +
      a ^ 2 * (((D.A : ℝ) ^ 2 + (D.edgeDy (j + 1) : ℝ) ^ 2) / D.edgeLen (j + 1) ^ 2) +
      2 * b * a * (dot / (D.edgeLen j * D.edgeLen (j + 1))) := by
    dsimp only [dot]
    field_simp [hL1.ne', hL2.ne']
    ring
  rw [hexp, ← hsq1, ← hsq2, div_self (pow_ne_zero 2 hL1.ne'), div_self (pow_ne_zero 2 hL2.ne'),
    mul_one, mul_one] at hsd
  exact hsd

def edgeRadIdx (j : ℕ) (hj : j < 2 * D.k) : Fin D.k :=
  if h : j < D.k then ⟨D.k - 1 - j, by omega⟩ else ⟨j - D.k, by omega⟩

lemma edgeLenSq_eq_rad {j : ℕ} (hj : j < 2 * D.k) :
    D.edgeLenSq j = D.A ^ 2 + (D.t (D.edgeRadIdx j hj)) ^ 2 := by
  dsimp only [edgeLenSq, edgeDy, edgeRadIdx]
  by_cases h1 : j < D.k
  · simp [h1]
  · simp [h1, hj]

lemma edgeLen_le_three_dStar {j : ℕ} (hj : j < 2 * D.k) :
    D.edgeLen j ≤ 3 * D.dStar := by
  have hk := D.hk
  have h1 := (D.edgeLen_bounds hj).2
  have hsq := sqrt_one_add_sq_le D.eps
  have hL_ub : D.edgeLen j ≤ (D.A : ℝ) * (1 + D.eps ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_left hsq D.A_pos_real.le)
  have hd_lb := D.dStar_bounds_A.1
  have hm_le : (D.m : ℝ) ≤ 4 * (D.k : ℝ) := by
    have : D.m ≤ 4 * D.k := by dsimp only [m]; omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < D.m := Nat.cast_pos.mpr (by have := D.m_ge_three; omega)
  have hfrac : (1 : ℝ) / 2 ≤ 2 * (D.k : ℝ) / (D.m : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hm_pos]; linarith
  have he1 : (9 : ℝ) / 10 ≤ 1 - D.eps ^ 2 := by nlinarith only [D.eps_pos, D.eps_lt_inv_100]
  have he2 : 1 + D.eps ^ 2 ≤ 11 / 10 := by nlinarith only [D.eps_pos, D.eps_lt_inv_100]
  have hd_A : (1 / 2 : ℝ) * (D.A : ℝ) * (1 - D.eps ^ 2) ≤ D.dStar := by
    have hmul : (1 / 2 : ℝ) * (D.A : ℝ) ≤ (2 * (D.k : ℝ) / (D.m : ℝ)) * (D.A : ℝ) :=
      mul_le_mul_of_nonneg_right hfrac D.A_pos_real.le
    exact (mul_le_mul_of_nonneg_right hmul (by linarith)).trans hd_lb
  have hd_A2 : (9 / 20 : ℝ) * (D.A : ℝ) ≤ D.dStar := by
    have hmul : (1 / 2 : ℝ) * (D.A : ℝ) * (9 / 10) ≤ (1 / 2 : ℝ) * (D.A : ℝ) * (1 - D.eps ^ 2) :=
      mul_le_mul_of_nonneg_left he1 (by linarith only [D.A_pos_real])
    linarith only [hmul, hd_A]
  have hL_A2 : D.edgeLen j ≤ (11 / 10 : ℝ) * (D.A : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left he2 D.A_pos_real.le
    linarith only [hL_ub, hmul]
  linarith only [hL_A2, hd_A2, D.A_pos_real]

lemma boolSignQ_mul (a b : Bool) :
    (if a then (1 : ℚ) else -1) * (if b then 1 else -1) = if (a == b) then 1 else -1 := by
  cases a <;> cases b <;> norm_num

noncomputable def galoisGenSet : Set ℝ :=
  (Set.range fun i : Fin D.k => Real.sqrt ((D.A ^ 2 + (D.t i) ^ 2 : ℕ) : ℝ)) ∪
  {D.dStar} ∪
  (Set.range fun j : Fin (D.m + 1) => D.xStar j.val)

noncomputable def galoisField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ D.galoisGenSet

lemma dStar_mem_galoisField : D.dStar ∈ D.galoisField :=
  IntermediateField.subset_adjoin ℚ D.galoisGenSet (Or.inl (Or.inr rfl))

lemma xStar_mem_galoisField {j : ℕ} (hj : j ≤ D.m) : D.xStar j ∈ D.galoisField :=
  IntermediateField.subset_adjoin ℚ D.galoisGenSet (Or.inr ⟨⟨j, by omega⟩, rfl⟩)

lemma edgeLen_mem_galoisField {j : ℕ} (hj : j < 2 * D.k) : D.edgeLen j ∈ D.galoisField := by
  have heq : D.edgeLen j = Real.sqrt ((D.A ^ 2 + (D.t (D.edgeRadIdx j hj)) ^ 2 : ℕ) : ℝ) := by
    dsimp only [edgeLen]; rw [D.edgeLenSq_eq_rad hj]
  rw [heq]
  exact IntermediateField.subset_adjoin ℚ D.galoisGenSet (Or.inl (Or.inl ⟨D.edgeRadIdx j hj, rfl⟩))

lemma cumLen_mem_galoisField {j : ℕ} (hj : j ≤ 2 * D.k) : D.cumLen j ∈ D.galoisField := by
  induction j with
  | zero => rw [D.cumLen_zero]; exact D.galoisField.zero_mem
  | succ j ih =>
    rw [D.cumLen_succ]
    exact D.galoisField.add_mem (ih (by omega)) (D.edgeLen_mem_galoisField (by omega))

lemma isAlgebraic_galoisField (hd_int : IsIntegral ℚ D.dStar) :
    Algebra.IsAlgebraic ℚ D.galoisField := by
  have hrad_int : ∀ n : ℕ, IsIntegral ℚ (Real.sqrt (n : ℝ)) := by
    intro n
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (n : ℚ), Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [Real.sq_sqrt (Nat.cast_nonneg n), map_natCast]
    ring
  have hedgeLen_int : ∀ j, IsIntegral ℚ (D.edgeLen j) := fun j => hrad_int (D.edgeLenSq j)
  have hedgeLen_inv_int : ∀ j, IsIntegral ℚ (D.edgeLen j)⁻¹ := by
    intro j
    have heq : (D.edgeLen j)⁻¹ = algebraMap ℚ ℝ ((D.edgeLenSq j : ℚ)⁻¹) * D.edgeLen j := by
      have hpos := D.edgeLen_pos j
      have hsq : D.edgeLen j ^ 2 = (D.edgeLenSq j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      simp only [map_inv₀, map_natCast]
      field_simp [hpos.ne', (Nat.cast_pos.mpr (D.edgeLenSq_pos j)).ne']
      linarith
    rw [heq]
    exact IsIntegral.mul isIntegral_algebraMap (hedgeLen_int j)
  have hcumLen_int : ∀ j, IsIntegral ℚ (D.cumLen j) := by
    intro j
    induction j with
    | zero => rw [D.cumLen_zero]; exact isIntegral_zero
    | succ j ih => rw [D.cumLen_succ]; exact IsIntegral.add ih (hedgeLen_int j)
  have hxStar_int : ∀ j ≤ D.m, IsIntegral ℚ (D.xStar j) := by
    have heven : ∀ r < 2 * D.k, IsIntegral ℚ (D.xStar (2 * r)) := by
      intro r
      induction r with
      | zero => intro _; rw [Nat.mul_zero, D.xStar_zero]; exact isIntegral_zero
      | succ r ih =>
        intro hr
        have hr_lt : r < 2 * D.k := by omega
        have h2r : IsIntegral ℚ (D.xStar (2 * r)) := ih hr_lt
        have h2r1 : IsIntegral ℚ (D.xStar (2 * r + 1)) := by
          have heq : D.xStar (2 * r + 1) = D.xStar (2 * r) + D.dStar := by
            linarith [D.xStar_edge_step hr_lt]
          rw [heq]; exact IsIntegral.add h2r hd_int
        have hcorn := D.xStar_corner_eq hr
        set b := D.cumLen (r + 1) - D.xStar (2 * r + 1)
        set a := D.xStar (2 * r + 2) - D.cumLen (r + 1)
        set dot := (D.A : ℝ) ^ 2 + (D.edgeDy r : ℝ) * (D.edgeDy (r + 1) : ℝ)
        set B_coef := 2 * b * (dot / (D.edgeLen r * D.edgeLen (r + 1)))
        set C_coef := b ^ 2 - D.dStar ^ 2
        have hb_int : IsIntegral ℚ b := IsIntegral.sub (hcumLen_int (r + 1)) h2r1
        have hdot_int : IsIntegral ℚ dot := by
          have : dot = algebraMap ℚ ℝ (((D.A : ℚ) ^ 2 + (D.edgeDy r : ℚ) * (D.edgeDy (r + 1) : ℚ))) := by
            dsimp only [dot]
            simp only [map_add, map_pow, map_mul, map_natCast, map_intCast]
          rw [this]; exact isIntegral_algebraMap
        have hB_int : IsIntegral ℚ B_coef := by
          have heq : B_coef = algebraMap ℚ ℝ (2 : ℚ) * b * (dot * (D.edgeLen r)⁻¹ * (D.edgeLen (r + 1))⁻¹) := by
            dsimp only [B_coef]; simp only [map_ofNat]; ring
          rw [heq]
          exact IsIntegral.mul (IsIntegral.mul isIntegral_algebraMap hb_int)
            (IsIntegral.mul (IsIntegral.mul hdot_int (hedgeLen_inv_int r)) (hedgeLen_inv_int (r + 1)))
        have hC_int : IsIntegral ℚ C_coef :=
          IsIntegral.sub (IsIntegral.pow hb_int 2) (IsIntegral.pow hd_int 2)
        let I := integralClosure ℚ ℝ
        let bI : I := ⟨B_coef, hB_int⟩
        let cI : I := ⟨C_coef, hC_int⟩
        have ha_int_I : IsIntegral I a := by
          refine ⟨Polynomial.X ^ 2 + Polynomial.C bI * Polynomial.X + Polynomial.C cI, ?_, ?_⟩
          · have hdeg1 : (Polynomial.C bI * Polynomial.X + Polynomial.C cI).degree < (Polynomial.X ^ 2 : Polynomial I).degree := by
              rw [Polynomial.degree_X_pow]
              refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
              · exact (Polynomial.degree_C_mul_X_le bI).trans_lt (by decide)
              · exact Polynomial.degree_C_le.trans_lt (by decide)
            rw [add_assoc]
            exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
          · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
              Polynomial.eval₂_C, Polynomial.eval₂_X]
            change a ^ 2 + B_coef * a + C_coef = 0
            dsimp only [B_coef, C_coef]
            linarith only [hcorn]
        have ha_int : IsIntegral ℚ a := isIntegral_trans (R := ℚ) (A := I) a ha_int_I
        have h2r2 : D.xStar (2 * (r + 1)) = D.cumLen (r + 1) + a := by
          have : 2 * (r + 1) = 2 * r + 2 := by ring
          rw [this]; dsimp only [a]; ring
        rw [h2r2]
        exact IsIntegral.add (hcumLen_int (r + 1)) ha_int
    intro j hj
    rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
    · have hr : r < 2 * D.k := by have := D.hk; dsimp only [m] at hj; omega
      exact heven r hr
    · have hr : r < 2 * D.k := by have := D.hk; dsimp only [m] at hj; omega
      have h2r := heven r hr
      have heq : D.xStar (2 * r + 1) = D.xStar (2 * r) + D.dStar := by
        linarith [D.xStar_edge_step hr]
      rw [heq]; exact IsIntegral.add h2r hd_int
  have hS_int : ∀ x ∈ D.galoisGenSet, IsIntegral ℚ x := by
    intro x hx
    rcases hx with (⟨i, rfl⟩ | rfl) | ⟨j, rfl⟩
    · exact hrad_int (D.A ^ 2 + (D.t i) ^ 2)
    · exact hd_int
    · exact hxStar_int j.val (by have := j.isLt; omega)
  have hK_subalg : D.galoisField.toSubalgebra = Algebra.adjoin ℚ D.galoisGenSet :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (hS_int x hx).isAlgebraic
  have hA_int : Algebra.IsIntegral ℚ (Algebra.adjoin ℚ D.galoisGenSet) :=
    Algebra.IsIntegral.adjoin fun x hx => hS_int x hx
  exact ⟨fun x => by
    have hx_mem : (x : ℝ) ∈ Algebra.adjoin ℚ D.galoisGenSet := by rw [← hK_subalg]; exact x.2
    have hx_intR : IsIntegral ℚ (x : ℝ) :=
      IsIntegral.map (Algebra.adjoin ℚ D.galoisGenSet).val (hA_int.isIntegral ⟨(x : ℝ), hx_mem⟩)
    exact (IntermediateField.coe_isIntegral_iff.mp hx_intR).isAlgebraic⟩

lemma exists_dStar_fixing_hom
    (hInd : SqIndep (fun i : Fin D.k => D.A ^ 2 + (D.t i) ^ 2))
    {q : Polynomial ℚ} (hq_ne : q ≠ 0) (hq_eval : Polynomial.aeval D.dStar q = 0)
    (hq_lt : q.natDegree < 2 ^ D.k) :
    ∃ (φ : D.galoisField →ₐ[ℚ] ℂ) (η : Fin D.k → Bool),
      (∃ r₀ : Fin D.k, η r₀ = false) ∧
      φ ⟨D.dStar, D.dStar_mem_galoisField⟩ = (D.dStar : ℂ) ∧
      ∀ (j : ℕ) (hj : j < 2 * D.k),
        φ ⟨D.edgeLen j, D.edgeLen_mem_galoisField hj⟩ =
          ((boolSign (η (D.edgeRadIdx j hj)) * D.edgeLen j : ℝ) : ℂ) := by
  have hd_int : IsIntegral ℚ D.dStar := by
    refine ⟨q * Polynomial.C q.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hq_ne, ?_⟩
    change Polynomial.aeval D.dStar (q * Polynomial.C q.leadingCoeff⁻¹) = 0
    rw [map_mul, hq_eval, zero_mul]
  let N : Fin D.k → ℕ := fun i => D.A ^ 2 + (D.t i) ^ 2
  have hN_pos : ∀ i, 0 < N i := fun i => by dsimp only [N]; have := D.A_pos; positivity
  let E_bes : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ (Set.range fun i : Fin D.k => Real.sqrt (N i : ℝ))
  rcases besicovitch_automorphisms D.k N hN_pos hInd with ⟨τ, hτ_gen, _⟩
  have hK_alg : Algebra.IsAlgebraic ℚ D.galoisField := D.isAlgebraic_galoisField hd_int
  have hEK : E_bes ≤ D.galoisField := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    IntermediateField.subset_adjoin ℚ D.galoisGenSet (Or.inl (Or.inl hx))
  have hrad_mem_E : ∀ i : Fin D.k, Real.sqrt (N i : ℝ) ∈ E_bes := fun i =>
    IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  let ι_KC : D.galoisField →ₐ[ℚ] ℂ := realToComplexAlgHom.comp D.galoisField.val
  let L : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ D.galoisField ℂ
  have hnc : IsNormalClosure ℚ D.galoisField L :=
    @Algebra.IsAlgebraic.isNormalClosure_normalClosure ℚ D.galoisField ℂ _ _ _ _ _ hK_alg
      (fun _ => IsAlgClosed.splits _)
  have hnorm : Normal ℚ L := hnc.normal
  let ι_KL : D.galoisField →ₐ[ℚ] L := {
    toFun := fun x => ⟨ι_KC x, AlgHom.fieldRange_le_normalClosure ι_KC ⟨x, rfl⟩⟩
    map_one' := Subtype.ext (map_one ι_KC)
    map_mul' := fun x y => Subtype.ext (map_mul ι_KC x y)
    map_zero' := Subtype.ext (map_zero ι_KC)
    map_add' := fun x y => Subtype.ext (map_add ι_KC x y)
    commutes' := fun r => Subtype.ext (ι_KC.commutes r) }
  let ι_EL : E_bes →ₐ[ℚ] L := ι_KL.comp (IntermediateField.inclusion hEK)
  let _ : Algebra E_bes L := ι_EL.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ E_bes L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap ℚ L r = ι_EL (algebraMap ℚ E_bes r)
    exact (ι_EL.commutes r).symm
  let σ_lift (ε : Fin D.k → Bool) : L ≃ₐ[ℚ] L := (τ ε).liftNormal L
  have hσ_lift_rad : ∀ (ε : Fin D.k → Bool) (i : Fin D.k),
      σ_lift ε (ι_KL ⟨Real.sqrt (N i : ℝ), hEK (hrad_mem_E i)⟩) =
        algebraMap ℚ L (if ε i then 1 else -1) * ι_KL ⟨Real.sqrt (N i : ℝ), hEK (hrad_mem_E i)⟩ := by
    intro ε i
    have hcomm : σ_lift ε (ι_EL ⟨Real.sqrt (N i : ℝ), hrad_mem_E i⟩) =
        ι_EL (τ ε ⟨Real.sqrt (N i : ℝ), hrad_mem_E i⟩) := (τ ε).liftNormal_commutes L _
    apply Subtype.ext
    have h1 := congrArg Subtype.val hcomm
    have hgen := hτ_gen ε i
    have h2 : ((ι_EL (τ ε ⟨Real.sqrt (N i : ℝ), hrad_mem_E i⟩) : L) : ℂ) =
        ((boolSign (ε i) * Real.sqrt (N i : ℝ) : ℝ) : ℂ) := by
      change ((τ ε ⟨Real.sqrt (N i : ℝ), hrad_mem_E i⟩ : ℝ) : ℂ) = _
      rw [hgen]
    have h3 : σ_lift ε (ι_EL ⟨Real.sqrt (N i : ℝ), hrad_mem_E i⟩) =
        σ_lift ε (ι_KL ⟨Real.sqrt (N i : ℝ), hEK (hrad_mem_E i)⟩) := rfl
    rw [← h3, h1, h2, IntermediateField.coe_mul]
    have hq_val : ((algebraMap ℚ L (if ε i then (1 : ℚ) else -1) : L) : ℂ) =
        algebraMap ℚ ℂ (if ε i then (1 : ℚ) else -1) := L.val.commutes _
    rw [hq_val]
    change ((boolSign (ε i) * Real.sqrt (N i : ℝ) : ℝ) : ℂ) =
      algebraMap ℚ ℂ (if ε i then (1 : ℚ) else -1) * (Real.sqrt (N i : ℝ) : ℂ)
    cases ε i <;> simp [boolSign]
  let dL : L := ι_KL ⟨D.dStar, D.dStar_mem_galoisField⟩
  let qC : Polynomial ℂ := q.map (algebraMap ℚ ℂ)
  have hqC_ne : qC ≠ 0 := Polynomial.map_ne_zero hq_ne
  have hmem_roots : ∀ ε : Fin D.k → Bool, ((σ_lift ε dL : L) : ℂ) ∈ qC.roots.toFinset := by
    intro ε
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hqC_ne, Polynomial.IsRoot.def]
    have hd_aeval : Polynomial.aeval dL q = 0 := by
      apply Subtype.val_injective
      change L.val (Polynomial.aeval dL q) = L.val 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply]
      have hval : L.val dL = realToComplexAlgHom D.dStar := rfl
      rw [hval, Polynomial.aeval_algHom_apply, hq_eval, map_zero]
    have h1 : Polynomial.aeval ((σ_lift ε dL : L) : ℂ) q = 0 := by
      change Polynomial.aeval (L.val (σ_lift ε dL)) q = 0
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, hd_aeval, map_zero, map_zero]
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
  have hcard_lt : qC.roots.toFinset.card < (Finset.univ : Finset (Fin D.k → Bool)).card := by
    have h1 : qC.roots.toFinset.card ≤ qC.roots.card := Multiset.toFinset_card_le _
    have h2 : qC.roots.card ≤ qC.natDegree := Polynomial.card_roots' _
    have h3 : qC.natDegree = q.natDegree := Polynomial.natDegree_map _
    have h4 : (Finset.univ : Finset (Fin D.k → Bool)).card = 2 ^ D.k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun ε _ => hmem_roots ε) with
    ⟨ε₁, _, ε₂, _, hε_ne, hε_eq⟩
  let σ : L ≃ₐ[ℚ] L := (σ_lift ε₁).trans (σ_lift ε₂).symm
  have hσ_dStar : σ dL = dL := by
    dsimp only [σ]
    rw [AlgEquiv.trans_apply]
    have hEqL : σ_lift ε₁ dL = σ_lift ε₂ dL := Subtype.ext hε_eq
    rw [hEqL, AlgEquiv.symm_apply_apply]
  let η : Fin D.k → Bool := fun i => (ε₁ i == ε₂ i)
  have hη_exists_false : ∃ r₀ : Fin D.k, η r₀ = false := by
    by_contra hall
    push Not at hall
    apply hε_ne
    ext i
    have htrue : (ε₁ i == ε₂ i) = true := by
      cases hb : (ε₁ i == ε₂ i)
      · exact absurd hb (hall i)
      · rfl
    exact beq_iff_eq.mp htrue
  have hσ_rad : ∀ i : Fin D.k,
      σ (ι_KL ⟨Real.sqrt (N i : ℝ), hEK (hrad_mem_E i)⟩) =
        algebraMap ℚ L (if η i then 1 else -1) * ι_KL ⟨Real.sqrt (N i : ℝ), hEK (hrad_mem_E i)⟩ := by
    intro i
    let x := ι_KL ⟨Real.sqrt (N i : ℝ), hEK (hrad_mem_E i)⟩
    have h1 := hσ_lift_rad ε₁ i
    have h2 := hσ_lift_rad ε₂ i
    have hsymm : (σ_lift ε₂).symm x = algebraMap ℚ L (if ε₂ i then 1 else -1) * x := by
      apply (σ_lift ε₂).injective
      rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.commutes]
      dsimp only [x]
      rw [h2, ← mul_assoc, ← map_mul]
      cases ε₂ i <;> simp
    dsimp only [σ]
    rw [AlgEquiv.trans_apply, h1, map_mul, AlgEquiv.commutes, hsymm, ← mul_assoc, ← map_mul]
    rw [boolSignQ_mul]
  let φ : D.galoisField →ₐ[ℚ] ℂ := L.val.comp (σ.toAlgHom.comp ι_KL)
  refine ⟨φ, η, hη_exists_false, ?_, ?_⟩
  · dsimp only [φ]
    change ((σ dL : L) : ℂ) = (D.dStar : ℂ)
    rw [hσ_dStar]
    rfl
  · intro j hj
    let r := D.edgeRadIdx j hj
    have heq : (⟨D.edgeLen j, D.edgeLen_mem_galoisField hj⟩ : D.galoisField) =
        ⟨Real.sqrt (N r : ℝ), hEK (hrad_mem_E r)⟩ := by
      apply Subtype.ext; dsimp only [edgeLen, N]; rw [D.edgeLenSq_eq_rad hj]
    rw [heq]
    dsimp only [φ]
    change ((σ (ι_KL ⟨Real.sqrt (N r : ℝ), hEK (hrad_mem_E r)⟩) : L) : ℂ) = _
    rw [hσ_rad r, IntermediateField.coe_mul]
    have hq_val : ((algebraMap ℚ L (if η r then (1 : ℚ) else -1) : L) : ℂ) =
        algebraMap ℚ ℂ (if η r then (1 : ℚ) else -1) := L.val.commutes _
    rw [hq_val]
    have hL_eq : D.edgeLen j = Real.sqrt (N r : ℝ) := by
      dsimp only [edgeLen, N]; rw [D.edgeLenSq_eq_rad hj]
    rw [hL_eq]
    change algebraMap ℚ ℂ (if η r then (1 : ℚ) else -1) * (Real.sqrt (N r : ℝ) : ℂ) =
      ((boolSign (η r) * Real.sqrt (N r : ℝ) : ℝ) : ℂ)
    cases η r <;> simp [boolSign]

noncomputable def cCos (j : ℕ) : ℝ :=
  ((D.A : ℝ) ^ 2 + (D.edgeDy j : ℝ) * (D.edgeDy (j + 1) : ℝ)) / (D.edgeLen j * D.edgeLen (j + 1))

noncomputable def sSin (j : ℕ) : ℝ :=
  ((D.A : ℝ) * ((D.edgeDy (j + 1) : ℝ) - (D.edgeDy j : ℝ))) / (D.edgeLen j * D.edgeLen (j + 1))

lemma cCos_sq_add_sSin_sq (j : ℕ) : D.cCos j ^ 2 + D.sSin j ^ 2 = 1 := by
  have hL1 := D.edgeLen_pos j
  have hL2 := D.edgeLen_pos (j + 1)
  have hsq1 := D.edgeLen_sq j
  have hsq2 := D.edgeLen_sq (j + 1)
  dsimp only [cCos, sSin]
  field_simp [hL1.ne', hL2.ne']
  rw [hsq1, hsq2]
  ring

lemma sSin_abs_le {j : ℕ} (hj : j + 1 < 2 * D.k) : |D.sSin j| ≤ 2 * D.eps := by
  dsimp only [sSin]
  have hL1 := (D.edgeLen_bounds (by omega : j < 2 * D.k)).1
  have hL2 := (D.edgeLen_bounds hj).1
  have hdy1 := D.edgeDy_abs_le (by omega : j < 2 * D.k)
  have hdy2 := D.edgeDy_abs_le hj
  rw [abs_div, abs_mul, abs_of_pos D.A_pos_real, abs_of_pos (mul_pos (D.edgeLen_pos j) (D.edgeLen_pos (j + 1)))]
  rw [div_le_iff₀ (mul_pos (D.edgeLen_pos j) (D.edgeLen_pos (j + 1)))]
  have hdiff : |(D.edgeDy (j + 1) : ℝ) - (D.edgeDy j : ℝ)| ≤ 2 * D.eps * (D.A : ℝ) := by
    calc |(D.edgeDy (j + 1) : ℝ) - (D.edgeDy j : ℝ)|
        ≤ |(D.edgeDy (j + 1) : ℝ)| + |(D.edgeDy j : ℝ)| := abs_sub _ _
      _ ≤ D.eps * (D.A : ℝ) + D.eps * (D.A : ℝ) := add_le_add hdy2 hdy1
      _ = 2 * D.eps * (D.A : ℝ) := by ring
  have hA2 : (D.A : ℝ) * (D.A : ℝ) ≤ D.edgeLen j * D.edgeLen (j + 1) :=
    mul_le_mul hL1.le hL2.le D.A_pos_real.le (D.edgeLen_pos j).le
  calc (D.A : ℝ) * |(D.edgeDy (j + 1) : ℝ) - (D.edgeDy j : ℝ)|
      ≤ (D.A : ℝ) * (2 * D.eps * (D.A : ℝ)) := mul_le_mul_of_nonneg_left hdiff D.A_pos_real.le
    _ = (2 * D.eps) * ((D.A : ℝ) * (D.A : ℝ)) := by ring
    _ ≤ (2 * D.eps) * (D.edgeLen j * D.edgeLen (j + 1)) :=
        mul_le_mul_of_nonneg_left hA2 (by linarith only [D.eps_pos])

lemma cCos_pos {j : ℕ} (hj : j + 1 < 2 * D.k) : 0 < D.cCos j := by
  dsimp only [cCos]
  apply div_pos _ (mul_pos (D.edgeLen_pos j) (D.edgeLen_pos (j + 1)))
  have hdy1 := D.edgeDy_abs_le (by omega : j < 2 * D.k)
  have hdy2 := D.edgeDy_abs_le hj
  have hprod : |(D.edgeDy j : ℝ) * (D.edgeDy (j + 1) : ℝ)| ≤ (D.eps * (D.A : ℝ)) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hdy1 hdy2 (abs_nonneg _) (mul_nonneg D.eps_pos.le D.A_pos_real.le)
  have hlt1 : D.eps ^ 2 < 1 := by nlinarith only [D.eps_pos, D.eps_lt_inv_100]
  have hA2_pos : 0 < (D.A : ℝ) ^ 2 := pow_pos D.A_pos_real 2
  have hmul : D.eps ^ 2 * (D.A : ℝ) ^ 2 < 1 * (D.A : ℝ) ^ 2 := mul_lt_mul_of_pos_right hlt1 hA2_pos
  have hlow := (abs_le.mp hprod).1
  have hsq : (D.eps * (D.A : ℝ)) ^ 2 = D.eps ^ 2 * (D.A : ℝ) ^ 2 := by ring
  linarith only [hlow, hsq, hmul]

lemma telescoping_sign_contradiction
    (φ : D.galoisField →ₐ[ℚ] ℂ) (η : Fin D.k → Bool)
    (hη_exists_false : ∃ r₀ : Fin D.k, η r₀ = false)
    (hφ_dStar : φ ⟨D.dStar, D.dStar_mem_galoisField⟩ = (D.dStar : ℂ))
    (hφ_edgeLen_raw : ∀ (j : ℕ) (hj : j < 2 * D.k),
      φ ⟨D.edgeLen j, D.edgeLen_mem_galoisField hj⟩ =
        ((boolSign (η (D.edgeRadIdx j hj)) * D.edgeLen j : ℝ) : ℂ)) :
    False := by
  have hd_pos := D.dStar_pos
  have he_pos := D.eps_pos
  let epsE (j : ℕ) : ℝ := if h : j < 2 * D.k then boolSign (η (D.edgeRadIdx j h)) else 1
  have hepsE_sq : ∀ j, epsE j ^ 2 = 1 := by
    intro j; dsimp only [epsE]; split_ifs
    · exact boolSign_sq _
    · norm_num
  have hepsE_abs : ∀ j, |epsE j| = 1 := by
    intro j; dsimp only [epsE]; split_ifs
    · cases η (D.edgeRadIdx j _) <;> norm_num [boolSign]
    · norm_num
  have hepsE_le_one : ∀ j, epsE j ≤ 1 := by
    intro j; dsimp only [epsE]; split_ifs
    · cases η (D.edgeRadIdx j _) <;> norm_num [boolSign]
    · norm_num
  have hφ_edgeLen : ∀ (j : ℕ) (hj : j < 2 * D.k),
      φ ⟨D.edgeLen j, D.edgeLen_mem_galoisField hj⟩ = ((epsE j * D.edgeLen j : ℝ) : ℂ) := by
    intro j hj
    dsimp only [epsE]; rw [dif_pos hj]; exact hφ_edgeLen_raw j hj
  let uC (j : ℕ) : ℂ :=
    if h : j < 2 * D.k then
      (epsE j : ℂ) * φ ⟨D.xStar (2 * j) - D.cumLen j,
        D.galoisField.sub_mem (D.xStar_mem_galoisField (by dsimp only [m]; omega))
          (D.cumLen_mem_galoisField (by omega))⟩
    else 0
  let vC (j : ℕ) : ℂ :=
    if h : j < 2 * D.k then
      (epsE j : ℂ) * φ ⟨D.cumLen (j + 1) - D.xStar (2 * j + 1),
        D.galoisField.sub_mem (D.cumLen_mem_galoisField (by omega))
          (D.xStar_mem_galoisField (by dsimp only [m]; omega))⟩
    else 0
  have huC_zero : uC 0 = 0 := by
    have h0 : 0 < 2 * D.k := by have := D.hk; omega
    dsimp only [uC]; rw [dif_pos h0]
    have hval : (⟨D.xStar (2 * 0) - D.cumLen 0,
        D.galoisField.sub_mem (D.xStar_mem_galoisField (by dsimp only [m]; omega))
          (D.cumLen_mem_galoisField (by omega))⟩ : D.galoisField) = 0 := by
      apply Subtype.ext; simp [D.xStar_zero, D.cumLen_zero]
    rw [hval, map_zero, mul_zero]
  have hvC_last : vC (2 * D.k - 1) = 0 := by
    have hk := D.hk
    have hl : 2 * D.k - 1 < 2 * D.k := by omega
    dsimp only [vC]; rw [dif_pos hl]
    have hval : (⟨D.cumLen (2 * D.k - 1 + 1) - D.xStar (2 * (2 * D.k - 1) + 1),
        D.galoisField.sub_mem (D.cumLen_mem_galoisField (by omega))
          (D.xStar_mem_galoisField (by dsimp only [m]; omega))⟩ : D.galoisField) = 0 := by
      apply Subtype.ext
      have h1 : 2 * D.k - 1 + 1 = 2 * D.k := by omega
      have h2 : 2 * (2 * D.k - 1) + 1 = D.m := by dsimp only [m]; omega
      change D.cumLen (2 * D.k - 1 + 1) - D.xStar (2 * (2 * D.k - 1) + 1) = 0
      rw [h1, h2, D.xStar_end]; dsimp only [L_U]; ring
    rw [hval, map_zero, mul_zero]
  have hedge_eqC : ∀ j, (hj : j < 2 * D.k) →
      uC j + vC j + ((epsE j * D.dStar : ℝ) : ℂ) = (D.edgeLen j : ℂ) := by
    intro j hj
    dsimp only [uC, vC]; rw [dif_pos hj, dif_pos hj]
    have hrel : (⟨D.xStar (2 * j) - D.cumLen j,
          D.galoisField.sub_mem (D.xStar_mem_galoisField (by dsimp only [m]; omega))
            (D.cumLen_mem_galoisField (by omega))⟩ : D.galoisField) +
        ⟨D.cumLen (j + 1) - D.xStar (2 * j + 1),
          D.galoisField.sub_mem (D.cumLen_mem_galoisField (by omega))
            (D.xStar_mem_galoisField (by dsimp only [m]; omega))⟩ +
        ⟨D.dStar, D.dStar_mem_galoisField⟩ = ⟨D.edgeLen j, D.edgeLen_mem_galoisField hj⟩ := by
      apply Subtype.ext
      change (D.xStar (2 * j) - D.cumLen j) + (D.cumLen (j + 1) - D.xStar (2 * j + 1)) + D.dStar = D.edgeLen j
      linarith [D.xStar_edge_step hj, D.cumLen_succ j]
    have hφrel := congrArg φ hrel
    rw [map_add, map_add, hφ_dStar, hφ_edgeLen j hj] at hφrel
    have hmul := congrArg (fun z : ℂ => (epsE j : ℂ) * z) hφrel
    have hesq : (epsE j : ℂ) * (epsE j : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, hepsE_sq j, Complex.ofReal_one]
    push_cast at hmul ⊢
    linear_combination hmul + (D.edgeLen j : ℂ) * hesq
  have hcorner_eqC : ∀ j, (hj : j + 1 < 2 * D.k) →
      (uC (j + 1) + (D.cCos j : ℂ) * vC j) ^ 2 = (D.dStar : ℂ) ^ 2 - (D.sSin j : ℂ) ^ 2 * vC j ^ 2 := by
    intro j hj
    have hj0 : j < 2 * D.k := by omega
    let bK : D.galoisField := ⟨D.cumLen (j + 1) - D.xStar (2 * j + 1),
      D.galoisField.sub_mem (D.cumLen_mem_galoisField (by omega))
        (D.xStar_mem_galoisField (by dsimp only [m]; omega))⟩
    let aK : D.galoisField := ⟨D.xStar (2 * (j + 1)) - D.cumLen (j + 1),
      D.galoisField.sub_mem (D.xStar_mem_galoisField (by dsimp only [m]; omega))
        (D.cumLen_mem_galoisField (by omega))⟩
    let L1K : D.galoisField := ⟨D.edgeLen j, D.edgeLen_mem_galoisField hj0⟩
    let L2K : D.galoisField := ⟨D.edgeLen (j + 1), D.edgeLen_mem_galoisField hj⟩
    let dotQ : ℚ := (D.A : ℚ) ^ 2 + (D.edgeDy j : ℚ) * (D.edgeDy (j + 1) : ℚ)
    let cK : D.galoisField := algebraMap ℚ D.galoisField dotQ / (L1K * L2K)
    have hKeq : bK ^ 2 + aK ^ 2 + algebraMap ℚ D.galoisField (2 : ℚ) * bK * aK * cK =
        ⟨D.dStar, D.dStar_mem_galoisField⟩ ^ 2 := by
      apply Subtype.ext
      have hc := D.xStar_corner_eq hj
      have h2j2 : 2 * (j + 1) = 2 * j + 2 := by ring
      dsimp only [bK, aK, cK, L1K, L2K]
      simp only [IntermediateField.coe_add, IntermediateField.coe_pow, IntermediateField.coe_mul,
        IntermediateField.coe_div]
      have h2K : ((algebraMap ℚ D.galoisField (2 : ℚ) : D.galoisField) : ℝ) = 2 := by
        have hc1 : ((algebraMap ℚ D.galoisField (2 : ℚ) : D.galoisField) : ℝ) = algebraMap ℚ ℝ (2 : ℚ) :=
          D.galoisField.val.commutes (2 : ℚ)
        rw [hc1]; simp
      have hdotK : ((algebraMap ℚ D.galoisField dotQ : D.galoisField) : ℝ) =
          (D.A : ℝ) ^ 2 + (D.edgeDy j : ℝ) * (D.edgeDy (j + 1) : ℝ) := by
        have hc1 : ((algebraMap ℚ D.galoisField dotQ : D.galoisField) : ℝ) = algebraMap ℚ ℝ dotQ :=
          D.galoisField.val.commutes dotQ
        rw [hc1]
        dsimp only [dotQ]; simp only [map_add, map_pow, map_mul, map_natCast, map_intCast]
      rw [h2j2, h2K, hdotK]
      exact hc
    have hφeq := congrArg φ hKeq
    dsimp only [cK] at hφeq
    simp only [map_add, map_pow, map_mul, map_div₀, AlgHom.commutes] at hφeq
    dsimp only [L1K, L2K] at hφeq
    rw [hφ_dStar, hφ_edgeLen j hj0, hφ_edgeLen (j + 1) hj] at hφeq
    have hφ_c : (algebraMap ℚ ℂ dotQ) / (((epsE j * D.edgeLen j : ℝ) : ℂ) *
        ((epsE (j + 1) * D.edgeLen (j + 1) : ℝ) : ℂ)) =
        (epsE j : ℂ) * (epsE (j + 1) : ℂ) * (D.cCos j : ℂ) := by
      have hdotC : algebraMap ℚ ℂ dotQ =
          (((D.A : ℝ) ^ 2 + (D.edgeDy j : ℝ) * (D.edgeDy (j + 1) : ℝ) : ℝ) : ℂ) := by
        dsimp only [dotQ]
        simp only [map_add, map_pow, map_mul, map_natCast, map_intCast]
        push_cast; rfl
      have hL1ne : (D.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.edgeLen_pos j).ne'
      have hL2ne : (D.edgeLen (j + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.edgeLen_pos (j + 1)).ne'
      have he1sq : (epsE j : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, hepsE_sq j, Complex.ofReal_one]
      have he2sq : (epsE (j + 1) : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, hepsE_sq (j + 1), Complex.ofReal_one]
      have he1ne : (epsE j : ℂ) ≠ 0 := by intro h0; rw [h0] at he1sq; norm_num at he1sq
      have he2ne : (epsE (j + 1) : ℂ) ≠ 0 := by intro h0; rw [h0] at he2sq; norm_num at he2sq
      rw [hdotC]
      dsimp only [cCos]
      push_cast
      field_simp [hL1ne, hL2ne, he1ne, he2ne]
      rw [he1sq, he2sq]
      ring
    rw [hφ_c] at hφeq
    have hu_eq : uC (j + 1) = (epsE (j + 1) : ℂ) * φ aK := by dsimp only [uC]; rw [dif_pos hj]
    have hv_eq : vC j = (epsE j : ℂ) * φ bK := by dsimp only [vC]; rw [dif_pos hj0]
    have he1sq : (epsE j : ℂ) ^ 2 = 1 := by rw [← Complex.ofReal_pow, hepsE_sq j, Complex.ofReal_one]
    have he2sq : (epsE (j + 1) : ℂ) ^ 2 = 1 := by rw [← Complex.ofReal_pow, hepsE_sq (j + 1), Complex.ofReal_one]
    have hcsC : (D.cCos j : ℂ) ^ 2 = 1 - (D.sSin j : ℂ) ^ 2 := by
      have h1 : (D.cCos j : ℂ) ^ 2 + (D.sSin j : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, D.cCos_sq_add_sSin_sq j, Complex.ofReal_one]
      linear_combination h1
    rw [hu_eq, hv_eq]
    have h2Q : (algebraMap ℚ ℂ (2 : ℚ)) = (2 : ℂ) := by norm_num
    rw [h2Q] at hφeq
    calc ((epsE (j + 1) : ℂ) * φ aK + (D.cCos j : ℂ) * ((epsE j : ℂ) * φ bK)) ^ 2
        = (epsE (j + 1) : ℂ) ^ 2 * φ aK ^ 2 + (D.cCos j : ℂ) ^ 2 * (epsE j : ℂ) ^ 2 * φ bK ^ 2 +
            2 * φ bK * φ aK * ((epsE j : ℂ) * (epsE (j + 1) : ℂ) * (D.cCos j : ℂ)) := by ring
      _ = φ aK ^ 2 + (1 - (D.sSin j : ℂ) ^ 2) * φ bK ^ 2 +
            2 * φ bK * φ aK * ((epsE j : ℂ) * (epsE (j + 1) : ℂ) * (D.cCos j : ℂ)) := by
          rw [he1sq, he2sq, hcsC]; ring
      _ = (φ bK ^ 2 + φ aK ^ 2 + 2 * φ bK * φ aK * ((epsE j : ℂ) * (epsE (j + 1) : ℂ) * (D.cCos j : ℂ))) -
            (D.sSin j : ℂ) ^ 2 * ((epsE j : ℂ) ^ 2 * φ bK ^ 2) := by
          rw [he1sq]; ring
      _ = (D.dStar : ℂ) ^ 2 - (D.sSin j : ℂ) ^ 2 * ((epsE j : ℂ) * φ bK) ^ 2 := by
          rw [hφeq]; ring
  have hreal_bnd : ∀ j < 2 * D.k,
      (uC j).im = 0 ∧ (vC j).im = 0 ∧
      |(uC j).re| ≤ 5 * (j : ℝ) * D.dStar ∧
      |(vC j).re| ≤ (5 * (j : ℝ) + 4) * D.dStar := by
    intro j
    induction j with
    | zero =>
      intro h0
      have hu0_re : (uC 0).re = 0 := by rw [huC_zero]; rfl
      have hu0_im : (uC 0).im = 0 := by rw [huC_zero]; rfl
      have hv0_eq : vC 0 = ((D.edgeLen 0 - epsE 0 * D.dStar : ℝ) : ℂ) := by
        have h := hedge_eqC 0 h0
        rw [huC_zero, zero_add] at h
        push_cast at h ⊢
        linear_combination h
      have hv0_im : (vC 0).im = 0 := by rw [hv0_eq]; exact Complex.ofReal_im _
      have hv0_re : (vC 0).re = D.edgeLen 0 - epsE 0 * D.dStar := by rw [hv0_eq]; exact Complex.ofReal_re _
      have hv0_abs : |(vC 0).re| ≤ 4 * D.dStar := by
        rw [hv0_re]
        calc |D.edgeLen 0 - epsE 0 * D.dStar|
            ≤ |D.edgeLen 0| + |epsE 0 * D.dStar| := abs_sub _ _
          _ = D.edgeLen 0 + D.dStar := by
              rw [abs_of_pos (D.edgeLen_pos 0), abs_mul, hepsE_abs 0, one_mul, abs_of_pos hd_pos]
          _ ≤ 3 * D.dStar + D.dStar := add_le_add (D.edgeLen_le_three_dStar h0) le_rfl
          _ = 4 * D.dStar := by ring
      refine ⟨hu0_im, hv0_im, ?_, ?_⟩
      · simp [hu0_re]
      · simpa using hv0_abs
    | succ j ih =>
      intro hj1
      rcases ih (by omega) with ⟨_, hv_im, _, hv_abs⟩
      have hv_real : vC j = ((vC j).re : ℂ) := Complex.ext rfl (by simpa using hv_im)
      have hv_10k : |(vC j).re| ≤ 10 * (D.k : ℝ) * D.dStar := by
        have hj_le : 5 * (j : ℝ) + 4 ≤ 10 * (D.k : ℝ) := by
          have : 5 * j + 4 ≤ 10 * D.k := by omega
          exact_mod_cast this
        exact hv_abs.trans (mul_le_mul_of_nonneg_right hj_le hd_pos.le)
      have hsv_small : |D.sSin j * (vC j).re| ≤ (1 / 20) * D.dStar := by
        rw [abs_mul]
        have hs := D.sSin_abs_le hj1
        have hkeps : (D.k : ℝ) * D.eps ≤ 1 / 1000 := by
          have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
          have h2 : (D.k : ℝ) * (1 / (1000 * ((D.k : ℝ) + 1) ^ 2)) ≤ 1 / 1000 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hk1]
          exact (mul_le_mul_of_nonneg_left D.eps_le_small (by linarith)).trans h2
        calc |D.sSin j| * |(vC j).re|
            ≤ (2 * D.eps) * (10 * (D.k : ℝ) * D.dStar) :=
              mul_le_mul hs hv_10k (abs_nonneg _) (by linarith only [he_pos])
          _ = 20 * ((D.k : ℝ) * D.eps) * D.dStar := by ring
          _ ≤ 20 * (1 / 1000) * D.dStar := mul_le_mul_of_nonneg_right (by linarith only [hkeps]) hd_pos.le
          _ ≤ (1 / 20) * D.dStar := by linarith only [hd_pos]
      have hr_nn : 0 ≤ D.dStar ^ 2 - D.sSin j ^ 2 * (vC j).re ^ 2 := by
        have hsq : (D.sSin j * (vC j).re) ^ 2 ≤ ((1 / 20) * D.dStar) ^ 2 := by
          rw [← sq_abs (D.sSin j * (vC j).re)]
          exact sq_le_sq' (by linarith only [abs_nonneg (D.sSin j * (vC j).re), hd_pos]) hsv_small
        have hid : (D.sSin j * (vC j).re) ^ 2 = D.sSin j ^ 2 * (vC j).re ^ 2 := by ring
        nlinarith only [hsq, hid, hd_pos]
      have hceq := hcorner_eqC j hj1
      rw [hv_real] at hceq
      have hceq' : (uC (j + 1) + (D.cCos j : ℂ) * ((vC j).re : ℂ)) ^ 2 =
          ((D.dStar ^ 2 - D.sSin j ^ 2 * (vC j).re ^ 2 : ℝ) : ℂ) := by
        rw [hceq]; push_cast; ring
      rcases complex_sq_eq_real_nonneg hr_nn hceq' with ⟨hz_im, hz_re⟩
      have hu1_im : (uC (j + 1)).im = 0 := by
        have : (uC (j + 1) + (D.cCos j : ℂ) * ((vC j).re : ℂ)).im = (uC (j + 1)).im := by
          simp [Complex.add_im, Complex.mul_im]
        linarith only [hz_im, this]
      have hz_re_eq : (uC (j + 1) + (D.cCos j : ℂ) * ((vC j).re : ℂ)).re =
          (uC (j + 1)).re + D.cCos j * (vC j).re := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hz_re_eq] at hz_re
      have hz_abs : |(uC (j + 1)).re + D.cCos j * (vC j).re| ≤ D.dStar := by
        have hle : ((uC (j + 1)).re + D.cCos j * (vC j).re) ^ 2 ≤ D.dStar ^ 2 := by
          have hnn : 0 ≤ D.sSin j ^ 2 * (vC j).re ^ 2 := by positivity
          linarith only [hz_re, hnn]
        rw [← sq_abs] at hle
        nlinarith only [hle, abs_nonneg ((uC (j + 1)).re + D.cCos j * (vC j).re), hd_pos]
      have hc_le1 : |D.cCos j| ≤ 1 := by
        have hsq : D.cCos j ^ 2 ≤ 1 := by linarith only [D.cCos_sq_add_sSin_sq j, sq_nonneg (D.sSin j)]
        rw [← sq_abs] at hsq
        nlinarith only [hsq, abs_nonneg (D.cCos j)]
      have hu1_abs : |(uC (j + 1)).re| ≤ 5 * ((j + 1 : ℕ) : ℝ) * D.dStar := by
        have htri : |(uC (j + 1)).re| ≤
            |(uC (j + 1)).re + D.cCos j * (vC j).re| + |D.cCos j * (vC j).re| := by
          have hsub : (uC (j + 1)).re = ((uC (j + 1)).re + D.cCos j * (vC j).re) - D.cCos j * (vC j).re := by ring
          conv_lhs => rw [hsub]
          exact abs_sub _ _
        have hcv : |D.cCos j * (vC j).re| ≤ |(vC j).re| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc_le1
        push_cast
        linarith only [htri, hz_abs, hcv, hv_abs]
      have hv1_eq : vC (j + 1) = ((D.edgeLen (j + 1) - epsE (j + 1) * D.dStar - (uC (j + 1)).re : ℝ) : ℂ) := by
        have h := hedge_eqC (j + 1) hj1
        have hu1_real : uC (j + 1) = ((uC (j + 1)).re : ℂ) := Complex.ext rfl (by simpa using hu1_im)
        rw [hu1_real] at h
        push_cast at h ⊢
        linear_combination h
      have hv1_im : (vC (j + 1)).im = 0 := by rw [hv1_eq]; exact Complex.ofReal_im _
      have hv1_re : (vC (j + 1)).re = D.edgeLen (j + 1) - epsE (j + 1) * D.dStar - (uC (j + 1)).re := by
        rw [hv1_eq]; exact Complex.ofReal_re _
      have hv1_abs : |(vC (j + 1)).re| ≤ (5 * ((j + 1 : ℕ) : ℝ) + 4) * D.dStar := by
        rw [hv1_re]
        have h1 : |D.edgeLen (j + 1) - epsE (j + 1) * D.dStar - (uC (j + 1)).re| ≤
            |D.edgeLen (j + 1) - epsE (j + 1) * D.dStar| + |(uC (j + 1)).re| := abs_sub _ _
        have h2 : |D.edgeLen (j + 1) - epsE (j + 1) * D.dStar| ≤ 4 * D.dStar := by
          calc |D.edgeLen (j + 1) - epsE (j + 1) * D.dStar|
              ≤ |D.edgeLen (j + 1)| + |epsE (j + 1) * D.dStar| := abs_sub _ _
            _ = D.edgeLen (j + 1) + D.dStar := by
                rw [abs_of_pos (D.edgeLen_pos _), abs_mul, hepsE_abs _, one_mul, abs_of_pos hd_pos]
            _ ≤ 3 * D.dStar + D.dStar := add_le_add (D.edgeLen_le_three_dStar hj1) le_rfl
            _ = 4 * D.dStar := by ring
        linarith only [h1, h2, hu1_abs]
      exact ⟨hu1_im, hv1_im, hu1_abs, hv1_abs⟩
  let ur (j : ℕ) : ℝ := (uC j).re
  let vr (j : ℕ) : ℝ := (vC j).re
  let δ (j : ℕ) : ℝ := if 0 ≤ ur (j + 1) + D.cCos j * vr j then 1 else -1
  have hδ_le1 : ∀ j, δ j ≤ 1 := by intro j; dsimp only [δ]; split_ifs <;> norm_num
  have hcorner_err : ∀ j, j + 1 < 2 * D.k →
      |(vr j + ur (j + 1)) - δ j * D.dStar| ≤ 440 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar := by
    intro j hj1
    have hj0 : j < 2 * D.k := by omega
    rcases hreal_bnd j hj0 with ⟨_, hv_im, _, hv_abs⟩
    rcases hreal_bnd (j + 1) hj1 with ⟨hu1_im, _, _, _⟩
    have hv_10k : |vr j| ≤ 10 * (D.k : ℝ) * D.dStar := by
      have hj_le : 5 * (j : ℝ) + 4 ≤ 10 * (D.k : ℝ) := by
        have : 5 * j + 4 ≤ 10 * D.k := by omega
        exact_mod_cast this
      exact hv_abs.trans (mul_le_mul_of_nonneg_right hj_le hd_pos.le)
    have hceq := hcorner_eqC j hj1
    have hu1_real : uC (j + 1) = (ur (j + 1) : ℂ) := Complex.ext rfl (by simpa using hu1_im)
    have hv_real : vC j = (vr j : ℂ) := Complex.ext rfl (by simpa using hv_im)
    rw [hu1_real, hv_real] at hceq
    have hre_sq : (ur (j + 1) + D.cCos j * vr j) ^ 2 = D.dStar ^ 2 - D.sSin j ^ 2 * vr j ^ 2 := by
      have hL : ((ur (j + 1) : ℂ) + (D.cCos j : ℂ) * (vr j : ℂ)) ^ 2 =
          (((ur (j + 1) + D.cCos j * vr j) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hR : (D.dStar : ℂ) ^ 2 - (D.sSin j : ℂ) ^ 2 * (vr j : ℂ) ^ 2 =
          ((D.dStar ^ 2 - D.sSin j ^ 2 * vr j ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hL, hR] at hceq
      exact Complex.ofReal_injective hceq
    set R := Real.sqrt (D.dStar ^ 2 - D.sSin j ^ 2 * vr j ^ 2)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = D.dStar ^ 2 - D.sSin j ^ 2 * vr j ^ 2 :=
      Real.sq_sqrt (by rw [← hre_sq]; positivity)
    have hR_le : R ≤ D.dStar := by
      have h1 : R ^ 2 ≤ D.dStar ^ 2 := by
        linarith only [hR_sq, mul_nonneg (sq_nonneg (D.sSin j)) (sq_nonneg (vr j))]
      nlinarith only [h1, hR_nn, hd_pos]
    have hz_eq : ur (j + 1) + D.cCos j * vr j = δ j * R := by
      have hsq : (ur (j + 1) + D.cCos j * vr j) ^ 2 = R ^ 2 := by rw [hre_sq, hR_sq]
      dsimp only [δ]
      split_ifs with hnn
      · rw [one_mul]; nlinarith only [hsq, hnn, hR_nn]
      · push Not at hnn; rw [neg_one_mul]; nlinarith only [hsq, hnn, hR_nn]
    have hsplit : (vr j + ur (j + 1)) - δ j * D.dStar = (1 - D.cCos j) * vr j + δ j * (R - D.dStar) := by
      linarith only [hz_eq]
    have h1mc : 0 ≤ 1 - D.cCos j ∧ 1 - D.cCos j ≤ D.sSin j ^ 2 := by
      have hcpos := D.cCos_pos hj1
      have hc_le : D.cCos j ≤ 1 := by
        have : D.cCos j ^ 2 ≤ 1 := by linarith only [D.cCos_sq_add_sSin_sq j, sq_nonneg (D.sSin j)]
        nlinarith only [this, hcpos]
      refine ⟨by linarith, ?_⟩
      have hid : (1 - D.cCos j) * (1 + D.cCos j) = D.sSin j ^ 2 := by linarith only [D.cCos_sq_add_sSin_sq j]
      have hmul : (1 - D.cCos j) * 1 ≤ (1 - D.cCos j) * (1 + D.cCos j) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith only [hmul, hid]
    have hs_sq : D.sSin j ^ 2 ≤ 4 * D.eps ^ 2 := by
      have hs := D.sSin_abs_le hj1
      rw [← sq_abs (D.sSin j)]
      have hsq := sq_le_sq' (by linarith only [abs_nonneg (D.sSin j), he_pos]) hs
      linarith only [hsq]
    have h10k_nn : 0 ≤ 10 * (D.k : ℝ) * D.dStar :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D.k)) hd_pos.le
    have hterm1 : |(1 - D.cCos j) * vr j| ≤ 40 * (D.k : ℝ) * D.eps ^ 2 * D.dStar := by
      rw [abs_mul, abs_of_nonneg h1mc.1]
      calc (1 - D.cCos j) * |vr j|
          ≤ D.sSin j ^ 2 * (10 * (D.k : ℝ) * D.dStar) := mul_le_mul h1mc.2 hv_10k (abs_nonneg _) (sq_nonneg _)
        _ ≤ (4 * D.eps ^ 2) * (10 * (D.k : ℝ) * D.dStar) := mul_le_mul_of_nonneg_right hs_sq h10k_nn
        _ = 40 * (D.k : ℝ) * D.eps ^ 2 * D.dStar := by ring
    have hterm2 : |δ j * (R - D.dStar)| ≤ 400 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar := by
      have hδabs : |δ j| = 1 := by dsimp only [δ]; split_ifs <;> norm_num
      rw [abs_mul, hδabs, one_mul, abs_of_nonpos (by linarith only [hR_le])]
      have hgap : (D.dStar - R) * D.dStar ≤ D.sSin j ^ 2 * vr j ^ 2 := by
        have h1 : (D.dStar - R) * D.dStar ≤ (D.dStar - R) * (D.dStar + R) :=
          mul_le_mul_of_nonneg_left (by linarith only [hR_nn]) (by linarith only [hR_le])
        have hid : (D.dStar - R) * (D.dStar + R) = D.dStar ^ 2 - R ^ 2 := by ring
        linarith only [h1, hid, hR_sq]
      have hv_sq : vr j ^ 2 ≤ (10 * (D.k : ℝ) * D.dStar) ^ 2 := by
        rw [← sq_abs (vr j)]
        exact sq_le_sq' (by linarith only [abs_nonneg (vr j), h10k_nn]) hv_10k
      have hmul : (D.dStar - R) * D.dStar ≤ (400 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar) * D.dStar := by
        calc (D.dStar - R) * D.dStar
            ≤ D.sSin j ^ 2 * vr j ^ 2 := hgap
          _ ≤ (4 * D.eps ^ 2) * (10 * (D.k : ℝ) * D.dStar) ^ 2 :=
              mul_le_mul hs_sq hv_sq (sq_nonneg _) (by positivity)
          _ = (400 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar) * D.dStar := by ring
      have := le_of_mul_le_mul_right hmul hd_pos
      linarith only [this]
    have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
    have hk_le_sq : (D.k : ℝ) ≤ (D.k : ℝ) ^ 2 := by nlinarith only [hk1]
    have h40 : 40 * (D.k : ℝ) * D.eps ^ 2 * D.dStar ≤ 40 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar := by
      have := mul_le_mul_of_nonneg_right hk_le_sq (mul_nonneg (sq_nonneg D.eps) hd_pos.le)
      linarith only [this]
    rw [hsplit]
    calc |(1 - D.cCos j) * vr j + δ j * (R - D.dStar)|
        ≤ |(1 - D.cCos j) * vr j| + |δ j * (R - D.dStar)| := abs_add_le _ _
      _ ≤ 40 * (D.k : ℝ) * D.eps ^ 2 * D.dStar + 400 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar :=
          add_le_add hterm1 hterm2
      _ ≤ 440 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar := by linarith only [h40]
  have hedge_re : ∀ j < 2 * D.k, ur j + vr j = D.edgeLen j - epsE j * D.dStar := by
    intro j hj
    have h := congrArg Complex.re (hedge_eqC j hj)
    simp only [Complex.add_re, Complex.ofReal_re] at h
    dsimp only [ur, vr]
    linarith only [h]
  have htele : ∑ j ∈ Finset.range (2 * D.k), (ur j + vr j) =
      ∑ j ∈ Finset.range (2 * D.k - 1), (vr j + ur (j + 1)) := by
    have hk := D.hk
    have hsplit_u : ∑ j ∈ Finset.range (2 * D.k), ur j =
        ur 0 + ∑ j ∈ Finset.range (2 * D.k - 1), ur (j + 1) := by
      have h2k : 2 * D.k = (2 * D.k - 1) + 1 := by omega
      conv_lhs => rw [h2k, Finset.sum_range_succ']
      ring
    have hsplit_v : ∑ j ∈ Finset.range (2 * D.k), vr j =
        (∑ j ∈ Finset.range (2 * D.k - 1), vr j) + vr (2 * D.k - 1) := by
      have h2k : 2 * D.k = (2 * D.k - 1) + 1 := by omega
      conv_lhs => rw [h2k, Finset.sum_range_succ]
    have hu0 : ur 0 = 0 := by dsimp only [ur]; rw [huC_zero]; rfl
    have hvl : vr (2 * D.k - 1) = 0 := by dsimp only [vr]; rw [hvC_last]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsplit_u, hsplit_v, hu0, hvl]
    ring
  have hLHS_eq : ∑ j ∈ Finset.range (2 * D.k), (ur j + vr j) =
      D.L_U - (∑ j ∈ Finset.range (2 * D.k), epsE j) * D.dStar := by
    have h1 : ∑ j ∈ Finset.range (2 * D.k), (ur j + vr j) =
        ∑ j ∈ Finset.range (2 * D.k), (D.edgeLen j - epsE j * D.dStar) :=
      Finset.sum_congr rfl fun j hj => hedge_re j (Finset.mem_range.mp hj)
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hRHS_ub : ∑ j ∈ Finset.range (2 * D.k - 1), ((vr j + ur (j + 1)) - δ j * D.dStar) < D.dStar := by
    have h1 : ∑ j ∈ Finset.range (2 * D.k - 1), ((vr j + ur (j + 1)) - δ j * D.dStar) ≤
        ∑ j ∈ Finset.range (2 * D.k - 1), (440 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar) :=
      Finset.sum_le_sum fun j hj =>
        (le_abs_self _).trans (hcorner_err j (by have := Finset.mem_range.mp hj; omega))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2k_le : ((2 * D.k - 1 : ℕ) : ℝ) ≤ 2 * (D.k : ℝ) := by
      have : 2 * D.k - 1 ≤ 2 * D.k := by omega
      exact_mod_cast this
    have h2 : ((2 * D.k - 1 : ℕ) : ℝ) * (440 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar) ≤
        880 * (D.k : ℝ) ^ 3 * D.eps ^ 2 * D.dStar := by
      have := mul_le_mul_of_nonneg_right h2k_le (by positivity : 0 ≤ 440 * (D.k : ℝ) ^ 2 * D.eps ^ 2 * D.dStar)
      linarith only [this]
    have hcoeff_lt : 880 * (D.k : ℝ) ^ 3 * D.eps ^ 2 < 1 := by
      have heps_sq : D.eps ^ 2 ≤ (1 / (1000 * ((D.k : ℝ) + 1) ^ 2)) ^ 2 :=
        sq_le_sq' (by linarith only [he_pos, show (0 : ℝ) < 1 / (1000 * ((D.k : ℝ) + 1) ^ 2) by positivity])
          D.eps_le_small
      have hk_pos : (0 : ℝ) < D.k := Nat.cast_pos.mpr D.hk
      have hk_cube : (D.k : ℝ) ^ 3 ≤ ((D.k : ℝ) + 1) ^ 4 := by
        have h1 : (D.k : ℝ) ≤ (D.k : ℝ) + 1 := by linarith
        have h2 : (D.k : ℝ) ^ 3 ≤ ((D.k : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hk_pos.le h1 3
        have h3 : ((D.k : ℝ) + 1) ^ 3 * 1 ≤ ((D.k : ℝ) + 1) ^ 3 * ((D.k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h4 : ((D.k : ℝ) + 1) ^ 3 * ((D.k : ℝ) + 1) = ((D.k : ℝ) + 1) ^ 4 := by ring
        linarith only [h2, h3, h4]
      calc 880 * (D.k : ℝ) ^ 3 * D.eps ^ 2
          ≤ 880 * ((D.k : ℝ) + 1) ^ 4 * (1 / (1000 * ((D.k : ℝ) + 1) ^ 2)) ^ 2 :=
            mul_le_mul (by linarith only [hk_cube]) heps_sq (sq_nonneg _) (by positivity)
        _ = 880 / 1000000 := by
            have hne : ((D.k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]; ring
        _ < 1 := by norm_num
    have hmul := mul_lt_mul_of_pos_right hcoeff_lt hd_pos
    linarith only [h1, h2, hmul]
  have hLHS_lb : 4 * D.dStar ≤
      ∑ j ∈ Finset.range (2 * D.k - 1), ((vr j + ur (j + 1)) - δ j * D.dStar) := by
    have hsum_eq : ∑ j ∈ Finset.range (2 * D.k - 1), ((vr j + ur (j + 1)) - δ j * D.dStar) =
        (D.L_U - (D.m : ℝ) * D.dStar) +
        (∑ j ∈ Finset.range (2 * D.k), (1 - epsE j)) * D.dStar +
        (∑ j ∈ Finset.range (2 * D.k - 1), (1 - δ j)) * D.dStar := by
      rw [Finset.sum_sub_distrib, ← htele, hLHS_eq, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hm_eq : (D.m : ℝ) = ((2 * D.k : ℕ) : ℝ) + ((2 * D.k - 1 : ℕ) : ℝ) := by
        have hk := D.hk
        have : D.m = 2 * D.k + (2 * D.k - 1) := by dsimp only [m]; omega
        exact_mod_cast this
      rw [hm_eq]; ring
    rw [hsum_eq]
    have hLU_ge : 0 ≤ D.L_U - (D.m : ℝ) * D.dStar := by
      have hm_pos : (0 : ℝ) < D.m := Nat.cast_pos.mpr (by have := D.m_ge_three; omega)
      have := (le_div_iff₀ hm_pos).mp D.dStar_bounds.2
      linarith only [this]
    have hδ_ge : 0 ≤ ∑ j ∈ Finset.range (2 * D.k - 1), (1 - δ j) :=
      Finset.sum_nonneg fun j _ => by linarith only [hδ_le1 j]
    have heps_ge : 4 ≤ ∑ j ∈ Finset.range (2 * D.k), (1 - epsE j) := by
      rcases hη_exists_false with ⟨r₀, hr₀⟩
      let j₁ := D.k - 1 - r₀.val
      let j₂ := D.k + r₀.val
      have hj₁_mem : j₁ ∈ Finset.range (2 * D.k) := Finset.mem_range.mpr (by have := r₀.isLt; omega)
      have hj₂_mem : j₂ ∈ Finset.range (2 * D.k) := Finset.mem_range.mpr (by have := r₀.isLt; omega)
      have hj_ne : j₁ ≠ j₂ := by dsimp only [j₁, j₂]; have := r₀.isLt; omega
      have he₁ : epsE j₁ = -1 := by
        have hlt1 : j₁ < 2 * D.k := by have := r₀.isLt; omega
        have hltk : j₁ < D.k := by have := r₀.isLt; omega
        dsimp only [epsE]; rw [dif_pos hlt1]
        have hidx : D.edgeRadIdx j₁ hlt1 = r₀ := by
          ext; dsimp only [edgeRadIdx, j₁]; rw [dif_pos hltk]; dsimp; have := r₀.isLt; omega
        rw [hidx, hr₀]; rfl
      have he₂ : epsE j₂ = -1 := by
        have hlt2 : j₂ < 2 * D.k := by have := r₀.isLt; omega
        have hge : ¬ j₂ < D.k := by dsimp only [j₂]; omega
        dsimp only [epsE]; rw [dif_pos hlt2]
        have hidx : D.edgeRadIdx j₂ hlt2 = r₀ := by
          ext; dsimp only [edgeRadIdx, j₂]; rw [dif_neg hge]; dsimp; omega
        rw [hidx, hr₀]; rfl
      have hpair_sub : ({j₁, j₂} : Finset ℕ) ⊆ Finset.range (2 * D.k) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hj₁_mem
        · rw [Finset.mem_singleton.mp hx']; exact hj₂_mem
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => 1 - epsE j) hpair_sub
        (fun j _ _ => by linarith only [hepsE_le_one j])
      rw [Finset.sum_pair hj_ne, he₁, he₂] at hsum_pair
      linarith only [hsum_pair]
    have hmul1 : 4 * D.dStar ≤ (∑ j ∈ Finset.range (2 * D.k), (1 - epsE j)) * D.dStar :=
      mul_le_mul_of_nonneg_right heps_ge hd_pos.le
    have hmul2 : 0 ≤ (∑ j ∈ Finset.range (2 * D.k - 1), (1 - δ j)) * D.dStar :=
      mul_nonneg hδ_ge hd_pos.le
    linarith only [hLU_ge, hmul1, hmul2]
  linarith only [hLHS_lb, hRHS_ub, hd_pos]

lemma poly_degree_lower_bound
    (hInd : SqIndep (fun i : Fin D.k => D.A ^ 2 + (D.t i) ^ 2))
    (p : Polynomial ℚ) (hp_ne : p ≠ 0) (hp_eval : Polynomial.aeval (D.sidePt D.dStar).1 p = 0) :
    2 ^ (D.k - 1) ≤ p.natDegree := by
  by_contra hlt
  push Not at hlt
  rcases D.poly_double_for_dStar hp_ne hp_eval with ⟨q, hq_ne, hq_eval, hq_deg⟩
  have hq_lt : q.natDegree < 2 ^ D.k := by
    have hpow : 2 ^ D.k = 2 * 2 ^ (D.k - 1) := by
      have := D.hk
      conv_lhs => rw [show D.k = (D.k - 1) + 1 by omega, pow_succ]
      ring
    omega
  rcases D.exists_dStar_fixing_hom hInd hq_ne hq_eval hq_lt with
    ⟨φ, η, hη_false, hφ_dStar, hφ_edgeLen⟩
  exact D.telescoping_sign_contradiction φ η hη_false hφ_dStar hφ_edgeLen

end PolyData

end PolygonAndBoundary

section GrowthBound

lemma sq_lt_two_pow {m : ℕ} (hm : 5 ≤ m) : m ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 2 < 2 * m ^ 2 := by nlinarith
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

lemma exists_pow_two_gt_mul_pow (B d : ℕ) : ∃ k ≥ 1, B * (k + 1) ^ d < 2 ^ (k - 1) := by
  let r : ℕ := B + d + 5
  let k : ℕ := 2 ^ r
  have hr5 : 5 ≤ r := by dsimp only [r]; omega
  have hk_ge : 1 ≤ k := Nat.one_le_pow r 2 (by omega)
  refine ⟨k, hk_ge, ?_⟩
  have hB : B < 2 ^ B := Nat.lt_two_pow_self
  have hk1 : k + 1 ≤ 2 ^ (r + 1) := by
    have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    dsimp only [k]; omega
  have hpow_le : (k + 1) ^ d ≤ 2 ^ (d * (r + 1)) := by
    calc (k + 1) ^ d ≤ (2 ^ (r + 1)) ^ d := Nat.pow_le_pow_left hk1 d
      _ = 2 ^ ((r + 1) * d) := (pow_mul 2 (r + 1) d).symm
      _ = 2 ^ (d * (r + 1)) := by rw [mul_comm]
  have hmul_lt : B * (k + 1) ^ d < 2 ^ (B + d * (r + 1)) := by
    calc B * (k + 1) ^ d
        ≤ B * 2 ^ (d * (r + 1)) := Nat.mul_le_mul_left B hpow_le
      _ < 2 ^ B * 2 ^ (d * (r + 1)) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
      _ = 2 ^ (B + d * (r + 1)) := (pow_add 2 B (d * (r + 1))).symm
  have hexp_le : B + d * (r + 1) ≤ k - 1 := by
    have hr2 : r ^ 2 < 2 ^ r := sq_lt_two_pow hr5
    have hlin : B + d * (r + 1) + 1 ≤ r ^ 2 := by
      have hB' : B + 5 ≤ r := by dsimp only [r]; omega
      have hd' : d + 5 ≤ r := by dsimp only [r]; omega
      have hmul : (d + 5) * (r + 1) ≤ r * (r + 1) := Nat.mul_le_mul_right (r + 1) hd'
      have h1 : (d + 5) * (r + 1) = d * (r + 1) + 5 * r + 5 := by ring
      have h2 : r * (r + 1) = r ^ 2 + r := by ring
      linarith only [hB', hmul, h1, h2]
    dsimp only [k]
    omega
  exact lt_of_lt_of_le hmul_lt (Nat.pow_le_pow_right (by omega) hexp_le)

lemma poly_nat_eval_mono (T : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    T.eval a ≤ T.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

lemma poly_nat_eval_le (T : Polynomial ℕ) :
    ∃ B : ℕ, ∀ x : ℕ, T.eval x ≤ B * (x + 1) ^ T.natDegree := by
  let M : ℕ := (Finset.range (T.natDegree + 1)).sup (fun i => T.coeff i)
  refine ⟨(T.natDegree + 1) * M, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hle : ∑ i ∈ Finset.range (T.natDegree + 1), T.coeff i * x ^ i ≤
      ∑ _i ∈ Finset.range (T.natDegree + 1), (M * (x + 1) ^ T.natDegree) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi_le : i ≤ T.natDegree := by have := Finset.mem_range.mp hi; omega
    have hcoeff : T.coeff i ≤ M := Finset.le_sup (f := fun i => T.coeff i) hi
    have hpow : x ^ i ≤ (x + 1) ^ T.natDegree :=
      (Nat.pow_le_pow_left (Nat.le_succ x) i).trans (Nat.pow_le_pow_right (by omega) hi_le)
    exact Nat.mul_le_mul hcoeff hpow
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← mul_assoc] at hle
  exact hle

lemma exists_k_exp_gt_poly (C : ℕ) (T : Polynomial ℕ) :
    ∃ k ≥ 1, 1000 * (k + 1) ^ 2 + C * T.eval (1000 * (k + 1) ^ 2) < 2 ^ (k - 1) := by
  rcases poly_nat_eval_le T with ⟨B, hB⟩
  let d := T.natDegree
  let B' := 1000 + C * B * 1001 ^ d
  let d' := 2 * d + 2
  rcases exists_pow_two_gt_mul_pow B' d' with ⟨k, hk, hgt⟩
  refine ⟨k, hk, lt_of_le_of_lt ?_ hgt⟩
  have h1 : 1000 * (k + 1) ^ 2 + 1 ≤ 1001 * (k + 1) ^ 2 := by
    have : 1 ≤ (k + 1) ^ 2 := by nlinarith
    omega
  have h2 : (1000 * (k + 1) ^ 2 + 1) ^ d ≤ 1001 ^ d * (k + 1) ^ (2 * d) := by
    calc (1000 * (k + 1) ^ 2 + 1) ^ d
        ≤ (1001 * (k + 1) ^ 2) ^ d := Nat.pow_le_pow_left h1 d
      _ = 1001 ^ d * ((k + 1) ^ 2) ^ d := mul_pow _ _ _
      _ = 1001 ^ d * (k + 1) ^ (2 * d) := by rw [← pow_mul]
  have h3 : T.eval (1000 * (k + 1) ^ 2) ≤ B * 1001 ^ d * (k + 1) ^ (2 * d) := by
    have := (hB (1000 * (k + 1) ^ 2)).trans (Nat.mul_le_mul_left B h2)
    linarith [mul_assoc B (1001 ^ d) ((k + 1) ^ (2 * d))]
  have h4 : (k + 1) ^ 2 ≤ (k + 1) ^ d' := Nat.pow_le_pow_right (by omega) (by dsimp only [d']; omega)
  have h5 : (k + 1) ^ (2 * d) ≤ (k + 1) ^ d' := Nat.pow_le_pow_right (by omega) (by dsimp only [d']; omega)
  calc 1000 * (k + 1) ^ 2 + C * T.eval (1000 * (k + 1) ^ 2)
      ≤ 1000 * (k + 1) ^ d' + C * (B * 1001 ^ d * (k + 1) ^ (2 * d)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 1000 h4) (Nat.mul_le_mul_left C h3)
    _ ≤ 1000 * (k + 1) ^ d' + C * (B * 1001 ^ d * (k + 1) ^ d') :=
        Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ h5)) _
    _ = B' * (k + 1) ^ d' := by dsimp only [B']; ring

end GrowthBound

end Mo512085Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512085.main) := by
  rintro ⟨solve, ⟨hcomp⟩, hspec⟩
  rcases Mo512085Proof.tm2_output_length_bound hcomp with ⟨C, hlen⟩
  rcases Mo512085Proof.exists_k_exp_gt_poly C hcomp.time with ⟨k, hk, hgap⟩
  rcases Mo512085Proof.exists_strictMono_sqIndep k with ⟨t, ht_mono, ht_bnd, ht_ind⟩
  let D : Mo512085Proof.PolyData := ⟨k, hk, t, ht_mono, ht_bnd⟩
  rcases hspec D.toInput D.n_ge_two D.interior_nonempty with ⟨P, r, _, hrep, hfeas, hopt⟩
  have hr_ge : D.dStar ^ 2 ≤ r := hopt D.PStar (D.dStar ^ 2) D.feasible_PStar
  have hfeas_d : Feasible D.toInput P (D.dStar ^ 2) :=
    ⟨hfeas.1, fun i j hij => hr_ge.trans (hfeas.2 i j hij)⟩
  rcases D.optimal_contains_sidePt_dStar P hfeas_d with ⟨i, hi⟩
  rcases hrep i with ⟨c, hget, hrep1, _⟩
  rw [hi] at hrep1
  rcases Mo512085Proof.represents_exists_poly hrep1 with ⟨p, hp_ne, hp_eval, hp_deg⟩
  have hdeg_lb : 2 ^ (k - 1) ≤ p.natDegree := D.poly_degree_lower_bound ht_ind p hp_ne hp_eval
  have hroot_le : (encodeRoot c.1).length ≤ (encodePlacement (solve D.toInput)).length :=
    Mo512085Proof.encodePlacement_length_ge_of_getElem? hget
  have hout_le : (encodePlacement (solve D.toInput)).length ≤
      (encodeInput D.toInput).length + C * hcomp.time.eval (encodeInput D.toInput).length :=
    hlen D.toInput
  have hin_le : (encodeInput D.toInput).length ≤ 1000 * (k + 1) ^ 2 := D.encodeInput_toInput_le
  have htime_le : hcomp.time.eval (encodeInput D.toInput).length ≤
      hcomp.time.eval (1000 * (k + 1) ^ 2) :=
    Mo512085Proof.poly_nat_eval_mono hcomp.time hin_le
  have hmul_le : C * hcomp.time.eval (encodeInput D.toInput).length ≤
      C * hcomp.time.eval (1000 * (k + 1) ^ 2) :=
    Nat.mul_le_mul_left C htime_le
  omega


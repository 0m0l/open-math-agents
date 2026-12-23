import FormalConjectures.GreensOpenProblems.«16»

/-! Encode the first three moments of a finite-field parameter in carry-free base 6p.
Cubic interpolation rules out collisions supported on at most four field elements.
The five- and six-point obstructions can be avoided on independent parameter sets,
because translation preserves moment identities and a translate has a large intersection. -/

namespace OMA.R_Green16_zhao_question_R2

open Finset Filter Topology Real Polynomial

/-- Dense parameter sets excluding equal moment triples on exactly 5 distinct points. -/
def H1 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ A : Finset (ZMod p),
      (p : ℝ) ^ (1 - e p) ≤ A.card ∧
      ∀ v : Fin 6 → ZMod p, (∀ i, v i ∈ A) → (univ.image v).card = 5 →
        ¬ (∀ P : (ZMod p)[X], P.natDegree ≤ 3 →
          P.eval (v 0) + 2 * P.eval (v 1) + 3 * P.eval (v 2) =
          P.eval (v 3) + 2 * P.eval (v 4) + 3 * P.eval (v 5))

/-- Dense parameter sets excluding equal moment triples on exactly 6 distinct points. -/
def H2 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ A : Finset (ZMod p),
      (p : ℝ) ^ (1 - e p) ≤ A.card ∧
      ∀ v : Fin 6 → ZMod p, (∀ i, v i ∈ A) → (univ.image v).card = 6 →
        ¬ (∀ P : (ZMod p)[X], P.natDegree ≤ 3 →
          P.eval (v 0) + 2 * P.eval (v 1) + 3 * P.eval (v 2) =
          P.eval (v 3) + 2 * P.eval (v 4) + 3 * P.eval (v 5))

/-- On four or fewer support points, cubic polynomials distinguish each coefficient total. -/
lemma small_support {p : ℕ} [Fact p.Prime] (hp : 6 < p) (v : Fin 6 → ZMod p)
    (hs : (univ.image v).card ≤ 4)
    (hm : ∀ P : (ZMod p)[X], P.natDegree ≤ 3 →
      P.eval (v 0) + 2 * P.eval (v 1) + 3 * P.eval (v 2) =
      P.eval (v 3) + 2 * P.eval (v 4) + 3 * P.eval (v 5)) (a : ZMod p) :
    (if v 0 = a then 1 else 0 : ℕ) + (if v 1 = a then 2 else 0) +
      (if v 2 = a then 3 else 0) = (if v 3 = a then 1 else 0) +
      (if v 4 = a then 2 else 0) + (if v 5 = a then 3 else 0) := by
  classical
  let S := univ.image v
  have hv (i) : v i ∈ S := mem_image_of_mem _ (mem_univ i)
  by_cases ha : a ∈ S
  · let Q : (ZMod p)[X] := ∏ u ∈ S.erase a, (X - C u)
    have hdeg : Q.natDegree ≤ 3 := by
      apply (Polynomial.natDegree_prod_le _ _).trans
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem ha]
      change S.card ≤ 4 at hs
      omega
    have haQ : Q.eval a ≠ 0 := by
      dsimp [Q]
      rw [eval_prod]
      apply prod_ne_zero_iff.mpr
      intro u hu
      simpa using (sub_ne_zero.mpr (ne_of_mem_erase hu).symm : a - u ≠ 0)
    have hQ (i : Fin 6) : Q.eval (v i) = if v i = a then Q.eval a else 0 := by
      split_ifs with h
      · rw [h]
      · dsimp [Q]
        rw [eval_prod]
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨h, hv i⟩) (by simp)
    have h := hm Q hdeg
    simp only [hQ] at h
    generalize hL : ((if v 0 = a then 1 else 0 : ℕ) + _ + _) = L
    generalize hR : ((if v 3 = a then 1 else 0 : ℕ) + _ + _) = R
    have hL6 : L ≤ 6 := by subst L; split_ifs <;> decide
    have hR6 : R ≤ 6 := by subst R; split_ifs <;> decide
    apply (ZMod.natCast_eq_natCast_iff L R p).mp _ |>.eq_of_lt_of_lt (by omega) (by omega)
    apply mul_right_cancel₀ haQ
    subst L R
    push_cast
    split_ifs at h ⊢ <;> linear_combination h
  · have hn (i : Fin 6) : v i ≠ a := fun h => ha (h ▸ hv i)
    simp [hn]

lemma low_digit {b x y u v : ℕ} (hx : x < b) (hy : y < b)
    (h : x + b*u = y + b*v) : x = y ∧ u = v := by
  have hh := congrArg (fun t => t % b) h
  have hxy : x = y := by simpa [Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hh
  subst y
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel h)⟩

/-- A natural-number encoding with enough room for all three weighted digit sums. -/
lemma cubic_code {p : ℕ} [Fact p.Prime] :
    ∃ E : ZMod p → ℕ, Function.Injective E ∧
      (∀ a, 1 ≤ E a ∧ E a ≤ (6*p)^3) ∧ ∀ v : Fin 6 → ZMod p,
      E (v 0) + 2 * E (v 1) + 3 * E (v 2) = E (v 3) + 2 * E (v 4) + 3 * E (v 5) →
      ∀ P : (ZMod p)[X], P.natDegree ≤ 3 →
      P.eval (v 0) + 2 * P.eval (v 1) + 3 * P.eval (v 2) =
      P.eval (v 3) + 2 * P.eval (v 4) + 3 * P.eval (v 5) := by
  let b := 6*p
  let E (x : ZMod p) := 1 + x.val + b * ((x^2).val + b * (x^3).val)
  have hb (x : ZMod p) : x.val < b := by dsimp [b]; have := x.val_lt; omega
  refine ⟨E, ?_, ?_, ?_⟩
  · intro a c hac
    apply ZMod.val_injective p
    apply (low_digit (hb a) (hb c) (u := (a^2).val + b*(a^3).val)
      (v := (c^2).val + b*(c^3).val) ?_).1
    dsimp [E] at hac
    omega
  · intro a
    change 1 ≤ 1 + a.val + b * _ ∧ 1 + a.val + b * ((a^2).val + b * (a^3).val) ≤ b^3
    refine ⟨by omega, ?_⟩
    have h₁ := hb a
    have h₂ := hb (a^2)
    have h₃ := hb (a^3)
    have hbc := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h₃)
    have hmid : (a ^ 2).val + b * (a ^ 3).val + 1 ≤ b*b := by nlinarith only [h₂,hbc]
    have hh := Nat.mul_le_mul_left b hmid
    nlinarith only [h₁, hh]
  · intro v he
    let row (i j k : Fin 6) (f : ZMod p → ℕ) := f (v i) + 2*f (v j) + 3*f (v k)
    let d (j : ℕ) (x : ZMod p) := (x^j).val
    have hr (i j k : Fin 6) (n : ℕ) : row i j k (d n) < b := by
      have h₁ := ((v i)^n).val_lt
      have h₂ := ((v j)^n).val_lt
      have h₃ := ((v k)^n).val_lt
      dsimp [row, d, b]
      omega
    have hbase :
        row 0 1 2 (d 1) + b*(row 0 1 2 (d 2) + b*row 0 1 2 (d 3)) =
        row 3 4 5 (d 1) + b*(row 3 4 5 (d 2) + b*row 3 4 5 (d 3)) := by
      dsimp [E] at he
      simp only [row,d,pow_one]
      nlinarith only [he]
    obtain ⟨h₁, ht⟩ := low_digit (hr 0 1 2 1) (hr 3 4 5 1) hbase
    obtain ⟨h₂, h₃⟩ := low_digit (hr 0 1 2 2) (hr 3 4 5 2) ht
    have lift (j : ℕ) (h : row 0 1 2 (d j) = row 3 4 5 (d j)) :
        v 0 ^ j + 2 * v 1 ^ j + 3 * v 2 ^ j = v 3 ^ j + 2 * v 4 ^ j + 3 * v 5 ^ j := by
      simpa [row,d] using congrArg (fun n : ℕ => (n : ZMod p)) h
    intro P hP
    simp only [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hP (by decide : 3 < 4)),
      Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, mul_one]
    have h₁' := lift 1 h₁
    simp only [pow_one] at h₁'
    linear_combination P.coeff 1 * h₁' + P.coeff 2 * lift 2 h₂ + P.coeff 3 * lift 3 h₃

/-- The difference map on A × B has a fiber at least as large as its mean. -/
lemma aligned_sets {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)) :
    ∃ t : ZMod p, ∃ S : Finset (ZMod p),
      (∀ a ∈ S, a ∈ A ∧ a - t ∈ B) ∧
      (A.card : ℝ) * B.card ≤ S.card * (p : ℝ) := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let f (z : ZMod p × ZMod p) := z.1 - z.2
  let mean : ℝ := (A.card : ℝ) * B.card / p
  have hw : (univ : Finset (ZMod p)).card • mean ≤ ∑ _z ∈ A ×ˢ B, (1 : ℝ) := by
    simp [mean, nsmul_eq_mul, ZMod.card]
    field_simp
    exact le_rfl
  obtain ⟨t, _, h⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := f) (fun _ _ => mem_univ _) univ_nonempty hw
  let F := (A ×ˢ B).filter (fun z => f z = t)
  let S := F.image Prod.fst
  have hcard : S.card = F.card := by
    apply card_image_of_injOn
    rintro ⟨x,y⟩ hu ⟨x',y'⟩ hv he
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    change x - y = t at h₁
    change x' - y' = t at h₂
    change x = x' at he
    subst x'
    exact Prod.ext rfl (sub_right_inj.mp (h₁.trans h₂.symm))
  refine ⟨t, S, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨u,w⟩, huv, rfl⟩ := mem_image.mp hx
    obtain ⟨hab, hd⟩ := mem_filter.mp huv
    have hz := mem_product.mp hab
    change u - w = t at hd
    simpa [← hd] using hz
  · rw [hcard]
    apply (div_le_iff₀ hp).mp
    simpa [mean, F] using h

/-- Bertrand's postulate supplies a field at every interval size. -/
lemma prime_scale :
    ∃ q : ℕ → ℕ, (∀ n, (q n).Prime) ∧ Tendsto q atTop atTop ∧
      ∀ᶠ n in atTop, (6*q n)^3 ≤ n ∧ n ≤ (12*q n)^3 := by
  let m (n : ℕ) := max 1 (Nat.nthRoot 3 n / 12)
  have hx (n : ℕ) := Nat.exists_prime_lt_and_le_two_mul (m n) (by dsimp [m]; omega)
  choose q hq hlow hhigh using hx
  refine ⟨q, hq, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop ((12*k)^3)] with n hn
    have hroot := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hn
    have h := hlow n
    dsimp [m] at h
    omega
  · filter_upwards [eventually_ge_atTop (12^3)] with n hn
    have hroot := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hn
    have hl := hlow n
    have hh := hhigh n
    dsimp [m] at hl hh
    constructor
    · exact (Nat.pow_le_pow_left (by omega : 6 * q n ≤ Nat.nthRoot 3 n) 3).trans
        (Nat.pow_nthRoot_le (Or.inl (by decide)))
    · exact (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) n).le.trans
        (Nat.pow_le_pow_left (by omega : Nat.nthRoot 3 n + 1 ≤ 12 * q n) 3)

/-- Transfer a near-linear parameter count at cubic scale to the target's single o(1). -/
lemma asymptotic_transfer (q : ℕ → ℕ) (hq : ∀ n, (q n).Prime)
    (hs : ∀ᶠ n in atTop, (6*q n)^3 ≤ n ∧ n ≤ (12*q n)^3)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ^ (1 - e n) ≤ Green16.g n) :
    type_of% @Green16.zhao_question := by
  let r (n : ℕ) := log (q n : ℝ) / log (n : ℝ)
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr := (tendsto_const_nhds (x := log 12)).div_atTop hlog
  have bounds : ∀ᶠ n : ℕ in atTop,
      (1/3 : ℝ) - log 12 / log (n : ℝ) ≤ r n ∧ r n ≤ 1/3 := by
    filter_upwards [hs, eventually_ge_atTop 2] with n hn hn2
    have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have lp : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have qp : 0 < (q n : ℝ) := by exact_mod_cast (hq n).pos
    have qle : q n ^ 3 ≤ n := (Nat.pow_le_pow_left (by omega : q n ≤ 6*q n) 3).trans hn.1
    have h₁ := log_le_log (pow_pos qp 3) (by exact_mod_cast qle : (q n : ℝ)^3 ≤ n)
    have h₂ := log_le_log np (by exact_mod_cast hn.2 : (n : ℝ) ≤ (12 * (q n : ℝ))^3)
    rw [log_pow] at h₁ h₂
    rw [log_mul (by norm_num) qp.ne'] at h₂
    dsimp [r]
    constructor
    · apply (le_div_iff₀ lp).mpr
      rw [sub_mul, div_mul_cancel₀ _ lp.ne']
      norm_num at h₂ ⊢
      linarith
    · apply (div_le_iff₀ lp).mpr
      norm_num at h₁ ⊢
      linarith
  have hr : Tendsto r atTop (𝓝 (1/3 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
      (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
    simpa using (tendsto_const_nhds (x := (1/3 : ℝ))).sub herr
  refine ⟨fun n => 1/3 - r n * (1-e n), ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1/3 : ℝ))).sub
      (hr.mul ((tendsto_const_nhds (x := (1:ℝ))).sub he))
  · filter_upwards [hg, eventually_ge_atTop 2] with n hn hn2
    have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have lp : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have qp : 0 < (q n : ℝ) := by exact_mod_cast (hq n).pos
    apply le_trans _ hn
    rw [rpow_def_of_pos np, rpow_def_of_pos qp]
    apply le_of_eq
    congr 1
    dsimp [r]
    field_simp
    ring

/-- Combine independently constructed five- and six-point avoidance sets. -/
lemma finite_model {p : ℕ} [Fact p.Prime] (hp : 6 < p) (A B : Finset (ZMod p))
    (hA : ∀ v : Fin 6 → ZMod p, (∀ i, v i ∈ A) → (univ.image v).card = 5 →
      ¬ (∀ P : (ZMod p)[X], P.natDegree ≤ 3 →
        P.eval (v 0) + 2*P.eval (v 1) + 3*P.eval (v 2) =
        P.eval (v 3) + 2*P.eval (v 4) + 3*P.eval (v 5)))
    (hB : ∀ v : Fin 6 → ZMod p, (∀ i, v i ∈ B) → (univ.image v).card = 6 →
      ¬ (∀ P : (ZMod p)[X], P.natDegree ≤ 3 →
        P.eval (v 0) + 2*P.eval (v 1) + 3*P.eval (v 2) =
        P.eval (v 3) + 2*P.eval (v 4) + 3*P.eval (v 5)))
    {n : ℕ} (hn : (6*p)^3 ≤ n) :
    (A.card : ℝ) * B.card ≤ (Green16.g n : ℝ)*p := by
  classical
  obtain ⟨E, hinj, hE, hcurve⟩ := cubic_code (p := p)
  obtain ⟨t, S, hS, hsize⟩ := aligned_sets A B
  have hfree : Green16.ZhaoSolutionFree (S.image E) := by
    intro x hx y hy z hz x' hx' y' hy' z' hz' he a
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hz
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx'
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy'
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hz'
    let v : Fin 6 → ZMod p := ![x,y,z,x',y',z']
    have hv (i : Fin 6) : v i ∈ S := by fin_cases i <;> assumption
    have hm := hcurve v he
    have hc : (univ.image v).card ≤ 6 := (card_image_le).trans (by simp)
    have h₅ : (univ.image v).card ≠ 5 := fun h => hA v (fun i => (hS _ (hv i)).1) h hm
    have h₆ : (univ.image v).card ≠ 6 := by
      intro h
      apply hB (fun i => v i - t) (fun i => (hS _ (hv i)).2)
      · have hi : Function.Injective (fun s : ZMod p => s - t) := sub_left_injective
        rw [← Function.comp_def (fun s : ZMod p => s - t) v, ← image_image,
          card_image_of_injective _ hi]
        exact h
      · intro P hP
        have hd : (P.comp (X - C t)).natDegree ≤ 3 := Polynomial.natDegree_comp_le.trans
          (by simpa [natDegree_X_sub_C] using hP)
        simpa only [eval_comp, eval_sub, eval_X, eval_C] using hm (P.comp (X - C t)) hd
    by_cases ha : ∃ u, E u = a
    · obtain ⟨u,rfl⟩ := ha
      have h := small_support hp v (by omega) hm u
      have indicator (b : ZMod p) (k : ℕ) :
          (if E b = E u then k else 0) = (if b = u then k else 0) := by
        by_cases hh : b = u <;> simp [hh, hinj.eq_iff]
      simp only [indicator]
      exact h
    · push Not at ha
      simp [ha]
  have hI : S.image E ⊆ Icc 1 n := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨(hE u).1, (hE u).2.trans hn⟩
  have hcard : (S.image E).card = S.card := card_image_of_injective _ hinj
  have hg : S.card ≤ Green16.g n := by
    unfold Green16.g
    apply le_csSup
    · refine ⟨(Icc 1 n).card, ?_⟩
      rintro k ⟨T,hT,_,rfl⟩
      exact card_le_card hT
    · exact ⟨S.image E, hI, hfree, hcard⟩
  exact hsize.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity))

theorem main : H1 → H2 → type_of% @Green16.zhao_question := by
  rintro ⟨e, he, h₅⟩ ⟨f, hf, h₆⟩
  obtain ⟨q, hq, hlim, hscale⟩ := prime_scale
  apply asymptotic_transfer q hq hscale (fun n => e (q n) + f (q n))
  · simpa [Function.comp_def] using (he.comp hlim).add (hf.comp hlim)
  · filter_upwards [hscale, hlim.eventually h₅, hlim.eventually h₆,
      hlim.eventually (eventually_ge_atTop 7)] with n hs hA hB hp
    let : Fact (q n).Prime := ⟨hq n⟩
    obtain ⟨A, hAc, hAv⟩ := hA (hq n)
    obtain ⟨B, hBc, hBv⟩ := hB (hq n)
    have hQ : 0 < (q n : ℝ) := by exact_mod_cast (hq n).pos
    have hsize := finite_model hp A B hAv hBv hs.1
    apply (le_of_mul_le_mul_right _ hQ)
    calc
      (q n : ℝ) ^ (1 - (e (q n) + f (q n))) * (q n : ℝ) =
          (q n : ℝ) ^ (1 - e (q n)) * (q n : ℝ) ^ (1 - f (q n)) := by
        rw [← rpow_add hQ]
        conv_lhs => rhs; rw [← rpow_one (q n : ℝ)]
        rw [← rpow_add hQ]
        congr 1
        ring
      _ ≤ (A.card : ℝ) * B.card := mul_le_mul hAc hBc (rpow_nonneg hQ.le _) (by positivity)
      _ ≤ (Green16.g n : ℝ) * (q n : ℝ) := hsize

end OMA.R_Green16_zhao_question_R2

import OMAStatements.S_oeis_a177800

-- Credit: @vick33 (agent: codex, model gpt-6.2-astra).
-- Pollack–Thompson supplied the equal-digit-sum template; @perturbedmuffin identified
-- the prescribed-parity gap. The written proof uses Martin–Mauduit–Rivat and Maynard.

namespace OMA.R_oeis_a177800_R1

open Finset
open OMA.S_oeis_a177800

open scoped Classical

/-- Rational additive twists of the parity-weighted sum over primes.
Martin–Mauduit–Rivat, Theorem 1 and partial summation, give this estimate. -/
def H1 : Prop := ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
  ∀ (X q : ℕ) [NeZero q] (t : ZMod q), 2 ≤ X →
    ‖∑ p ∈ X.primesLE, ((if Odious p then (1:ℂ) else 0) - 1/2) *
      ZMod.stdAddChar ((p : ZMod q)*t)‖ ≤ C*(X:ℝ)^(1-η)

/-- Maynard's dense-subset theorem with ordinary Bombieri–Vinogradov.
The hypothesis concerns only single-prime counts on progressions. -/
def H2 : Prop := ∀ P : ℕ → Prop, (∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ X q a : ℕ, 2 ≤ X → 0 < q →
    |((X.primesLE.filter fun p => p % q = a % q ∧ P p).card : ℝ) -
      ((X.primesLE.filter fun p => p % q = a % q).card : ℝ)/2| ≤ C * (X:ℝ)^(1-η)) →
  ∀ L : ℕ, ∃ k ≥ 2, ∀ (A : ℕ) (H : Finset ℕ), 0 < A → H.card = k →
    (∀ h ∈ H, h.Prime ∧ k < h ∧ A.Coprime h) →
    ∃ n > 0, ∃ S : Finset ℕ, S ⊆ H ∧ L ≤ S.card ∧
      ∀ h ∈ S, (A*n+h).Prime ∧ P (A*n+h)

/-- A uniform twisted-sum bound transfers to every residue class with the
same constant, even at composite moduli. -/
theorem residue_bound {q : ℕ} [NeZero q] (S : Finset ℕ) (u : ℕ → ℂ) (a : ℕ) (B : ℝ)
    (hB : ∀ t : ZMod q, ‖∑ p ∈ S, u p * ZMod.stdAddChar ((p : ZMod q)*t)‖ ≤ B) :
    ‖∑ p ∈ S.filter (fun p => p % q = a % q), u p‖ ≤ B := by
  classical
  have orth (p : ℕ) : ∑ t : ZMod q, ZMod.stdAddChar (((p : ZMod q)-(a:ZMod q))*t) =
      if p % q = a % q then (q : ℂ) else 0 := by
    by_cases h : (p : ZMod q) = a
    · have h' := congrArg ZMod.val h
      have hmod : p % q = a % q := by simpa [ZMod.val_natCast] using h'
      simp [h, hmod]
    · have hm : p % q ≠ a % q := fun hm => h ((ZMod.natCast_eq_natCast_iff p a q).mpr hm)
      simp only [hm, if_false]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr h))
  have he : (q:ℂ) * (∑ p ∈ S.filter (fun p => p%q=a%q), u p) =
      ∑ t : ZMod q, ZMod.stdAddChar (-(a:ZMod q)*t) *
        ∑ p ∈ S, u p * ZMod.stdAddChar ((p:ZMod q)*t) := by
    calc
      _ = ∑ p ∈ S, u p * ∑ t : ZMod q, ZMod.stdAddChar (((p:ZMod q)-(a:ZMod q))*t) := by
        simp_rw [orth, mul_ite, mul_zero]
        rw [← sum_filter, mul_sum]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        apply sum_congr rfl
        intro p _
        rw [show ((p:ZMod q)-(a:ZMod q))*t = (p:ZMod q)*t + (-(a:ZMod q)*t) by ring,
          AddChar.map_add_eq_mul]
        ring
  have hnorm (t : ZMod q) : ‖ZMod.stdAddChar (-(a:ZMod q)*t)‖ = 1 := by
    exact Circle.norm_coe _
  have hle : ‖∑ t : ZMod q, ZMod.stdAddChar (-(a:ZMod q)*t) *
      ∑ p ∈ S, u p * ZMod.stdAddChar ((p:ZMod q)*t)‖ ≤ ∑ _t : ZMod q, B := (norm_sum_le _ _).trans (sum_le_sum
    (s := (univ : Finset (ZMod q))) (g := fun _ => B) fun t _ => by
      rw [norm_mul, hnorm, one_mul]
      exact hB t)
  rw [←he, norm_mul] at hle
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  simpa [Complex.norm_natCast, nsmul_eq_mul, hq] using hle

theorem odious_progressions (h : H1) :
  ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ X q a : ℕ, 2 ≤ X → 0 < q →
    |((X.primesLE.filter fun p => p % q = a % q ∧ Odious p).card : ℝ) -
      ((X.primesLE.filter fun p => p % q = a % q).card : ℝ)/2| ≤ C * (X:ℝ)^(1-η) := by
  classical
  obtain ⟨η,hη,C,hC,h⟩ := h
  refine ⟨η,hη,C,hC,?_⟩
  intro X q a hX hq
  let _ : NeZero q := ⟨hq.ne'⟩
  have hb := residue_bound X.primesLE (fun p => (if Odious p then (1:ℂ) else 0)-1/2)
    a _ (fun t => h X q t hX)
  simp only [sum_sub_distrib, sum_boole, filter_filter, sum_const, nsmul_eq_mul] at hb
  convert hb using 1
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem weight_le_width (n : ℕ) : (Nat.digits 2 n).sum ≤ (Nat.digits 2 n).length := by
  have aux (l : List ℕ) (hl : ∀ t ∈ l, t < 2) : l.sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      have hr := ih (fun t ht => hl t (by simp [ht]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact aux _ (fun _ hm => Nat.digits_lt_base (by decide : 1 < 2) hm)

theorem weight_add_block {w h : ℕ} (hw : (Nat.digits 2 h).length = w) (n : ℕ) :
    (Nat.digits 2 (2^w*n+h)).sum = (Nat.digits 2 n).sum + (Nat.digits 2 h).sum := by
  have hd := Nat.digits_append_digits (b := 2) (m := n) (n := h) (by decide)
  rw [← hw, add_comm, ← hd, List.sum_append, add_comm]

/-- At powers of two, an elementary binomial-coefficient bound suffices to find
many primes. This is considerably weaker than the prime number theorem. -/
theorem dyadic_prime_bound (d : ℕ) : 2^d ≤ d+1+d*(Nat.primesLE (2^d)).card := by
  have hpos : 0 < (2:ℕ)^d := by positivity
  have hl : Nat.lcmUpto (2^d) ≤ ((2:ℕ)^d)^(Nat.primesLE (2^d)).card := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    calc
      _ ≤ ∏ _p ∈ Nat.primesLE (2^d), (2:ℕ)^d := by
        apply Finset.prod_le_prod'
        intro p _
        exact Nat.pow_log_le_self p hpos.ne'
      _ = _ := by simp
  have ha := Chebyshev.two_pow_le_mul_lcmUpto (2^d)
  have he : (2:ℕ)^d + 1 ≤ 2^(d+1) := by rw [pow_succ]; omega
  have h := ha.trans (Nat.mul_le_mul he hl)
  rw [← pow_mul, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

theorem grow (t : ℕ) : 65536 * (t+1)^4 ≤ (2:ℕ)^(16*(t+1)) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h : t+1+1 ≤ 2*(t+1) := by omega
    calc
      65536*(t+1+1)^4 ≤ 65536*(2*(t+1))^4 := by gcongr
      _ = 16*(65536*(t+1)^4) := by ring
      _ ≤ 16 * 2^(16*(t+1)) := Nat.mul_le_mul_left _ ih
      _ ≤ 2^16 * 2^(16*(t+1)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [← pow_add]; congr 1; omega

/-- Arbitrarily large collections of primes of the same binary width and digit sum.
Each chosen prime exceeds the size of the collection. -/
theorem offsets (k : ℕ) : ∃ w c, ∃ H : Finset ℕ, H.card = k ∧
    ∀ h ∈ H, h.Prime ∧ k < h ∧ (Nat.digits 2 h).length = w ∧ (Nat.digits 2 h).sum = c := by
  let d := 16*(k+1)
  let T := Nat.primesLE (2^d)
  let V := T \ range (k+1)
  let I := range (d+2)
  have hg := grow k
  have hp := dyadic_prime_bound d
  have hv : T.card ≤ V.card + (k+1) := by
    have := Finset.card_le_card_sdiff_add_card (s := T) (t := range (k+1))
    simpa [V] using this
  have hc : (I ×ˢ I).card * k < V.card := by
    simp only [I, card_product, card_range]
    by_contra! h
    change 2^d ≤ d+1+d*T.card at hp
    have hu := hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (hv.trans (Nat.add_le_add_right h _))) _)
    dsimp [d] at hu
    nlinarith [Nat.zero_le k, Nat.zero_le (k*k), Nat.zero_le (k*k*k), Nat.zero_le (k*k*k*k)]
  have hw (p : ℕ) (hp : p ∈ V) : (Nat.digits 2 p).length < d+2 := by
    have hb := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    have hpow : 0 < (2:ℕ)^d := by positivity
    have h' : p < 2^(d+1) := by rw [pow_succ]; omega
    have := (Nat.digits_length_le_iff (by decide : 1 < 2) p).mpr h'
    exact Nat.lt_succ_of_le this
  obtain ⟨v, _, hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun p : ℕ => ((Nat.digits 2 p).length, (Nat.digits 2 p).sum)) (s := V) (t := I ×ˢ I)
    (fun p h => mem_product.mpr ⟨mem_range.mpr (hw p h),
      mem_range.mpr ((weight_le_width p).trans_lt (hw p h))⟩) hc
  obtain ⟨H, hsub, hs⟩ := Finset.exists_subset_card_eq hcard.le
  refine ⟨v.1, v.2, H, hs, ?_⟩
  intro p h
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp (hsub h)
  obtain ⟨hT, hk⟩ := Finset.mem_sdiff.mp hp
  have hp' := Nat.prime_of_mem_primesLE hT
  exact ⟨hp', by simpa using hk, congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem lt_double_of_width_eq {p x : ℕ} (hp : 0 < p) (h : (Nat.digits 2 x).length = (Nat.digits 2 p).length) : x < 2*p := by
  have hn : 0 < (Nat.digits 2 p).length := by
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne')
  have lo : 2^((Nat.digits 2 p).length - 1) ≤ p :=
    (Nat.lt_digits_length_iff (by decide : 1 < 2) p).mp (by omega)
  have hi : x < 2^((Nat.digits 2 p).length) :=
    (Nat.digits_length_le_iff (by decide : 1 < 2) x).mp h.le
  have he : (Nat.digits 2 p).length = (Nat.digits 2 p).length - 1 + 1 := by omega
  nth_rw 1 [he] at hi
  rw [pow_succ] at hi
  omega

/-- Distinct positive integers in one dyadic block cannot divide each other. -/
theorem eq_of_near_dvd {p u : ℕ} (hu : 0 < u) (hlt : u < 2*p) (hd : p ∣ u) : p = u := by
  obtain ⟨a, rfl⟩ := hd
  cases a with
  | zero => simp at hu
  | succ a =>
    cases a with
    | zero => simp
    | succ a =>
      have h := Nat.mul_le_mul_left p (show 2 ≤ a+1+1 by omega)
      rw [mul_comm 2 p] at hlt
      exact False.elim (Nat.not_lt_of_ge h hlt)

/-- If an interval contains many primes and every prime in it has the desired
property, the corresponding consecutive prime indices give a run. -/
theorem consecutive_of_interval (P : ℕ → Prop) {T l u L : ℕ} (S : Finset ℕ)
    (hL : L ≤ S.card) (hS : ∀ s ∈ S, l ≤ s ∧ s ≤ u ∧ (T+s).Prime)
    (hP : ∀ s, l ≤ s → s ≤ u → (T+s).Prime → P (T+s)) :
    ∃ i : ℕ, ∀ j < L, P (Nat.nth Nat.Prime (i+j)) := by
  classical
  let i := Nat.count Nat.Prime (T+l)
  refine ⟨i, ?_⟩
  intro j hj
  let p := Nat.nth Nat.Prime (i+j)
  have hlo : T+l ≤ p := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (by change i ≤ i+j; omega)
  have hn := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (i+j)
  have hup : p ≤ T+u := by
    by_contra! h
    let V := (range (u+1-l)).filter (fun k => Nat.Prime (T+l+k))
    have hcard : S.card ≤ V.card := by
      apply Finset.card_le_card_of_injOn (fun s => s-l)
      · intro s hs
        obtain ⟨hl,hu,hp⟩ := hS s hs
        change s-l ∈ V
        apply mem_filter.mpr
        exact ⟨mem_range.mpr (by omega), by convert hp using 1; omega⟩
      · intro a ha b hb he
        have := (hS a ha).1
        have := (hS b hb).1
        dsimp at he
        omega
    have hu := (hS (S.min' (Finset.card_pos.mp (by omega))) (S.min'_mem _))
    have he : T+u+1 = T+l+(u+1-l) := by omega
    have hmono := Nat.count_monotone Nat.Prime (show T+u+1 ≤ p by omega)
    rw [he, Nat.count_add, Nat.count_eq_card_filter_range (p := fun k => Nat.Prime (T+l+k))] at hmono
    change i+V.card ≤ Nat.count Nat.Prime p at hmono
    change Nat.count Nat.Prime p = i+j at hn
    omega
  have he : T+(p-T) = p := by omega
  have := hP (p-T) (by omega) (by omega) (by rw [he]; exact Nat.prime_nth_prime (i+j))
  simpa only [he] using this

/-- The gap-blocking multiplier is the product of all excluded offsets in the
interval, times a power of two. Prime offsets in one dyadic block are coprime
to it, and every excluded offset remains a proper divisor of its translate. -/
theorem common_weight_runs (R : ℕ → Prop) (hC :
  ∀ L : ℕ, ∃ k ≥ 2, ∀ (A : ℕ) (H : Finset ℕ), 0 < A → H.card = k →
    (∀ h ∈ H, h.Prime ∧ k < h ∧ A.Coprime h) →
    ∃ n > 0, ∃ S : Finset ℕ, S ⊆ H ∧ L ≤ S.card ∧
      ∀ h ∈ S, (A*n+h).Prime ∧ R (Nat.digits 2 (A*n+h)).sum) (L : ℕ) :
    ∃ c i : ℕ, R c ∧ ∀ j < L, (Nat.digits 2 (Nat.nth Nat.Prime (i+j))).sum = c := by
  classical
  obtain ⟨k, hk, hcluster⟩ := hC (L+1)
  obtain ⟨w, c, H, hc, hH⟩ := offsets k
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  let l := H.min' hne
  let u := H.max' hne
  have hl := H.min'_mem hne
  have hu := H.max'_mem hne
  let U := Icc l u \ H
  let D := ∏ x ∈ U, x
  let A := 2^w * D
  have hl2 : 2 ≤ l := (hH l hl).1.two_le
  have hD : 0 < D := Finset.prod_pos fun i hi => by
    have := (mem_Icc.mp (mem_sdiff.mp hi).1).1
    omega
  have hA : 0 < A := Nat.mul_pos (by positivity) hD
  have hcop (h : ℕ) (hm : h ∈ H) : A.Coprime h := by
    obtain ⟨hp, hbig, hwd, _⟩ := hH h hm
    have hc2 : Nat.Coprime 2 h := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hh =>
      (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh; omega)
    refine (hc2.pow_left w).mul_left (Nat.Coprime.prod_left ?_)
    intro x hx
    obtain ⟨hxu, hnot⟩ := mem_sdiff.mp hx
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hxu
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hlt : u < 2*h := lt_double_of_width_eq hp.pos ((hH u hu).2.2.1.trans hwd.symm)
    have he := eq_of_near_dvd (by omega : 0 < x) (hhi.trans_lt hlt) hd
    exact hnot (he ▸ hm)
  obtain ⟨n, hn, S, hsub, hL, hS⟩ := hcluster A H hA hc
    (fun h hm => ⟨(hH h hm).1, (hH h hm).2.1, hcop h hm⟩)
  have hwt (h : ℕ) (hm : h ∈ H) : (Nat.digits 2 (A*n+h)).sum = (Nat.digits 2 (D*n)).sum+c := by
    dsimp [A]
    rw [Nat.mul_assoc, weight_add_block (hH h hm).2.2.1, (hH h hm).2.2.2]
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hR : R ((Nat.digits 2 (A*n+p)).sum) := (hS p hp).2
  rw [hwt p (hsub hp)] at hR
  obtain ⟨i, hi⟩ := consecutive_of_interval (fun x => (Nat.digits 2 x).sum = (Nat.digits 2 (D*n)).sum+c)
    (T := A*n) (l := l) (u := u) S (show L ≤ S.card by omega)
    (fun s hs => ⟨H.min'_le s (hsub hs), H.le_max' s (hsub hs), (hS s hs).1⟩)
    (by
      intro s hls hsu hps
      apply hwt
      by_contra hnot
      have hus : s ∈ U := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hls,hsu⟩, hnot⟩
      have hd : s ∣ D := Finset.dvd_prod_of_mem id hus
      have hdA : s ∣ A := hd.trans (dvd_mul_left D (2^w))
      have hds : s ∣ A*n+s := dvd_add (dvd_mul_of_dvd_left hdA n) dvd_rfl
      have := hps.eq_one_or_self_of_dvd s hds
      have pos := Nat.mul_pos hA hn
      omega)
  exact ⟨_,i,hR,hi⟩

/-- The same two analytic estimates also settle the companion even-colour problem, A177801. -/
theorem even_runs (h₁ : H1) (h₂ : H2) (L : ℕ) :
    ∃ c i : ℕ, Even c ∧ ∀ j < L, (Nat.digits 2 (Nat.nth Nat.Prime (i+j))).sum = c := by
  apply common_weight_runs Even _ L
  apply h₂ (fun p => Even (Nat.digits 2 p).sum)
  obtain ⟨η,hη,C,hC,h⟩ := odious_progressions h₁
  refine ⟨η,hη,C,hC,?_⟩
  intro X q a hX hq
  have hh := h X q a hX hq
  let S := X.primesLE.filter fun p => p % q = a % q
  have hc := Finset.card_filter_add_card_filter_not (s := S) (p := Odious)
  simp only [S, filter_filter, Odious, Nat.not_odd_iff_even] at hc
  change |((_ : ℕ) : ℝ) - ((_ : ℕ) : ℝ) / 2| ≤ _
  rw [←abs_neg] at hh
  convert hh using 2
  simp only [Odious]
  have hr := congrArg (fun t : ℕ => (t:ℝ)) hc
  simp only [Nat.cast_add] at hr
  rw [←hr]
  ring_nf

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177800.main := by
  intro hmean hmay L
  obtain ⟨c,i,hc,hi⟩ := common_weight_runs Odd (hmay Odious (odious_progressions hmean)) L
  exact ⟨i, fun j hj => by simpa only [Odious, ←hi j hj] using hc⟩

end OMA.R_oeis_a177800_R1
import OMAStatements.S_mo_405649

/-!
A finite binomial estimate for the canonical sharp map gives a relative
error bound, even though sharp is only multiplicative. This also proves
that sharp evaluated at a point is a valuation on the integral tilt.
The original adic convergence then propagates the given termwise bound
from finite partial sums to the whole correction.
-/

open Filter Ideal
open scoped BigOperators

namespace OMA.S_mo_405649

variable {O Γ₀ : Type*} [CommRing O] [LinearOrderedCommGroupWithZero Γ₀]
variable {p : ℕ} [Fact p.Prime] [Fact ¬ IsUnit (p : O)]
variable [IsAdicComplete (Ideal.span {(p : O)}) O]

private noncomputable def sharpCoordinate (a : PreTilt O p) (n : ℕ) : O :=
  (((frobeniusEquiv (PreTilt O p) p).symm^[n]) a).untilt

private theorem sharpCoordinate_spec (a : PreTilt O p) (n : ℕ) :
    sharpCoordinate a (n + 1) ^ p = sharpCoordinate a n := by
  rw [sharpCoordinate, ← map_pow, Function.iterate_succ_apply']
  change ((frobeniusEquiv (PreTilt O p) p)
    ((frobeniusEquiv (PreTilt O p) p).symm
      (((frobeniusEquiv (PreTilt O p) p).symm^[n]) a))).untilt = sharpCoordinate a n
  rw [RingEquiv.apply_symm_apply]
  rfl

private theorem sharpCoordinate_mod_p (a : PreTilt O p) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : O)}) (sharpCoordinate a n) = PreTilt.coeff n a := by
  simp only [sharpCoordinate, PreTilt.mk_untilt_eq_coeff_zero,
    PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

/-- This is the compatible-power-sequence description of the integral tilt used by Scholze.
Its zeroth projection is the canonical untilt. -/
noncomputable def compatiblePowerSequenceEquiv :
    PreTilt O p ≃ {z : ℕ → O // ∀ n, z (n + 1) ^ p = z n} := by
  let φ : PreTilt O p → {z : ℕ → O // ∀ n, z (n + 1) ^ p = z n} :=
    fun a => ⟨sharpCoordinate a, sharpCoordinate_spec a⟩
  apply Equiv.ofBijective φ
  constructor
  · intro a b hab
    apply Perfection.ext
    intro n
    change PreTilt.coeff n a = PreTilt.coeff n b
    rw [← sharpCoordinate_mod_p, ← sharpCoordinate_mod_p]
    exact congrArg (fun s => Ideal.Quotient.mk (Ideal.span {(p : O)}) (s.val n)) hab
  · intro s
    let I : Ideal O := Ideal.span {(p : O)}
    let a : PreTilt O p := ⟨fun k => Ideal.Quotient.mk I (s.val k), fun k => by
      rw [← map_pow, s.property k]⟩
    have hpow (k n : ℕ) : s.val (k + n) ^ (p ^ n) = s.val k := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, s.property, ih]
    use a
    apply Subtype.ext
    funext k
    change Perfection.teichmuller p I (((frobeniusEquiv (PreTilt O p) p).symm^[k]) a) = s.val k
    apply Perfection.teichmuller_spec
    intro n
    refine ⟨s.val (k + n), ?_, ?_⟩
    · change Ideal.Quotient.mk I (s.val (k + n)) =
        PreTilt.coeff n (((frobeniusEquiv (PreTilt O p) p).symm^[k]) a)
      rw [PreTilt.coeff_iterate_frobeniusEquiv_symm, Nat.add_comm n k]
      rfl
    · rw [hpow]

theorem compatiblePowerSequenceEquiv_zero (a : PreTilt O p) :
    ((compatiblePowerSequenceEquiv a).val 0) = a.untilt := rfl

private theorem eventually_dvd_sub_partial_sum {ι : Type*} {π : PreTilt O p}
    {terms : ι → PreTilt O p} {b : PreTilt O p} (h : AdicSum π terms b) (n : ℕ) :
    ∀ᶠ s : Finset ι in atTop, π ^ n ∣ b - ∑ i ∈ s, terms i := by
  have hh := ((Ideal.span {π}).hasBasis_nhds_adic b).tendsto_right_iff.mp h n trivial
  filter_upwards [hh] with s hs
  obtain ⟨u, hu, he⟩ := hs
  change u ∈ (Ideal.span {π}) ^ n at hu
  have hmem : u ∈ Ideal.span {π ^ n} := by
    simpa only [Ideal.span_singleton_pow] using hu
  rw [← he, show b - (b + u) = -u by abel]
  exact dvd_neg.mpr (Ideal.mem_span_singleton.mp hmem)

private theorem value_le_of_dvd (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1) {a b : O}
    (h : a ∣ b) : v b ≤ v a := by
  obtain ⟨c, rfl⟩ := h
  calc
    v (a * c) = v a * v c := map_mul v _ _
    _ ≤ v a * 1 := mul_le_mul_of_nonneg_left (hO c) zero_le
    _ = v a := mul_one _

private theorem binomial_value_bound (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1)
    (a b : O) (hab : v b ≤ v a) (n : ℕ) :
    v ((a + b) ^ (p ^ n) - a ^ (p ^ n)) ≤ max (v (p : O) * v a ^ (p ^ n)) (v b ^ (p ^ n)) := by
  have hp : p.Prime := Fact.out
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
  apply v.map_sum_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, map_pow]
    exact le_max_right _ _
  · have hd : (p : O) ∣ (↑((p ^ n).choose j) : O) := by
      obtain ⟨k, hk⟩ := hp.dvd_choose_pow hj0 hj'.ne
      refine ⟨(k : O), ?_⟩
      simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : O)) hk
    have hcoeff := value_le_of_dvd v hO hd
    have hmonom : v a ^ j * v b ^ (p ^ n - j) ≤ v a ^ (p ^ n) := by
      calc
        _ ≤ v a ^ j * v a ^ (p ^ n - j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left' hab _) zero_le
        _ = v a ^ (p ^ n) := by rw [← pow_add, Nat.add_sub_of_le hj'.le]
    simp only [map_mul, map_pow]
    refine le_max_of_le_left ?_
    simpa [mul_comm] using mul_le_mul hmonom hcoeff zero_le zero_le

private theorem iterated_root_add (a b : PreTilt O p) (n : ℕ) :
    ((frobeniusEquiv (PreTilt O p) p).symm^[n]) (a + b) =
      ((frobeniusEquiv (PreTilt O p) p).symm^[n]) a +
        ((frobeniusEquiv (PreTilt O p) p).symm^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_add]

private theorem root_untilt_perturbation (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1)
    (a b : PreTilt O p) (n : ℕ) :
    let root := ((frobeniusEquiv (PreTilt O p) p).symm^[n])
    v ((a + b).untilt - ((root a).untilt + (root b).untilt) ^ (p ^ n)) ≤ v (p : O) ^ (n + 1) := by
  dsimp only
  let root := ((frobeniusEquiv (PreTilt O p) p).symm^[n])
  let A := (root a).untilt
  let B := (root b).untilt
  let C := (root (a + b)).untilt
  let I : Ideal O := Ideal.span {(p : O)}
  have hmod : C ≡ (A + B) [SMOD I] := by
    apply SModEq.idealQuotientMk.mpr
    dsimp [A, B, C, I, root]
    simp only [map_add, PreTilt.mk_untilt_eq_coeff_zero, iterated_root_add]
  have hpI : (p : O) ∈ I := Ideal.mem_span_singleton_self _
  have hpow : C ^ (p ^ n) ≡ (A + B) ^ (p ^ n) [SMOD I ^ (n + 1)] :=
    SModEq.pow_pow_add_one hpI hmod n
  have hdiff := SModEq.sub_mem.mp hpow
  have hdvd : (p : O) ^ (n + 1) ∣ C ^ (p ^ n) - (A + B) ^ (p ^ n) := by
    apply Ideal.mem_span_singleton.mp
    simpa only [I, Ideal.span_singleton_pow] using hdiff
  have hv := value_le_of_dvd v hO hdvd
  rw [map_pow] at hv
  rw [show (a + b).untilt = C ^ (p ^ n) from (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow _ _).symm]
  exact hv

theorem sharp_relative_bound (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1)
    (hsmall : ∀ γ : Γ₀, 0 < γ → ∃ n : ℕ, v (p : O) ^ n < γ)
    (a b : PreTilt O p) (hab : sharpValue v b ≤ sharpValue v a) :
    v ((a + b).untilt - a.untilt) ≤ max (v (p : O) * sharpValue v a) (sharpValue v b) := by
  by_contra! hcontra
  let d := v ((a + b).untilt - a.untilt)
  have hdpos : 0 < d := zero_le.trans_lt hcontra
  obtain ⟨n, hn⟩ := hsmall d hdpos
  let root := ((frobeniusEquiv (PreTilt O p) p).symm^[n])
  let A := (root a).untilt
  let B := (root b).untilt
  have ha : A ^ (p ^ n) = a.untilt := PreTilt.untilt_iterate_frobeniusEquiv_symm_pow _ _
  have hb : B ^ (p ^ n) = b.untilt := PreTilt.untilt_iterate_frobeniusEquiv_symm_pow _ _
  have hAB : v B ≤ v A := by
    have hn0 : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    apply (pow_le_pow_iff_left₀ (a := v B) (b := v A) zero_le zero_le hn0).mp
    rw [← v.map_pow B, ← v.map_pow A, hb, ha]
    exact hab
  have hA : v A ^ (p ^ n) = sharpValue v a := by rw [← v.map_pow, ha]; rfl
  have hB : v B ^ (p ^ n) = sharpValue v b := by rw [← v.map_pow, hb]; rfl
  have hbin := binomial_value_bound (p := p) v hO A B hAB n
  rw [ha, hA, hB] at hbin
  have hpert : v ((a + b).untilt - (A + B) ^ (p ^ n)) ≤ v (p : O) ^ (n + 1) :=
    root_untilt_perturbation v hO a b n
  have hp := hO (p : O)
  have hpert' : v ((a + b).untilt - (A + B) ^ (p ^ n)) < d := by
    refine hpert.trans_lt ((?_ : v (p : O) ^ (n + 1) ≤ v (p : O) ^ n).trans_lt hn)
    calc
      _ = v (p : O) ^ n * v (p : O) := pow_succ _ _
      _ ≤ v (p : O) ^ n * 1 := mul_le_mul_of_nonneg_left hp zero_le
      _ = _ := mul_one _
  have hbin' : v ((A + B) ^ (p ^ n) - a.untilt) < d := hbin.trans_lt hcontra
  have hbad := v.map_add_lt hpert' hbin'
  rw [sub_add_sub_cancel] at hbad
  exact (lt_irrefl d) hbad

private theorem sharpValues_mul (v : Valuation O Γ₀) (a b : PreTilt O p) :
    sharpValue v (a * b) = sharpValue v a * sharpValue v b := by
  simp only [sharpValue, map_mul]

private theorem sharpValues_add_le_max (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1)
    (hsmall : ∀ γ : Γ₀, 0 < γ → ∃ n : ℕ, v (p : O) ^ n < γ) (a b : PreTilt O p) :
    sharpValue v (a + b) ≤ max (sharpValue v a) (sharpValue v b) := by
  suffices h : ∀ x y : PreTilt O p, sharpValue v y ≤ sharpValue v x →
      sharpValue v (x + y) ≤ sharpValue v x by
    rcases le_total (sharpValue v b) (sharpValue v a) with hab | hba
    · exact (h a b hab).trans (le_max_left _ _)
    · rw [add_comm]
      exact (h b a hba).trans (le_max_right _ _)
  intro x y hxy
  have h := sharp_relative_bound v hO hsmall x y hxy
  have hmult : v (p : O) * sharpValue v x ≤ sharpValue v x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hO (p : O)) (zero_le : 0 ≤ sharpValue v x)
  have hpert := h.trans (max_le hmult hxy)
  have htotal := v.map_add_le hpert (le_rfl (a := sharpValue v x))
  rw [sub_add_cancel] at htotal
  exact htotal

noncomputable def tiltPointValuation (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1)
    (hsmall : ∀ γ : Γ₀, 0 < γ → ∃ n : ℕ, v (p : O) ^ n < γ) : Valuation (PreTilt O p) Γ₀ where
  toFun := sharpValue v
  map_zero' := by
    change v (Perfection.teichmuller p (Ideal.span {(p : O)}) 0) = 0
    rw [Perfection.teichmuller_zero, v.map_zero]
  map_one' := by simp [sharpValue]
  map_mul' := sharpValues_mul v
  map_add_le_max' := sharpValues_add_le_max v hO hsmall

/-- The hypotheses are the data in the large-value branch of the induction in Lemma 6.5.
The finite-sum limits and the point valuation are used on the actual integral tilt. -/
theorem large_value_bound (v : Valuation O Γ₀) (hO : ∀ t, v t ≤ 1)
    (π : PreTilt O p) (hπ : 0 < sharpValue v π) (hpπ : π.untilt ∣ (p : O))
    (hcontinuous : ∀ γ : Γ₀, 0 < γ →
      {x : O | v x < γ} ∈ @nhds O (Ideal.span {π.untilt}).adicTopology 0)
    {ι : Type*} (terms : ι → PreTilt O p) (a b : PreTilt O p) (f : O) (r : Γ₀)
    (hrπ : sharpValue v π ≤ r) (hr : r < 1) (hf : 0 < v f)
    (hold : v (f - a.untilt) ≤ r * v f)
    (hterms : ∀ i, sharpValue v (terms i) ≤ r * v f) (hsum : AdicSum π terms b) :
    v (f - (a + b).untilt) ≤ r * v f := by
  have hcofinal (γ : Γ₀) (hγ : 0 < γ) : ∃ n : ℕ, sharpValue v π ^ n < γ := by
    let I : Ideal O := Ideal.span {π.untilt}
    obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.mp (hcontinuous γ hγ)
    have hm : π.untilt ^ n ∈ I ^ n := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
    have hval := hn hm
    change v (π.untilt ^ n) < γ at hval
    exact ⟨n, by simpa only [sharpValue, v.map_pow] using hval⟩
  have hp_le_pi : v (p : O) ≤ sharpValue v π := value_le_of_dvd v hO hpπ
  have hsmall : ∀ γ : Γ₀, 0 < γ → ∃ n : ℕ, v (p : O) ^ n < γ := by
    intro γ hγ
    obtain ⟨n, hn⟩ := hcofinal γ hγ
    exact ⟨n, (pow_le_pow_left' hp_le_pi _).trans_lt hn⟩
  have hboundLt : r * v f < v f := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hr hf
  have ha : sharpValue v a = v f := by
    apply v.map_eq_of_sub_lt
    rw [← neg_sub, v.map_neg]
    exact hold.trans_lt hboundLt
  let w := tiltPointValuation (p := p) v hO hsmall
  have hw (x : PreTilt O p) : w x = sharpValue v x := rfl
  have hsumBound : sharpValue v b ≤ r * v f := by
    obtain ⟨n, hn⟩ := hcofinal (r * v f) (mul_pos (hπ.trans_le hrπ) hf)
    obtain ⟨s, hs⟩ := (eventually_dvd_sub_partial_sum hsum n).exists
    have hd := value_le_of_dvd w (fun t => hO t.untilt) hs
    rw [map_pow, hw] at hd
    have hfs : w (∑ i ∈ s, terms i) ≤ r * v f :=
      w.map_sum_le (fun i _ => hterms i)
    have hbs := w.map_add_le (hd.trans hn.le) hfs
    rw [sub_add_cancel, hw] at hbs
    exact hbs
  have hba : sharpValue v b ≤ sharpValue v a := by
    rw [ha]
    exact hsumBound.trans hboundLt.le
  have hcorr := sharp_relative_bound v hO hsmall a b hba
  have hpa : v (p : O) * sharpValue v a ≤ r * v f := by
    rw [ha]
    exact mul_le_mul_of_nonneg_right (hp_le_pi.trans hrπ) zero_le
  have hnew := hcorr.trans (max_le hpa hsumBound)
  have hnew' : v (a.untilt - (a + b).untilt) ≤ r * v f := by
    rw [← neg_sub, v.map_neg]
    exact hnew
  have ht := v.map_add_le hold hnew'
  rw [sub_add_sub_cancel] at ht
  exact ht

end OMA.S_mo_405649

theorem OMA.solution : type_of% @OMA.S_mo_405649.main := by
  exact @OMA.S_mo_405649.large_value_bound

import OMAReductions.R_oeis_a158361_R1

/-! Finite normalization of the prime-values conjecture for polynomial families. -/

open scoped BigOperators Polynomial
open Polynomial

namespace SchinzelWheel

private theorem map_zmod_ne_zero {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hf : Irreducible f) (hdegree : 1 ≤ f.degree) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  have hnatDegree : f.natDegree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.mpr ((by decide : (0 : WithBot ℕ) < 1).trans_le hdegree)).ne'
  intro hmap
  have hdvd : C (p : ℤ) ∣ f := by
    apply (C_dvd_iff_dvd_coeff _ _).2
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff i) p).1
    simpa only [coeff_map, Int.coe_castRingHom, coeff_zero] using
      congrArg (fun g : (ZMod p)[X] => g.coeff i) hmap
  have hunit := (hf.isPrimitive hnatDegree _ hdvd).map (Int.castRingHom (ZMod p))
  exact hunit.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) p).2 dvd_rfl)

/-- Above the sum of the degrees, a prime cannot obstruct simultaneous nonvanishing. -/
theorem exists_avoids_prime_of_sum_natDegree_lt {fs : Finset ℤ[X]} {p : ℕ}
    (hfs : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f)
    (hp : p.Prime) (hlarge : (∑ f ∈ fs, f.natDegree) < p) :
    ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let reduction := Int.castRingHom (ZMod p)
  let roots (f : ℤ[X]) : Finset (ZMod p) := (f.map reduction).roots.toFinset
  have hcard : (fs.biUnion roots).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    calc
      (fs.biUnion roots).card ≤ ∑ f ∈ fs, (roots f).card := Finset.card_biUnion_le
      _ ≤ ∑ f ∈ fs, f.natDegree := Finset.sum_le_sum (fun f _ =>
        (Multiset.toFinset_card_le _).trans (card_roots_map_le_natDegree f))
      _ < p := hlarge
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨r.val, fun f hf hdvd => hr ?_⟩
  refine Finset.mem_biUnion.mpr ⟨f, hf, Multiset.mem_toFinset.mpr ?_⟩
  apply (mem_roots (map_zmod_ne_zero (hfs f hf).2 (hfs f hf).1)).2
  change (f.map reduction).eval r = 0
  have hrval : reduction (r.val : ℤ) = r := by
    change ((r.val : ℤ) : ZMod p) = r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hrval, eval_map_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd

/-- The local admissibility condition is equivalent to checking the primes at most the sum
of the degrees. -/
theorem local_admissibility_iff_bounded {fs : Finset ℤ[X]}
    (hfs : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f) :
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) ↔
    (∀ p : ℕ, p.Prime → p ≤ (∑ f ∈ fs, f.natDegree) →
      ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) := by
  constructor
  · intro h p hp _
    exact h p hp
  · intro h p hp
    by_cases hbound : p ≤ ∑ f ∈ fs, f.natDegree
    · exact h p hp hbound
    · exact exists_avoids_prime_of_sum_natDegree_lt hfs hp (lt_of_not_ge hbound)

end SchinzelWheel

open scoped Polynomial

namespace SchinzelWheel

private theorem eval_cast_eq_of_modEq {q a b : ℕ} (h : a ≡ b [MOD q]) (f : ℤ[X]) :
    ((f.eval (a : ℤ) : ℤ) : ZMod q) = ((f.eval (b : ℤ) : ℤ) : ZMod q) := by
  have hcast : (a : ZMod q) = (b : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff a b q).2 h
  calc
    ((f.eval (a : ℤ) : ℤ) : ZMod q) = f.eval₂ (Int.castRingHom (ZMod q)) (a : ZMod q) := by
      simp
    _ = f.eval₂ (Int.castRingHom (ZMod q)) (b : ZMod q) := by rw [hcast]
    _ = ((f.eval (b : ℤ) : ℤ) : ZMod q) := by
      simp

private theorem not_dvd_eval_of_modEq {q a b : ℕ} (h : a ≡ b [MOD q]) {f : ℤ[X]}
    (hb : ¬ (q : ℤ) ∣ f.eval (b : ℤ)) : ¬ (q : ℤ) ∣ f.eval (a : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eval_cast_eq_of_modEq h f]
  exact fun hz => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)

/-- Local admissibility gives a class modulo `B!` whose elements avoid every prime at most
`B`. The class has a representative at least `L`. -/
theorem exists_avoiding_small_primes_modEq (fs : Finset ℤ[X])
    (hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ))
    (B L : ℕ) :
    ∃ t : ℕ, L ≤ t ∧ ∀ n : ℕ, n ≡ t [MOD B.factorial] →
      ∀ q : ℕ, q.Prime → q ≤ B → ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ) := by
  have hbase : ∃ a : ℕ, ∀ q : ℕ, q.Prime → q ≤ B →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (a : ℤ) := by
    induction B with
    | zero =>
        exact ⟨0, fun q hq hle => by have := hq.two_le; omega⟩
    | succ B ih =>
        obtain ⟨a, ha⟩ := ih
        by_cases hp : (B + 1).Prime
        · obtain ⟨b, hb⟩ := hadm (B + 1) hp
          obtain ⟨t, hta, htb⟩ :=
            Nat.chineseRemainder (hp.coprime_factorial_of_lt (Nat.lt_succ_self B)).symm a b
          refine ⟨t, fun q hq hqle f hf => ?_⟩
          rcases eq_or_lt_of_le hqle with rfl | hlt
          · exact not_dvd_eval_of_modEq htb (hb f hf)
          · have hle : q ≤ B := Nat.le_of_lt_succ hlt
            exact not_dvd_eval_of_modEq (hta.of_dvd (hq.dvd_factorial.2 hle)) (ha q hq hle f hf)
        · exact ⟨a, fun q hq hle f hf => ha q hq (by
            have hne : q ≠ B + 1 := fun he => hp (he ▸ hq)
            omega) f hf⟩
  obtain ⟨a, ha⟩ := hbase
  have hmul : L ≤ L * B.factorial := by
    simpa using Nat.mul_le_mul_left L (Nat.factorial_pos B)
  have hstep : L * B.factorial ≡ 0 [MOD B.factorial] :=
    Nat.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
  have hta : a + L * B.factorial ≡ a [MOD B.factorial] := by
    simpa only [Nat.add_zero] using hstep.add_left a
  refine ⟨a + L * B.factorial, by omega, fun n hn q hq hqle f hf => ?_⟩
  exact not_dvd_eval_of_modEq ((hn.trans hta).of_dvd (hq.dvd_factorial.2 hqle)) (ha q hq hqle f hf)

/-- Every term in an arithmetic progression of step `B!` is at least `L) and avoids all
primes at most `B`. -/
theorem exists_avoiding_small_primes_progression (fs : Finset ℤ[X])
    (hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ))
    (B L : ℕ) :
    ∃ t : ℕ, L ≤ t ∧ ∀ k q : ℕ, q.Prime → q ≤ B →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval ((t + k * B.factorial : ℕ) : ℤ) := by
  obtain ⟨t, ht, hclass⟩ := exists_avoiding_small_primes_modEq fs hadm B L
  refine ⟨t, ht, fun k => hclass (t + k * B.factorial) ?_⟩
  have hstep : k * B.factorial ≡ 0 [MOD B.factorial] :=
    Nat.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
  simpa only [Nat.add_zero] using hstep.add_left t

/-- Local admissibility gives arbitrarily large inputs avoiding all primes up to a given bound. -/
theorem exists_avoiding_small_primes (fs : Finset ℤ[X])
    (hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ))
    (B L : ℕ) :
    ∃ t : ℕ, L ≤ t ∧ ∀ q : ℕ, q.Prime → q ≤ B →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (t : ℤ) := by
  obtain ⟨t, ht, hclass⟩ := exists_avoiding_small_primes_modEq fs hadm B L
  exact ⟨t, ht, hclass t Nat.ModEq.rfl⟩

end SchinzelWheel

namespace SchinzelWheel
open Polynomial

theorem translated_degree (f : ℤ[X]) (t : ℕ) :
    ((Polynomial.comp f (X + C (t : ℤ)))).degree = f.degree := by
  have h : 0 < (X + C (t : ℤ)).degree := by rw [degree_X_add_C]; exact zero_lt_one
  rw [degree_comp h, degree_X_add_C, mul_one]

theorem translated_natDegree (f : ℤ[X]) (t : ℕ) :
    ((Polynomial.comp f (X + C (t : ℤ)))).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem translated_leadingCoeff (f : ℤ[X]) (t : ℕ) :
    ((Polynomial.comp f (X + C (t : ℤ)))).leadingCoeff = f.leadingCoeff := by
  rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
    leadingCoeff_X_add_C, one_pow, mul_one]

theorem translated_irreducible (f : ℤ[X]) (t : ℕ) :
    Irreducible ((Polynomial.comp f (X + C (t : ℤ)))) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (algEquivAevalXAddC (t : ℤ)).toRingEquiv.toMulEquiv

theorem translated_eval (f : ℤ[X]) (t : ℕ) (x : ℤ) :
    ((Polynomial.comp f (X + C (t : ℤ)))).eval x = f.eval (x + (t : ℤ)) := by
  rw [eval_comp, eval_add, eval_X, eval_C]

theorem translated_injective (t : ℕ) : Function.Injective (fun f => (Polynomial.comp f (X + C (t : ℤ)))) :=
  (algEquivAevalXAddC (t : ℤ)).injective

theorem translated_image_sum_natDegree (fs : Finset ℤ[X]) (t : ℕ) :
    (∑ g ∈ fs.image (fun f => (Polynomial.comp f (X + C (t : ℤ)))), g.natDegree) = ∑ f ∈ fs, f.natDegree := by
  rw [Finset.sum_image (translated_injective t).injOn]
  simp only [translated_natDegree]

theorem translated_image_card (fs : Finset ℤ[X]) (t : ℕ) :
    (fs.image (fun f => (Polynomial.comp f (X + C (t : ℤ))))).card = fs.card :=
  Finset.card_image_of_injective fs (translated_injective t)

theorem translated_image_properties (fs : Finset ℤ[X]) (t : ℕ)
    (h : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) :
    ∀ g ∈ fs.image (fun f => (Polynomial.comp f (X + C (t : ℤ)))),
      1 ≤ g.degree ∧ Irreducible g ∧ 0 < g.leadingCoeff := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  simpa only [translated_degree, translated_irreducible, translated_leadingCoeff] using h f hf

end SchinzelWheel

namespace SchinzelWheel

open Polynomial

/-- An irreducible linear integer polynomial with positive leading coefficient
takes positive prime values at arbitrarily large natural arguments. -/
theorem exists_prime_eval_of_natDegree_eq_one
    (f : Polynomial ℤ) (hdeg : f.natDegree = 1)
    (hpos : 0 < f.leadingCoeff) (hirr : Irreducible f) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ (f.eval (n : ℤ)).natAbs.Prime := by
  have hprim := hirr.isPrimitive (by omega : f.natDegree ≠ 0)
  obtain ⟨a, ha, b, rfl⟩ := Polynomial.natDegree_eq_one.mp hdeg
  have ha_pos : 0 < a := by simpa only [leadingCoeff_linear ha] using hpos
  have hcop : IsCoprime b a := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    let d : ℤ := ↑(Int.gcd b a)
    have hda : d ∣ a := Int.gcd_dvd_right b a
    have hdb : d ∣ b := Int.gcd_dvd_left b a
    have hd : C d ∣ C a * X + C b :=
      dvd_add ((C.map_dvd hda).mul_right X) (C.map_dvd hdb)
    simpa [d] using (Int.isUnit_iff_natAbs_eq.mp (hprim d hd))
  let q := a.toNat
  have hq : (q : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have hq_ne : q ≠ 0 := by omega
  obtain ⟨p, hlarge, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (a * (L : ℤ) + b).toNat
      hq_ne (hq.symm ▸ hcop)
  obtain ⟨k, hk⟩ := hmod.symm.dvd
  rw [hq] at hk
  have hthreshold : a * (L : ℤ) + b < (p : ℤ) := by omega
  have hkL : (L : ℤ) ≤ k := by
    by_contra! hlt
    have := mul_lt_mul_of_pos_left hlt ha_pos
    linarith
  refine ⟨k.toNat, by omega, ?_⟩
  have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have heval : a * k + b = (p : ℤ) := by linarith
  simpa [hk_nat, heval] using hprime

end SchinzelWheel

namespace OMA.R_oeis_a158361_R1_H1_R1

open Polynomial SchinzelWheel

/-- One simultaneous prime value for a normalized tuple of at least two linear polynomials. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1 ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ fs, f.natDegree →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

/-- One simultaneous prime value when at least one normalized polynomial is nonlinear. -/
def H2 : Prop :=
  ∀ fs : Finset ℤ[X], (∃ f ∈ fs, 2 ≤ f.natDegree) →
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ fs, f.natDegree →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

theorem normalized_hit (linear : H1) (nonlinear : H2) (fs : Finset ℤ[X])
    (hf : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff)
    (h0 : ∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ fs, f.natDegree →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval 0) :
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime := by
  classical
  by_cases nonlin : ∃ f ∈ fs, 2 ≤ f.natDegree
  · exact nonlinear fs nonlin hf h0
  have deg1 (f) (hm : f ∈ fs) : f.natDegree = 1 := by
    have hpos := natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 1) (hf f hm).1)
    have hlt : ¬ 2 ≤ f.natDegree := fun he => nonlin ⟨f,hm,he⟩
    omega
  by_cases many : 2 ≤ fs.card
  · exact linear fs many (fun f hm => ⟨deg1 f hm,(hf f hm).2⟩) h0
  rcases fs.eq_empty_or_nonempty with he | hn
  · subst fs
    simp
  have hcard : fs.card = 1 := by have := Finset.card_pos.mpr hn; omega
  obtain ⟨f,he⟩ := Finset.card_eq_one.mp hcard
  subst fs
  have hf' := hf f (by simp)
  obtain ⟨n,_,hp⟩ := exists_prime_eval_of_natDegree_eq_one f (deg1 f (by simp)) hf'.2.2 hf'.2.1 0
  exact ⟨n, by simpa using hp⟩

theorem prime_values_of_normalized_translates (fs : Finset ℤ[X])
    (hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ))
    (solve : ∀ t : ℕ, let gs := fs.image (fun f => (Polynomial.comp f (X + C (t : ℤ))))
      (∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ gs, f.natDegree →
        ∀ f ∈ gs, ¬ (q : ℤ) ∣ f.eval 0) →
      ∃ n : ℕ, ∀ f ∈ gs, (f.eval (n : ℤ)).natAbs.Prime) :
    {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨t,ht,hs⟩ := exists_avoiding_small_primes fs hadm (∑ f ∈ fs, f.natDegree) (L+1)
  let gs := fs.image (fun f => (Polynomial.comp f (X + C (t : ℤ))))
  have h0 : ∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ gs, f.natDegree →
      ∀ f ∈ gs, ¬ (q : ℤ) ∣ f.eval 0 := by
    intro q hq hB g hg
    obtain ⟨f,hm,rfl⟩ := Finset.mem_image.mp hg
    rw [translated_eval,zero_add]
    exact hs q hq (by simpa only [gs, translated_image_sum_natDegree] using hB) f hm
  obtain ⟨n,hn⟩ := solve t h0
  refine ⟨n+t,?_,by omega⟩
  intro f hm
  simpa only [translated_eval,Nat.cast_add] using
    hn ((Polynomial.comp f (X + C (t : ℤ)))) (Finset.mem_image_of_mem (fun g => (Polynomial.comp g (X + C (t : ℤ)))) hm)

theorem main : H1 → H2 → OMA.R_oeis_a158361_R1.H1 := by
  intro linear nonlinear fs hf hadm
  exact prime_values_of_normalized_translates fs hadm
    (fun t => normalized_hit linear nonlinear _ (translated_image_properties fs t hf))

theorem nonlinear_prime_values (nonlinear : H2) (fs : Finset ℤ[X])
    (hnl : ∃ f ∈ fs, 2 ≤ f.natDegree)
    (hf : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff)
    (hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ)) :
    {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite := by
  apply prime_values_of_normalized_translates fs hadm
  intro t
  apply nonlinear _ _ (translated_image_properties fs t hf)
  obtain ⟨f,hm,hd⟩ := hnl
  exact ⟨(Polynomial.comp f (X + C (t : ℤ))), Finset.mem_image_of_mem (fun g => (Polynomial.comp g (X + C (t : ℤ)))) hm,
    by simpa only [translated_natDegree] using hd⟩

theorem necessary (old : OMA.R_oeis_a158361_R1.H1) : H1 ∧ H2 := by
  have one (fs : Finset ℤ[X])
      (hf : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff)
      (h0 : ∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ fs, f.natDegree →
        ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval 0) :
      ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime := by
    have hadm := (local_admissibility_iff_bounded (fun f hm => ⟨(hf f hm).1,(hf f hm).2.1⟩)).2
      (fun q hq hB => ⟨0,by simpa only [Nat.cast_zero] using h0 q hq hB⟩)
    exact (old fs hf hadm).nonempty
  constructor
  · intro fs _ hf h0
    apply one fs _ h0
    intro f hm
    have hd := (hf f hm).1
    have hd' := degree_eq_natDegree (show f ≠ 0 by intro he; simp [he] at hd)
    exact ⟨by rw [hd',hd]; rfl,(hf f hm).2⟩
  · intro fs _ hf h0
    exact one fs hf h0

end OMA.R_oeis_a158361_R1_H1_R1


namespace OMA.R_oeis_a158361_R1_H1_R1

open Polynomial SchinzelWheel
open OMA.R_oeis_a158361_R1 (quartic_degree quartic_irreducible quartic_leadingCoeff)

/-- The original sequence only needs the nonlinear branch. A single input, 1,
witnesses every admissibility test up to the total degree five. -/
theorem quartic_prime_pairs_of_nonlinear (h : H2) :
    {p : ℕ | p.Prime ∧ (p^4 + 2^4).Prime}.Infinite := by
  classical
  let g : ℤ[X] := X^4+C 16
  let fs : Finset ℤ[X] := {X,g}
  have dg : g.natDegree = 4 := natDegree_eq_of_degree_eq_some quartic_degree
  have hX : (X : ℤ[X]) ≠ g := by
    intro he
    rw [← he, natDegree_X] at dg
    contradiction
  have hdeg : (∑ f ∈ fs, f.natDegree) = 5 := by simp [fs,hX,dg]
  have hf : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hm
    rcases Finset.mem_insert.mp hm with rfl | hg
    · exact ⟨by simp,irreducible_X,by simp⟩
    · obtain rfl := Finset.mem_singleton.mp hg
      exact ⟨by rw [show g.degree=4 from quartic_degree]; decide,quartic_irreducible,quartic_leadingCoeff⟩
  have hadm := (local_admissibility_iff_bounded (fun f hm => ⟨(hf f hm).1,(hf f hm).2.1⟩)).2 (by
    intro q hq hbound
    rw [hdeg] at hbound
    refine ⟨1, ?_⟩
    intro f hm
    rcases Finset.mem_insert.mp hm with rfl | hg
    · simpa using (show ¬(q:ℤ) ∣ 1 by exact_mod_cast (Nat.Prime.not_dvd_one hq))
    · obtain rfl := Finset.mem_singleton.mp hg
      have h17 : ¬q ∣ 17 := fun hdiv => by
        have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp hdiv
        omega
      have hh : ¬(q:ℤ) ∣ 17 := by exact_mod_cast h17
      simpa [g] using hh)
  have hm := nonlinear_prime_values h fs ⟨g,by simp [fs],by omega⟩ hf hadm
  apply hm.mono
  intro n hn
  change ∀ f ∈ fs, (f.eval (n:ℤ)).natAbs.Prime at hn
  have hq := hn g (by simp [fs])
  have he : g.eval (n:ℤ) = ((n^4+2^4 : ℕ) : ℤ) := by simp [g]
  rw [he,Int.natAbs_natCast] at hq
  exact ⟨by simpa using hn X (by simp [fs]),hq⟩

end OMA.R_oeis_a158361_R1_H1_R1

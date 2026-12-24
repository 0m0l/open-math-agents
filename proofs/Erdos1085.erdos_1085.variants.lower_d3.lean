import FormalConjectures.ErdosProblems.«1085»
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Harmonic.Bounds

namespace OMA.E1085d3
open Filter Finset Real
open scoped EuclideanGeometry Classical Topology

lemma prime_supply : ∀ᶠ q : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p ∧ Odd p) ∧ 2 ≤ ∏ p ∈ S, p ∧ 2 * (∏ p ∈ S, p) ≤ q ∧
    (1 / 6 : ℝ) * log (log q) ≤ ∏ p ∈ S, (1 + 1 / (p : ℝ)) := by
  filter_upwards [eventually_ge_atTop 64] with q hq
  let k := Nat.log 4 q
  have hq0 : q ≠ 0 := by omega
  have hk : 3 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 4) hq0).mpr hq
  have h₂ : 2 ∈ k.primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  let S := k.primesLE.erase 2
  have prime {p} (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (mem_erase.mp hp).2
  refine ⟨S, fun p hp => ⟨prime hp, (prime hp).odd_of_ne_two (mem_erase.mp hp).1⟩, ?_, ?_, ?_⟩
  · exact (by decide : 2 ≤ 3).trans (single_le_prod' (s := S) (f := id) (fun p hp => (prime hp).one_le)
      (mem_erase.mpr ⟨by decide, Nat.mem_primesLE.mpr ⟨hk, Nat.prime_three⟩⟩))
  · exact (k.primesLE.mul_prod_erase id h₂).trans_le ((primorial_le_four_pow _).trans (Nat.pow_log_le_self _ hq0))
  · have hqpos : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hlog := log_lt_log (zero_lt_one.trans hqpos) (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) q : (q : ℝ) < (4 : ℝ) ^ (k + 1))
    rw [log_pow] at hlog
    have hfour : log 4 ≤ ((k + 1 : ℕ) : ℝ) := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      have : 3 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 1)
      linarith
    have loglog := log_le_log (log_pos hqpos) (hlog.le.trans (by rw [sq]; gcongr : ((k + 1 : ℕ) : ℝ) * log 4 ≤ ((k + 1 : ℕ) : ℝ) ^ 2))
    rw [log_pow] at loglog
    have heuler : log ((k + 1 : ℕ) : ℝ) ≤ 2 * ∏ p ∈ k.primesLE, (1 + 1 / (p : ℝ)) := by
      choose sqfree root factor free using Nat.sq_mul_squarefree
      let code (n : ℕ) := (root n, (sqfree n).primeFactors)
      let eval (z : ℕ × Finset ℕ) : ℕ := z.1 ^ 2 * ∏ p ∈ z.2, p
      have dec (n : ℕ) : eval (code n) = n := by simpa only [eval, code, Nat.prod_primeFactors_of_squarefree (free n)] using factor n
      let ds := Icc 1 k; let ps := k.primesLE.powerset
      let wt (z : ℕ × Finset ℕ) : ℝ := ((eval z : ℝ))⁻¹
      have H : log ((k + 1 : ℕ) : ℝ) ≤ ∑ n ∈ ds, wt (code n) := by
        simpa only [ds, wt, dec, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using log_add_one_le_harmonic k
      have embed : ∑ n ∈ ds, wt (code n) ≤ ∑ z ∈ ds ×ˢ ps, wt z := by
        rw [← sum_image (f := wt) (g := code) fun a _ b _ eq => (dec a).symm.trans ((congrArg eval eq).trans (dec b))]
        refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun n hn => ?_) fun _ _ _ => by dsimp [wt]; positivity
        obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
        have hnpos : 0 < (root n) ^ 2 * sqfree n := by rw [factor]; omega
        have hs : 0 < root n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hnpos
        have hq' : 0 < sqfree n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hnpos
        have hsle : root n ≤ n := ((Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_right _ hq')).trans_eq (factor n)
        have hqle : sqfree n ≤ n := (Nat.le_mul_of_pos_left _ (pow_pos hs 2)).trans_eq (factor n)
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hs, hsle.trans hn2⟩, mem_powerset.mpr fun p hp =>
          Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hq' (Nat.dvd_of_mem_primeFactors hp)).trans (hqle.trans hn2), Nat.prime_of_mem_primeFactors hp⟩⟩
      have expand : ∑ z ∈ ds ×ˢ ps, wt z = (∑ a ∈ ds, ((a : ℝ) ^ 2)⁻¹) * ∏ p ∈ k.primesLE, (1 + 1 / (p : ℝ)) := by
        simp only [one_div, prod_one_add, sum_product, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun s _ => by simp [wt, eval, Nat.cast_prod, prod_inv_distrib, mul_comm]
      have hsq : ∀ m : ℕ, ∑ a ∈ Icc 1 m, ((a : ℝ) ^ 2)⁻¹ ≤ 2 - (m : ℝ)⁻¹ := fun m => by
        clear * -
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]; push_cast at *
          by_cases hz : m = 0
          · subst m; norm_num
          have hm : 0 < (m : ℝ) + 1 := by positivity
          have hl : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hz
          have : (((m : ℝ) + 1) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ := by field_simp; nlinarith
          linarith
      refine (H.trans embed).trans ?_; rw [expand]
      exact mul_le_mul_of_nonneg_right ((hsq k).trans (sub_le_self _ (by positivity))) (prod_nonneg fun _ _ => by positivity)
    have hW : (1 + 1 / (2 : ℝ)) * ∏ p ∈ S, (1 + 1 / (p : ℝ)) = ∏ p ∈ k.primesLE, (1 + 1 / (p : ℝ)) := by
      simpa [S] using k.primesLE.mul_prod_erase (fun p : ℕ => (1 + 1 / (p : ℝ))) h₂
    rw [← hW] at heuler; norm_num at loglog heuler ⊢; linarith

abbrev Sol (R : Type*) [CommRing R] := {v : Fin 3 → R // ∑ i, (v i) ^ 2 = -1}

lemma local_card (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) : Nat.card (Sol (ZMod p)) = p * (p + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0; rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hodd ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  let K := ZMod p
  change (2 : K) ≠ 0 at ht
  let Hyp := {t : K × K × K // t.1 * t.2.1 = t.2.2 ^ 2 - 1}
  let hypParam : ((Kˣ × K) ⊕ (Bool × K)) → Hyp
    | .inl (a, c) => ⟨(a, (c ^ 2 - 1) / a, c), by simp [field]⟩
    | .inr (b, y) => ⟨(0, y, if b then 1 else -1), by cases b <;> norm_num⟩
  have hdiff : (1 : K) ≠ -1 := fun h => ht (by linear_combination h)
  have hbij1 : Function.Bijective hypParam := by
    refine ⟨?_, ?_⟩
    · rintro (⟨a, c⟩ | ⟨i, b⟩) (⟨d, f⟩ | ⟨j, e⟩) he
      · have h := congrArg Subtype.val he; simp only [hypParam, Prod.mk.injEq] at h
        exact congrArg Sum.inl (Prod.ext (Units.ext h.1) h.2.2)
      · exact (a.ne_zero (congrArg (fun t : Hyp => t.val.1) he)).elim
      · exact (d.ne_zero (congrArg (fun t : Hyp => t.val.1) he).symm).elim
      · have h := congrArg Subtype.val he; cases i <;> cases j <;> simp_all [hypParam, hdiff.symm]
    · rintro ⟨⟨a, b, c⟩, he⟩; change a * b = c ^ 2 - 1 at he
      by_cases ha : a = 0
      · subst a
        rcases mul_eq_zero.mp (by linear_combination -he : (c - 1) * (c + 1) = 0) with hc | hc
        · refine ⟨.inr (true, b), ?_⟩
          have : c = 1 := by linear_combination hc
          subst this; rfl
        · refine ⟨.inr (false, b), ?_⟩
          have : c = -1 := by linear_combination hc
          subst this; rfl
      · refine ⟨.inl (Units.mk0 a ha, c), Subtype.ext ?_⟩
        simp only [hypParam, Units.val_mk0, Prod.mk.injEq, true_and, and_true]
        exact (div_eq_iff ha).mpr (by linear_combination -he)
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  let unroll (t : Hyp) : Sol K := ⟨![a * ((t.1.2.1 - t.1.1) / 2) - b * t.1.2.2, b * ((t.1.2.1 - t.1.1) / 2) + a * t.1.2.2, (t.1.1 + t.1.2.1) / 2], by
    rw [Fin.sum_univ_three]; change (a * ((t.1.2.1 - t.1.1) / 2) - b * t.1.2.2) ^ 2 + (b * ((t.1.2.1 - t.1.1) / 2) + a * t.1.2.2) ^ 2 + ((t.1.1 + t.1.2.1) / 2) ^ 2 = -1
    field_simp; linear_combination ((t.1.2.1 - t.1.1) ^ 2 + 4 * t.1.2.2 ^ 2) * hab + 4 * t.2⟩
  let inv (v : Sol K) : Hyp := ⟨(v.1 2 + a * v.1 0 + b * v.1 1, v.1 2 - a * v.1 0 - b * v.1 1, b * v.1 0 - a * v.1 1), by
    have hv : v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = -1 := by simpa [Fin.sum_univ_three] using v.2
    linear_combination hv - (v.1 0 ^ 2 + v.1 1 ^ 2) * hab⟩
  have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ ht
  have hbij2 : Function.Bijective unroll := Function.bijective_iff_has_inverse.mpr ⟨inv, fun ⟨⟨A, B, v⟩, hn⟩ => by
    apply Subtype.ext; simp [inv, unroll, Prod.ext_iff, Matrix.cons_val]
    refine ⟨by field_simp [ht]; linear_combination (B - A) * 2⁻¹ * hab + A * h2,
      by field_simp [ht]; linear_combination (A - B) * 2⁻¹ * hab + B * h2,
      by field_simp [ht]; linear_combination -2 * v * hab⟩, fun v => by
    apply Subtype.ext; funext i; fin_cases i
    · simp [inv, unroll]; field_simp [ht]; linear_combination -2 * (v.1 0) * hab
    · simp [inv, unroll]; field_simp [ht]; linear_combination -2 * (v.1 1) * hab
    · simp [inv, unroll]; rw [div_eq_mul_inv]; linear_combination (v.1 2) * h2⟩
  have e := Equiv.ofBijective _ (hbij2.comp hbij1)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [K, Fintype.card_sum, Fintype.card_prod, ZMod.card_units, ZMod.card, Fintype.card_bool]
  have := hp.pos; have h := Nat.sub_add_cancel (by omega : 1 ≤ p)
  nlinarith [congrArg (fun x : ℕ => x * p) h]

lemma three_squares (S : Finset ℕ) (q : ℕ) (hp : ∀ p ∈ S, p.Prime ∧ Odd p)
    (hM : 2 ≤ ∏ p ∈ S, p) (hsize : 2 * (∏ p ∈ S, p) ≤ q) :
    ∃ r : ℕ, 0 < r ∧ ∃ D : Finset (Fin 3 → ℕ),
      (q : ℝ) * (∏ p ∈ S, (1 + 1 / (p : ℝ))) ≤ 32 * (D.card : ℝ) ∧
      ∀ d ∈ D, (∀ i, d i < q) ∧ ∑ i, (d i) ^ 2 = r := by
  let M := ∏ p ∈ S, p; let R := ∏ p ∈ S, (p + 1)
  change 2 ≤ M at hM; change 2 * M ≤ q at hsize
  have hMp : 0 < M := by omega
  have hqp : 0 < q := by omega
  have hcrt : Nat.card (Sol (ZMod M)) = M * R := by
    change Nat.card (Sol (ZMod (∏ p ∈ S, p))) = (∏ p ∈ S, p) * ∏ p ∈ S, (p + 1)
    clear hM hsize hMp M R
    induction S using Finset.induction with
    | empty =>
      simp only [prod_empty, one_mul]
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨0, Subsingleton.elim ..⟩⟩⟩
    | @insert p S hnot ih =>
      have hp' := (hp p (mem_insert_self ..)).1
      have hS := fun x hx => hp x (mem_insert_of_mem hx)
      have hc : p.Coprime (∏ x ∈ S, x) := hp'.coprime_iff_not_dvd.mpr fun h =>
        let ⟨x, hx, hd⟩ := (hp'.prime.dvd_finsetProd_iff id).mp h
        hnot ((Nat.prime_dvd_prime_iff_eq hp' (hS _ hx).1).mp hd ▸ hx)
      let e1 : Sol (ZMod (p * ∏ x ∈ S, x)) ≃ Sol (ZMod p × ZMod (∏ x ∈ S, x)) :=
        let e := ZMod.chineseRemainder hc
        { toFun := fun v => ⟨fun i => e (v.val i), by simpa using congrArg e v.property⟩
          invFun := fun v => ⟨fun i => e.symm (v.val i), by simpa using congrArg e.symm v.property⟩
          left_inv := fun v => Subtype.ext <| funext fun i => e.symm_apply_apply (v.val i)
          right_inv := fun v => Subtype.ext <| funext fun i => e.apply_symm_apply (v.val i) }
      let e2 : Sol (ZMod p × ZMod (∏ x ∈ S, x)) ≃ Sol (ZMod p) × Sol (ZMod (∏ x ∈ S, x)) :=
        { toFun := fun v => (⟨fun i => (v.val i).1, by simpa [Fin.sum_univ_three] using congrArg Prod.fst v.property⟩,
            ⟨fun i => (v.val i).2, by simpa [Fin.sum_univ_three] using congrArg Prod.snd v.property⟩)
          invFun := fun v => ⟨fun i => (v.1.val i, v.2.val i), Prod.ext (by simpa [Fin.sum_univ_three] using v.1.property)
            (by simpa [Fin.sum_univ_three] using v.2.property)⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [prod_insert hnot, prod_insert hnot, Nat.card_congr (e1.trans e2), Nat.card_prod,
        local_card p hp' (by have := (hp p (mem_insert_self ..)).2; rintro rfl; norm_num at this), ih hS]; ring
  have : NeZero M := ⟨hMp.ne'⟩
  let f (i : Sol (ZMod M) × (Fin 3 → Fin (q / M))) (k : Fin 3) := (i.1.val k).val + M * (i.2 k).val
  have hinj : Function.Injective f := fun ⟨a, i⟩ ⟨b, j⟩ h => by
    have hv (k : Fin 3) : a.val k = b.val k := by simpa [f] using congrArg (fun n : ℕ => (n : ZMod M)) (congrFun h k)
    have hij (k : Fin 3) : i k = j k := by
      have h' := congrFun h k; dsimp only [f] at h'; rw [hv k] at h'
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hMp (Nat.add_left_cancel h'))
    exact Prod.ext (Subtype.ext (funext hv)) (funext hij)
  let T := univ.image f
  have hTcard : T.card = (q / M) ^ 3 * (M * R) := by
    rw [card_image_of_injective _ hinj, card_univ, ← hcrt]; simp [Nat.card_eq_fintype_card, mul_comm]
  have hT : ∀ v ∈ T, (∀ i, v i < q) ∧ M ∣ (∑ i, (v i) ^ 2) + 1 := fun v hv => by
    obtain ⟨⟨a, i⟩, _, rfl⟩ := mem_image.mp hv
    refine ⟨fun k => ?_, (ZMod.natCast_eq_zero_iff ..).mp (by simp [f, a.property])⟩
    have := (a.val k).val_lt; have := (i k).isLt
    exact (by dsimp [f]; rw [Nat.mul_add]; omega : f (a, i) k < M * ((i k).val + 1)).trans_le
      ((Nat.mul_le_mul_left _ (i k).isLt).trans (Nat.mul_div_le _ _))
  let keys := Icc 1 (3 * q ^ 2 / M)
  let key (v : Fin 3 → ℕ) := ((∑ i, (v i) ^ 2) + 1) / M
  let fiber (n : ℕ) := T.filter fun v => key v = n
  have hK : 1 ≤ 3 * q ^ 2 / M := (Nat.le_div_iff_mul_le hMp).mpr (by nlinarith)
  obtain ⟨k, hk, hmax⟩ := exists_max_image keys (fun t => (fiber t).card) ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  have maps : (T : Set _).MapsTo key keys := fun v hv => by
    obtain ⟨h, dvd⟩ := hT v hv
    have hle (i : Fin 3) : (v i) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left (h i) (by decide)
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hMp).mpr (by simpa using Nat.le_of_dvd (by omega : 0 < (∑ i, (v i) ^ 2) + 1) dvd),
      Nat.div_le_div_right ?_⟩
    simp only [Fin.sum_univ_three]; have := hle 0; have := hle 1; have := hle 2; omega
  have hD : (q / M) ^ 3 * (M * R) ≤ (3 * q ^ 2 / M) * (fiber k).card := by
    rw [← hTcard, card_eq_sum_card_fiberwise maps]
    exact (sum_le_sum fun t ht => hmax t ht).trans_eq (by simp [keys, Nat.card_Icc])
  have hkm' : M ≤ k * M := by simpa using Nat.mul_le_mul_right M (mem_Icc.mp hk).1
  have scaled : q ≤ 2 * M * (q / M) := by
    have := Nat.mul_le_mul_left M ((Nat.le_div_iff_mul_le hMp).mpr (by omega) : 1 ≤ q / M)
    have := Nat.mod_add_div q M; have := Nat.mod_lt q hMp; nlinarith
  have hnat : (q ^ 2 * M) * (q * R) ≤ (q ^ 2 * M) * (24 * M * (fiber k).card) := calc
    _ = q ^ 3 * (M * R) := by ring
    _ ≤ (2 * M * (q / M)) ^ 3 * (M * R) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scaled _)
    _ = 8 * M ^ 3 * ((q / M) ^ 3 * (M * R)) := by ring
    _ ≤ 8 * M ^ 3 * ((3 * q ^ 2 / M) * (fiber k).card) := Nat.mul_le_mul_left _ hD
    _ = (8 * M ^ 2 * (fiber k).card) * ((3 * q ^ 2 / M) * M) := by ring
    _ ≤ (8 * M ^ 2 * (fiber k).card) * (3 * q ^ 2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ M)
    _ = _ := by ring
  have coarser : (q : ℝ) * R ≤ 24 * (M : ℝ) * (fiber k).card := by exact_mod_cast Nat.le_of_mul_le_mul_left hnat (by positivity)
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hMp
  have ratio : (∏ p ∈ S, (1 + 1 / (p : ℝ))) = (R : ℝ) / M := by
    simp only [R, M, Nat.cast_prod, Nat.cast_add, Nat.cast_one, ← prod_div_distrib]
    refine prod_congr rfl fun p h => ?_
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p h).1.ne_zero
    field_simp
  refine ⟨k * M - 1, by omega, fiber k, ?_, fun v hv => ?_⟩
  · rw [ratio, mul_div_assoc']; exact (div_le_iff₀ hMr).mpr (by nlinarith [mul_nonneg hMr.le (Nat.cast_nonneg (fiber k).card : 0 ≤ ((fiber k).card : ℝ))])
  · obtain ⟨hv, he⟩ := mem_filter.mp hv; obtain ⟨hbox, hd⟩ := hT v hv
    have hu := Nat.div_mul_cancel hd; change ((∑ i, (v i) ^ 2) + 1) / M = k at he; rw [he] at hu
    exact ⟨hbox, by omega⟩

lemma grid3d (q n r : ℕ) (hr : 0 < r) (hsize : (2 * q) ^ 3 ≤ n) (D : Finset (Fin 3 → ℕ))
    (hd : ∀ d ∈ D, (∀ i, d i < q) ∧ ∑ i, d i ^ 2 = r) : q ^ 3 * D.card ≤ 2 * Erdos1085.f 3 n := by
  let t := sqrt (r : ℝ)
  have ht : t ≠ 0 := (sqrt_pos.mpr (by exact_mod_cast hr)).ne'
  let pt (v : Fin 3 → ℕ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => (v i : ℝ) / t
  have pt_inj : Function.Injective pt := fun v w he => funext fun i => by
    have hi : (v i : ℝ) / t = (w i : ℝ) / t := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) he
    exact_mod_cast (div_left_inj' ht).mp hi
  let B (s : ℕ) := Fintype.piFinset fun _ : Fin 3 => range s
  have bc (s : ℕ) : (B s).card = s ^ 3 := by simp [B]
  obtain ⟨Q, sub, hQ⟩ := Infinite.exists_superset_card_eq ((B (2 * q)).image pt) n (card_image_le.trans ((bc _).le.trans hsize))
  let U := Q.sym2.filter fun e => dist e.out.1 e.out.2 = 1
  let ordered (e : Sym2 (EuclideanSpace ℝ (Fin 3))) : Finset _ := {e.out, e.out.swap}
  let enc (pd : (Fin 3 → ℕ) × (Fin 3 → ℕ)) := (pt pd.1, pt (pd.1 + pd.2))
  have inject : Function.Injective enc := fun ⟨p, d⟩ ⟨q', e⟩ he => by
    have hx : p = q' := pt_inj (congrArg Prod.fst he)
    have hy : p + d = q' + e := pt_inj (congrArg Prod.snd he)
    subst q'; exact Prod.ext rfl (add_left_cancel hy)
  have send : ∀ pd ∈ B q ×ˢ D, enc pd ∈ U.biUnion ordered := fun ⟨p, d⟩ hpd => by
    obtain ⟨hp, hD⟩ := mem_product.mp hpd; obtain ⟨hb, hn⟩ := hd d hD
    have hbi (i : Fin 3) : p i < q := mem_range.mp (Fintype.mem_piFinset.mp hp i)
    have ha : pt p ∈ Q := sub (mem_image.mpr ⟨p, Fintype.mem_piFinset.mpr fun i => mem_range.mpr (by have := hbi i; omega), rfl⟩)
    have hb' : pt (p + d) ∈ Q := sub (mem_image.mpr ⟨p + d, Fintype.mem_piFinset.mpr fun i => mem_range.mpr (by change p i + d i < 2 * q; have := hb i; have := hbi i; omega), rfl⟩)
    have hdist : dist (pt p) (pt (p + d)) = 1 := by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i, (d i : ℝ) ^ 2 = r := by exact_mod_cast hn
      refine (sqrt_eq_iff_eq_sq (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).mpr ?_
      have term (i : Fin 3) : dist (pt p i) (pt (p + d) i) ^ 2 = (d i : ℝ) ^ 2 / t ^ 2 := by
        change dist ((p i : ℝ) / t) ((((p i + d i) : ℕ) : ℝ) / t) ^ 2 = _
        rw [Real.dist_eq, sq_abs, Nat.cast_add, add_div]; ring
      simp_rw [term]; rw [← sum_div, hsum, sq_sqrt (by positivity : (0 : ℝ) ≤ r)]; field_simp
    let e := Sym2.mk (pt p) (pt (p + d))
    have he : Sym2.mk e.out.1 e.out.2 = Sym2.mk (pt p) (pt (p + d)) := e.out_eq
    have cases := Sym2.eq_iff.mp he
    refine mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha, hb'⟩, ?_⟩, ?_⟩
    · rcases cases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all [dist_comm]
    · rcases cases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mem_insert.mpr (Or.inl (Prod.ext h₁ h₂).symm)
      · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext h₂.symm h₁.symm))
  have lower := card_le_card_of_injOn enc send inject.injOn; rw [card_product, bc] at lower
  have upper : (U.biUnion ordered).card ≤ (unitDistNum Q) * 2 :=
    card_biUnion_le.trans ((sum_le_sum fun _ _ => card_le_two).trans_eq (by simp [U, unitDistNum]))
  have hQle : unitDistNum Q ≤ Erdos1085.f 3 n := by
    unfold Erdos1085.f
    refine le_ciSup₂ (f := fun (T : Finset (EuclideanSpace ℝ (Fin 3))) (_ : T.card = n) => unitDistNum T) ⟨n.choose 2, fun k hk => ?_⟩ Q hQ
    rcases Set.mem_iUnion.mp hk with ⟨T, h⟩; obtain ⟨hc, rfl⟩ := Set.mem_range.mp h
    simpa only [hc] using unitDistNum_le_choose_two T
  omega

theorem main : type_of% @Erdos1085.erdos_1085.variants.lower_d3 := by
  let R (n : ℕ) := (n : ℝ) ^ ((1 : ℝ) / 3)
  let Q (n : ℕ) := ⌊R n / 2⌋₊
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop := tendsto_nat_floor_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hR)
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hQ)
  refine Asymptotics.IsBigO.of_bound (32768 / (1 / 6)) ?_
  filter_upwards [hQ.eventually prime_supply, hQ.eventually_ge_atTop 4,
    (tendsto_log_atTop.comp hlog).eventually_ge_atTop (log 6), hlog.eventually_ge_atTop 1,
    eventually_ge_atTop 3, (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n hsup hq hllq hlq hn hlogn
  let q := Q n
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hRpos : 0 ≤ R n := by dsimp [R]; positivity
  have hR3 : R n ^ 3 = n := by dsimp [R]; rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have lo : (q : ℝ) ≤ R n / 2 := Nat.floor_le (by positivity)
  have hi : R n / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsize : (2 * q) ^ 3 ≤ n := by exact_mod_cast (pow_le_pow_left₀ (by positivity) (by linarith : 2 * (q : ℝ) ≤ R n) 3).trans hR3.le
  have hrb : R n ≤ 4 * (q : ℝ) := by linarith
  have hln := log_le_log (by positivity : 0 < (n : ℝ)) (hR3.ge.trans (pow_le_pow_left₀ hRpos hrb 3))
  rw [log_pow, log_mul (by norm_num) hqp.ne'] at hln; norm_num only [Nat.cast_ofNat] at hln
  have hl4 := log_le_log (by norm_num : (0 : ℝ) < 4) hq4
  have hlgn := log_le_log (log_pos hn1) (by linarith : log (n : ℝ) ≤ 6 * log (q : ℝ))
  change 1 ≤ log (q : ℝ) at hlq; rw [log_mul (by norm_num) (by linarith)] at hlgn
  change log 6 ≤ log (log (q : ℝ)) at hllq
  have hcompare : log (log (n : ℝ)) ≤ 2 * log (log (q : ℝ)) := by linarith
  have hnlog : 0 ≤ log (log (n : ℝ)) := log_nonneg hlogn
  have hR4 : (n : ℝ) ^ (4 / 3 : ℝ) = R n ^ 4 := by dsimp [R]; rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  obtain ⟨S, hp, hM, hMs, hprod⟩ := hsup
  obtain ⟨r, hr, D, hD, hds⟩ := three_squares S q hp hM hMs
  have hgr : (q : ℝ) ^ 3 * D.card ≤ 2 * (Erdos1085.f 3 n : ℝ) := by exact_mod_cast grid3d q n r hr hsize D hds
  have hg : (1 / 6 : ℝ) * log (log (q : ℝ)) * (q : ℝ) ^ 4 ≤ 64 * (Erdos1085.f 3 n : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (q : ℝ) ^ 4),
      mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (q : ℝ) ^ 3), hgr]
  change ‖(n : ℝ) ^ (4 / 3 : ℝ) * log (log (n : ℝ))‖ ≤ (32768 / (1 / 6)) * ‖(Erdos1085.f 3 n : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnlog), abs_of_nonneg (Nat.cast_nonneg _), hR4]
  have hprod' := mul_le_mul (pow_le_pow_left₀ hRpos hrb 4) hcompare hnlog (by positivity)
  nlinarith only [hprod', hg]

end OMA.E1085d3

theorem OMA.solution : type_of% @Erdos1085.erdos_1085.variants.lower_d3 := OMA.E1085d3.main

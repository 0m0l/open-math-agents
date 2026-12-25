import OMAStatements.S_mo_485468
import Mathlib

namespace OMA.P_mo_485468

open OMA.S_mo_485468

private lemma term_ge_half {k : ℕ} (hk : 2 ≤ k) : (1 : ℚ) / 2 ≤ 1 - 1 / (k : ℚ) := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (1 : ℚ) / k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℚ) < 2), one_mul, one_mul]
    exact_mod_cast hk
  linarith

private lemma rhFactor_eq (g0 : ℕ) (m : List ℕ) :
    rhFactor g0 m = 2 * (g0 : ℚ) - 2 + (m.map (fun k : ℕ => (1 : ℚ) - (k : ℚ)⁻¹)).sum := by
  unfold rhFactor
  congr 1
  induction m with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, one_div] at ih ⊢
    exact congrArg _ ih

private lemma list_sum_ge_half_len (m : List ℕ) (hge : ∀ k ∈ m, 2 ≤ k) :
    (m.length : ℚ) / 2 ≤ (m.map (fun k : ℕ => (1 : ℚ) - (k : ℚ)⁻¹)).sum := by
  induction m with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have ha : (1 : ℚ) / 2 ≤ 1 - ((a : ℚ))⁻¹ := by
      simpa only [one_div] using term_ge_half (hge a (List.mem_cons_self ..))
    have ht := ih (fun k hk => hge k (List.mem_cons_of_mem a hk))
    have hlen : ((t.length : ℚ) + 1) / 2 = (t.length : ℚ) / 2 + 1 / 2 := by ring
    linarith

private lemma list_sum_pos_of_ne_nil (m : List ℕ) (hm : m ≠ []) (hge : ∀ k ∈ m, 2 ≤ k) :
    (1 : ℚ) / 2 ≤ (m.map (fun k : ℕ => (1 : ℚ) - (k : ℚ)⁻¹)).sum := by
  have hlen : (1 : ℚ) ≤ m.length := by exact_mod_cast List.length_pos_iff.mpr hm
  have := list_sum_ge_half_len m hge
  linarith

private lemma inv_le_inv_q {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b : ℚ))⁻¹ ≤ ((a : ℚ))⁻¹ := by
  have hpa : (0 : ℚ) < a := by exact_mod_cast ha
  have hpb : (0 : ℚ) < b := by exact_mod_cast (lt_of_lt_of_le ha hab)
  have h := div_le_div_iff₀ hpb hpa |>.mpr (show (1 : ℚ) * a ≤ 1 * b by rw [one_mul, one_mul]; exact_mod_cast hab)
  simpa only [one_div] using h

private lemma hurwitz_factor (g0 : ℕ) (m : List ℕ) (hsort : m.Pairwise (· ≤ ·))
    (hge : ∀ k ∈ m, 2 ≤ k) (hpos : 0 < rhFactor g0 m) :
    (1 : ℚ) / 42 ≤ rhFactor g0 m ∧ (rhFactor g0 m = 1 / 42 ↔ g0 = 0 ∧ m = [2, 3, 7]) := by
  rw [rhFactor_eq] at hpos ⊢
  have hrev : (g0 = 0 ∧ m = [2, 3, 7]) →
      2 * (g0 : ℚ) - 2 + (m.map (fun k : ℕ => (1 : ℚ) - (k : ℚ)⁻¹)).sum = 1 / 42 := by
    rintro ⟨rfl, rfl⟩; norm_num
  refine ⟨?_, ⟨?_, hrev⟩⟩
  · by_cases hg2 : 2 ≤ g0
    · have hsum := list_sum_ge_half_len m hge
      have h0 : (0 : ℚ) ≤ (m.length : ℚ) / 2 := by positivity
      have hgq : (2 : ℚ) ≤ g0 := by exact_mod_cast hg2
      linarith
    · by_cases hg1 : g0 = 1
      · subst hg1
        have hm : m ≠ [] := by intro h; subst h; simp at hpos
        have hsum := list_sum_pos_of_ne_nil m hm hge
        norm_num at hpos ⊢; linarith
      · have hg0 : g0 = 0 := by omega
        subst hg0
        norm_num at hpos ⊢
        have hlen_ge3 : 3 ≤ m.length := by
          match m with
          | [] => norm_num at hpos
          | [a] =>
            simp at hpos
            have : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
            linarith
          | [a, b] =>
            simp at hpos
            have ha0 : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
            have hb0 : (0 : ℚ) ≤ ((b : ℚ))⁻¹ := by positivity
            linarith
          | _ :: _ :: _ :: _ => simp
        by_cases hlen5 : 5 ≤ m.length
        · have hsum := list_sum_ge_half_len m hge
          have hlq : (5 : ℚ) ≤ m.length := by exact_mod_cast hlen5
          linarith
        · match m with
          | [a, b, c, d] =>
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
            have ha : 2 ≤ a := hge a (by simp)
            have hb : 2 ≤ b := hge b (by simp)
            have hc : 2 ≤ c := hge c (by simp)
            have hd : 2 ≤ d := hge d (by simp)
            simp at hpos ⊢
            by_cases h2222 : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2
            · rcases h2222 with ⟨rfl, rfl, rfl, rfl⟩; norm_num at hpos
            · have hd3 : 3 ≤ d := by omega
              have hia := inv_le_inv_q (by norm_num : 0 < 2) ha
              have hib := inv_le_inv_q (by norm_num : 0 < 2) hb
              have hic := inv_le_inv_q (by norm_num : 0 < 2) hc
              have hid := inv_le_inv_q (by norm_num : 0 < 3) hd3
              norm_num at hia hib hic hid
              linarith
          | [a, b, c] =>
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
            have ha : 2 ≤ a := hge a (by simp)
            have hb : 2 ≤ b := hge b (by simp)
            have hc : 2 ≤ c := hge c (by simp)
            simp at hpos ⊢
            by_cases ha3 : 3 ≤ a
            · have hia := inv_le_inv_q (by norm_num : 0 < 3) ha3
              have hib := inv_le_inv_q (by norm_num : 0 < 3) (le_trans ha3 hsort.1.1)
              have hic := inv_le_inv_q (by norm_num : 0 < 3) (le_trans ha3 hsort.1.2)
              by_cases h333 : a = 3 ∧ b = 3 ∧ c = 3
              · rcases h333 with ⟨rfl, rfl, rfl⟩; norm_num at hpos
              · have hc4 : 4 ≤ c := by omega
                have hic4 := inv_le_inv_q (by norm_num : 0 < 4) hc4
                norm_num at hia hib hic4
                linarith
            · have ha2 : a = 2 := by omega
              subst ha2
              by_cases hb4 : 4 ≤ b
              · have hib := inv_le_inv_q (by norm_num : 0 < 4) hb4
                by_cases h44 : b = 4 ∧ c = 4
                · rcases h44 with ⟨rfl, rfl⟩; norm_num at hpos
                · have hc5 : 5 ≤ c := by omega
                  have hic := inv_le_inv_q (by norm_num : 0 < 5) hc5
                  norm_num at hib hic
                  linarith
              · by_cases hb3 : b = 3
                · subst hb3
                  have hc7 : 7 ≤ c := by
                    by_contra hlt
                    have : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
                    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hpos
                  have hic := inv_le_inv_q (by norm_num : 0 < 7) hc7
                  norm_num at hic
                  linarith
                · have hb2 : b = 2 := by omega
                  subst hb2
                  have hcp : (0 : ℚ) ≤ ((c : ℚ))⁻¹ := by positivity
                  norm_num at hpos; linarith
          | [] => simp at hlen_ge3
          | [_] => simp at hlen_ge3
          | [_, _] => simp at hlen_ge3
          | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen5
  · intro heq
    have hg0 : g0 = 0 := by
      by_contra hne
      have hg1 : 1 ≤ g0 := by omega
      by_cases hg2 : 2 ≤ g0
      · have hsum := list_sum_ge_half_len m hge
        have h0 : (0 : ℚ) ≤ (m.length : ℚ) / 2 := by positivity
        have hgq : (2 : ℚ) ≤ g0 := by exact_mod_cast hg2
        linarith
      · have : g0 = 1 := by omega
        subst this
        have hm : m ≠ [] := by intro h; subst h; simp at heq
        have hsum := list_sum_pos_of_ne_nil m hm hge
        norm_num at heq; linarith
    subst hg0
    refine ⟨rfl, ?_⟩
    norm_num at heq
    have hlen3 : m.length = 3 := by
      by_contra hne
      by_cases hlt : m.length < 3
      · match m with
        | [] => norm_num at heq
        | [a] =>
          simp at heq
          have : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
          linarith
        | [a, b] =>
          simp at heq
          have : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
          have : (0 : ℚ) ≤ ((b : ℚ))⁻¹ := by positivity
          linarith
      · by_cases h5 : 5 ≤ m.length
        · have hsum := list_sum_ge_half_len m hge
          have hlq : (5 : ℚ) ≤ m.length := by exact_mod_cast h5
          linarith
        · match m with
          | [a, b, c, d] =>
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
            have ha : 2 ≤ a := hge a (by simp)
            have hb : 2 ≤ b := hge b (by simp)
            have hc : 2 ≤ c := hge c (by simp)
            have hd : 2 ≤ d := hge d (by simp)
            simp at heq
            by_cases h2 : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2
            · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩; norm_num at heq
            · have hd3 : 3 ≤ d := by omega
              have hia := inv_le_inv_q (by norm_num : 0 < 2) ha
              have hib := inv_le_inv_q (by norm_num : 0 < 2) hb
              have hic := inv_le_inv_q (by norm_num : 0 < 2) hc
              have hid := inv_le_inv_q (by norm_num : 0 < 3) hd3
              norm_num at hia hib hic hid
              linarith
          | [] => simp at hlt
          | [_] => simp at hlt
          | [_, _] => simp at hlt
          | [_, _, _] => simp at hne
          | _ :: _ :: _ :: _ :: _ :: _ => simp at h5
    match m with
    | [] => simp at hlen3
    | [_] => simp at hlen3
    | [_, _] => simp at hlen3
    | _ :: _ :: _ :: _ :: _ => simp at hlen3
    | [a, b, c] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
      have ha : 2 ≤ a := hge a (by simp)
      have hb : 2 ≤ b := hge b (by simp)
      have hc : 2 ≤ c := hge c (by simp)
      simp at heq
      have ha2 : a = 2 := by
        by_contra hne
        have ha3 : 3 ≤ a := by omega
        have hia := inv_le_inv_q (by norm_num : 0 < 3) ha3
        have hib := inv_le_inv_q (by norm_num : 0 < 3) (le_trans ha3 hsort.1.1)
        by_cases h3 : a = 3 ∧ b = 3 ∧ c = 3
        · rcases h3 with ⟨rfl, rfl, rfl⟩; norm_num at heq
        · have hc4 : 4 ≤ c := by omega
          have hic4 := inv_le_inv_q (by norm_num : 0 < 4) hc4
          norm_num at hia hib hic4
          linarith
      subst ha2
      have hb3 : b = 3 := by
        by_contra hne
        by_cases hb4 : 4 ≤ b
        · have hib := inv_le_inv_q (by norm_num : 0 < 4) hb4
          by_cases h44 : b = 4 ∧ c = 4
          · rcases h44 with ⟨rfl, rfl⟩; norm_num at heq
          · have hc5 : 5 ≤ c := by omega
            have hic := inv_le_inv_q (by norm_num : 0 < 5) hc5
            norm_num at hib hic
            linarith
        · have hb2 : b = 2 := by omega
          subst hb2
          have hcp : (0 : ℚ) ≤ ((c : ℚ))⁻¹ := by positivity
          norm_num at heq; linarith
      subst hb3
      have hc7 : c = 7 := by
        have h1 : ((c : ℚ))⁻¹ = 1 / 7 := by norm_num at heq; linarith
        have hcp : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
        have : (c : ℚ) = 7 := by field_simp at h1; linarith
        exact_mod_cast this
      subst hc7; rfl

private lemma klein_smooth (x y z : ℂ)
    (h1 : 3 * x ^ 2 * y + z ^ 3 = 0) (h2 : x ^ 3 + 3 * y ^ 2 * z = 0)
    (h3 : y ^ 3 + 3 * z ^ 2 * x = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases hx : x = 0
  · subst hx
    have hz : z = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h1)
    have hy : y = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h3)
    exact ⟨rfl, hy, hz⟩
  · by_cases hy : y = 0
    · subst hy
      have hz : z = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h1)
      have hx0 : x = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h2)
      exact absurd hx0 hx
    · by_cases hz : z = 0
      · subst hz
        have hx0 : x = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h2)
        exact absurd hx0 hx
      · exfalso
        have e1 : 3 * (x ^ 3 * y) = -(z ^ 3 * x) := by linear_combination x * h1
        have e2 : 3 * (y ^ 3 * z) = -(x ^ 3 * y) := by linear_combination y * h2
        have e3 : 3 * (z ^ 3 * x) = -(y ^ 3 * z) := by linear_combination z * h3
        have hprod : (28 : ℂ) * (x ^ 4 * y ^ 4 * z ^ 4) = 0 := by
          have : (3 * (x ^ 3 * y)) * (3 * (y ^ 3 * z)) * (3 * (z ^ 3 * x)) =
              (-(z ^ 3 * x)) * (-(x ^ 3 * y)) * (-(y ^ 3 * z)) := by rw [e1, e2, e3]
          linear_combination this
        have hxyz : x ^ 4 * y ^ 4 * z ^ 4 = 0 :=
          (mul_eq_zero.mp hprod).resolve_left (by norm_num)
        rcases mul_eq_zero.mp hxyz with hxy | hz4
        · rcases mul_eq_zero.mp hxy with hx4 | hy4
          · exact hx (eq_zero_of_pow_eq_zero (n := 4) hx4)
          · exact hy (eq_zero_of_pow_eq_zero (n := 4) hy4)
        · exact hz (eq_zero_of_pow_eq_zero (n := 4) hz4)

private lemma cos7Poly_irred_and_roots :
    Irreducible cos7Poly ∧ ∃ r1 r2 r3 : ℝ, r1 < r2 ∧ r2 < r3 ∧ -2 < r1 ∧ r3 < 2 ∧
      r1 ^ 3 + r1 ^ 2 - 2 * r1 - 1 = 0 ∧ r2 ^ 3 + r2 ^ 2 - 2 * r2 - 1 = 0 ∧
      r3 ^ 3 + r3 ^ 2 - 2 * r3 - 1 = 0 := by
  constructor
  · let pZ : Polynomial ℤ :=
      Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1
    have hmap : pZ.map (Int.castRingHom ℚ) = cos7Poly := by
      simp [pZ, cos7Poly, map_ofNat]
    have hdeg : pZ.natDegree = 3 := by
      unfold pZ
      compute_degree!
    have hmonic : pZ.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      unfold pZ
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    have hirrZ : Irreducible pZ := by
      have hnu : ¬ IsUnit pZ := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      refine ⟨hnu, fun a b hab => ?_⟩
      by_contra hboth; push Not at hboth
      have ha_deg : 0 < a.natDegree := by
        by_contra h0; push Not at h0
        have ha0 : a.natDegree = 0 := by omega
        have hac := Polynomial.eq_C_of_natDegree_eq_zero ha0
        rw [hac] at hab
        have hlc : a.coeff 0 * b.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hab
          rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at this
          exact this.symm
        have haunit : IsUnit (a.coeff 0) := IsUnit.of_mul_eq_one _ hlc
        exact hboth.1 (hac ▸ haunit.map Polynomial.C)
      have hb_deg : 0 < b.natDegree := by
        by_contra h0; push Not at h0
        have hb0 : b.natDegree = 0 := by omega
        have hbc := Polynomial.eq_C_of_natDegree_eq_zero hb0
        rw [hbc] at hab
        have hlc : a.leadingCoeff * b.coeff 0 = 1 := by
          have := congrArg Polynomial.leadingCoeff hab
          rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at this
          exact this.symm
        have hbunit : IsUnit (b.coeff 0) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hlc)
        exact hboth.2 (hbc ▸ hbunit.map Polynomial.C)
      have ha0 : a ≠ 0 := fun h => by simp [h] at ha_deg
      have hb0 : b ≠ 0 := fun h => by simp [h] at hb_deg
      have hsum : a.natDegree + b.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hex_lin : ∃ u v : Polynomial ℤ, pZ = u * v ∧ u.natDegree = 1 := by
        by_cases h1 : a.natDegree = 1
        · exact ⟨a, b, hab, h1⟩
        · exact ⟨b, a, by rw [mul_comm]; exact hab, by omega⟩
      obtain ⟨u, v, huv, hudeg⟩ := hex_lin
      have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff huv
        rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul] at this; exact this.symm
      have hc0 : u.coeff 0 * v.coeff 0 = -1 := by
        have := congrArg (Polynomial.eval 0) huv
        simp only [pZ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at this
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
        norm_num at this; exact this.symm
      have hu1 : u.coeff 1 = 1 ∨ u.coeff 1 = -1 := by
        have : u.leadingCoeff = u.coeff 1 := by rw [Polynomial.leadingCoeff, hudeg]
        rw [this] at hlc
        have h1 := Int.eq_one_or_neg_one_of_mul_eq_one hlc
        exact h1
      have hu0 : u.coeff 0 = 1 ∨ u.coeff 0 = -1 := by
        have : u.coeff 0 ∣ 1 := ⟨-v.coeff 0, by linarith⟩
        exact Int.isUnit_iff.mp (isUnit_of_dvd_one this)
      have hux : ∀ x : ℤ, u.eval x = u.coeff 1 * x + u.coeff 0 := fun x => by
        rw [Polynomial.eval_eq_sum_range, hudeg]
        simp [Finset.sum_range_succ]; ring
      have heval_zero : ∀ r : ℤ, u.eval r = 0 → pZ.eval r = 0 := fun r hr => by
        rw [huv, Polynomial.eval_mul, hr, zero_mul]
      rcases hu1 with h1 | h1 <;> rcases hu0 with h0 | h0
      · have := heval_zero (-1) (by rw [hux, h1, h0]; norm_num); simp [pZ] at this
      · have := heval_zero 1 (by rw [hux, h1, h0]; norm_num); simp [pZ] at this
      · have := heval_zero 1 (by rw [hux, h1, h0]; norm_num); simp [pZ] at this
      · have := heval_zero (-1) (by rw [hux, h1, h0]; norm_num); simp [pZ] at this
    rw [← hmap]
    exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hmonic.isPrimitive).mp hirrZ
  · let f : ℝ → ℝ := fun x => x ^ 3 + x ^ 2 - 2 * x - 1
    have hcont : Continuous f := by fun_prop
    have hf_m2 : f (-2) = -1 := by norm_num [f]
    have hf_m1 : f (-1) = 1 := by norm_num [f]
    have hf_0 : f 0 = -1 := by norm_num [f]
    have hf_2 : f 2 = 7 := by norm_num [f]
    obtain ⟨r1, hr1_mem, hr1⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (-2)) (f (-1)) by rw [hf_m2, hf_m1]; norm_num)
    obtain ⟨r2, hr2_mem, hr2⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f 0) (f (-1)) by rw [hf_0, hf_m1]; norm_num)
    obtain ⟨r3, hr3_mem, hr3⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f 0) (f 2) by rw [hf_0, hf_2]; norm_num)
    exact ⟨r1, r2, r3, by linarith [hr1_mem.2, hr2_mem.1], by linarith [hr2_mem.2, hr3_mem.1],
      hr1_mem.1, hr3_mem.2, hr1, hr2, hr3⟩

end OMA.P_mo_485468

open OMA.P_mo_485468 OMA.S_mo_485468 in
theorem OMA.solution : type_of% @OMA.S_mo_485468.main := by
  refine ⟨hurwitz_factor, ?_, by norm_num, ⟨fun x y z ⟨h1, h2, h3⟩ => klein_smooth x y z h1 h2 h3, ?_, by simp [kleinQuartic]⟩, ?_,
    cos7Poly_irred_and_roots⟩
  · intro g G g0 m hg hsort hge heq
    have hpos_lhs : (0 : ℚ) < 2 * (g : ℚ) - 2 := by
      have : (2 : ℚ) ≤ g := by exact_mod_cast hg
      linarith
    have hpos_mu : 0 < rhFactor g0 m := by
      by_contra hle; push Not at hle
      have hG0 : (0 : ℚ) ≤ G := Nat.cast_nonneg G
      have : (G : ℚ) * rhFactor g0 m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG0 hle
      linarith
    have hlb : (1 : ℚ) / 42 ≤ rhFactor g0 m := (hurwitz_factor g0 m hsort hge hpos_mu).1
    have hG0 : (0 : ℚ) ≤ G := Nat.cast_nonneg G
    have hineq : (G : ℚ) * ((1 : ℚ) / 42) ≤ 2 * (g : ℚ) - 2 := by
      rw [heq]; exact mul_le_mul_of_nonneg_left hlb hG0
    have hGq : (G : ℚ) ≤ (84 * (g - 1) : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_ofNat, Nat.cast_one]
      linarith
    exact_mod_cast hGq
  · intro x y z; simp [kleinQuartic]
  · intro G _ s1 s2 s3 hs1 hs2 hs3 h12 h23 h31
    dsimp only
    have hs1i : s1⁻¹ = s1 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs1)
    have hs2i : s2⁻¹ = s2 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs2)
    have hs3i : s3⁻¹ = s3 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs3)
    have ha : s2 * (s1 * s2) * s2⁻¹ = (s1 * s2)⁻¹ := by
      rw [hs2i, mul_inv_rev, hs1i, hs2i, mul_assoc, mul_assoc, show s2 * s2 = 1 by simpa [sq] using hs2, mul_one]
    have hb : s2 * (s2 * s3) * s2⁻¹ = (s2 * s3)⁻¹ := by
      rw [hs2i, mul_inv_rev, hs2i, hs3i, ← mul_assoc, show s2 * s2 = 1 by simpa [sq] using hs2, one_mul]
    refine ⟨h12, h23, ?_, ha, hb, ?_⟩
    · have hab : s1 * s2 * (s2 * s3) = (s3 * s1)⁻¹ := by
        rw [mul_inv_rev, hs1i, hs3i, mul_assoc, ← mul_assoc s2,
          show s2 * s2 = 1 by simpa [sq] using hs2, one_mul]
      rw [hab, inv_pow, h31, inv_one]
    · calc s2 * (s1 * s2 * (s2 * s3)) * s2⁻¹
          = (s2 * (s1 * s2) * s2⁻¹) * (s2 * (s2 * s3) * s2⁻¹) := by group
        _ = (s1 * s2)⁻¹ * (s2 * s3)⁻¹ := by rw [ha, hb]

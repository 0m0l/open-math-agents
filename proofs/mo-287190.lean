import OMAStatements.S_mo_287190

open OMA.S_mo_287190 Polynomial

namespace OMA.P_mo_287190

variable {F : Type*} [Field F]

lemma loc_add [CharP F 2] (vs : List F) (x y : F) :
    (locator vs).eval (x + y) = (locator vs).eval x + (locator vs).eval y := by
  induction vs with
  | nil => simp [locator]
  | cons v vs ih =>
    simp only [locator, eval_mul, eval_sub, eval_C, ih]
    have h (a : F) : a + a = 0 := CharTwo.add_self_eq_zero a
    linear_combination h ((locator vs).eval x * (locator vs).eval y)

lemma loc_root [CharP F 2] (vs : List F) (x : F) :
    (locator vs).eval x = 0 ↔ BinarySpan vs x := by
  induction vs generalizing x with
  | nil => simp [locator, BinarySpan]
  | cons v vs ih =>
    have h := loc_add vs (x - v) v
    rw [sub_add_cancel] at h
    simp only [locator, eval_mul, eval_sub, eval_C, mul_eq_zero, BinarySpan, ← ih]
    rw [show (locator vs).eval x - (locator vs).eval v =
      (locator vs).eval (x - v) by rw [h]; ring]

lemma first_spec (lo d r : ℕ) (hd : 0 < d) (hr : r < d) :
    lo ≤ firstInClass lo d r ∧ firstInClass lo d r % d = r := by
  have hl := Nat.mod_lt lo hd
  let a := r + d - lo % d
  have he : lo % d + a = r + d := by dsimp [a]; omega
  have hm : lo ≡ lo % d [MOD d] := (Nat.mod_modEq _ _).symm
  have ha : a % d ≡ a [MOD d] := Nat.mod_modEq _ _
  have h := hm.add ha
  change firstInClass lo d r ≡ lo % d + a [MOD d] at h
  rw [he] at h
  have hr' : r + d ≡ r [MOD d] := by simp [Nat.ModEq]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hh := h.trans hr'
  change firstInClass lo d r % d = r % d at hh
  exact hh.trans (Nat.mod_eq_of_lt hr)

lemma first_le (lo k d : ℕ) (hd : 0 < d) (hl : lo ≤ k) :
    firstInClass lo d (k % d) ≤ k := by
  have hs := (first_spec lo d (k % d) hd (Nat.mod_lt _ hd)).2
  let a := (k % d + d - lo % d) % d
  have ha : a < d := Nat.mod_lt _ hd
  have hk : lo + (k - lo) = k := by omega
  change (lo + a) % d = k % d at hs
  rw [← hk] at hs
  have he : a ≡ k - lo [MOD d] := Nat.ModEq.add_left_cancel' lo hs
  have he' : a = (k - lo) % d := (Nat.mod_eq_of_lt ha).symm.trans he
  have := Nat.mod_le (k - lo) d
  change lo + a ≤ k
  omega

lemma common_root (p q : Polynomial F) (x : F)
    (hp : p.eval x = 0) (hq : q.eval x = 0) : survivesProjection p q := by
  classical
  unfold survivesProjection
  intro hu
  exact not_isUnit_X_sub_C x
    (isUnit_of_dvd_unit (dvd_gcd
      (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hq)) hu)

lemma power_mod (g : F) (d k : ℕ) (h : g ^ d = 1) :
    g ^ (k % d) = g ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul, h, one_pow, mul_one]

lemma projection_root (g : F) (M d k : ℕ) (hd : d ∣ M) (hg : g ^ M = 1) :
    (projection g M d (k % d)).eval (g ^ k) = 0 := by
  have hp : (g ^ (M / d)) ^ d = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd, hg]
  simp only [projection, eval_sub, eval_pow, eval_X, eval_C]
  rw [power_mod _ _ _ hp, ← pow_mul, ← pow_mul, mul_comm k, sub_self]

lemma residue_bound (g : F) (p : Polynomial F) (M lo hi : ℕ) (fs : List ℕ)
    (r : ℕ) (hr : r ∈ residues g p M lo hi fs) :
    r < fs.prod := by
  classical
  induction fs generalizing r with
  | nil => simpa [residues] using hr
  | cons q qs ih =>
    simp only [residues, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range] at hr
    obtain ⟨⟨s, hs, j, hj, rfl⟩, _⟩ := hr
    have hb := ih s hs
    simp only [List.prod_cons]
    nlinarith

lemma residue_complete (g : F) (p : Polynomial F) (M lo hi k : ℕ)
    (hg : g ^ M = 1) (hl : lo ≤ k) (hh : k ≤ hi) (hp : p.eval (g ^ k) = 0)
    (fs : List ℕ) (hd : fs.prod ∣ M) (hpos : 0 < fs.prod) :
    k % fs.prod ∈ residues g p M lo hi fs := by
  classical
  induction fs with
  | nil => simp [residues, Nat.mod_one]
  | cons q qs ih =>
    simp only [List.prod_cons] at hd hpos ⊢
    have hd' : qs.prod ∣ M := (dvd_mul_left _ _).trans hd
    have hpos' : 0 < qs.prod := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hm := ih hd' hpos'
    let r := k % (q * qs.prod)
    have hr : r < q * qs.prod := Nat.mod_lt _ hpos
    have hmod : r % qs.prod = k % qs.prod :=
      Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
    have hdiv : r / qs.prod < q := (Nat.div_lt_iff_lt_mul hpos').mpr hr
    simp only [residues, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range]
    refine ⟨⟨k % qs.prod, hm, r / qs.prod, hdiv, ?_⟩, ?_, ?_⟩
    · rw [← hmod, Nat.mod_add_div]
    · exact (first_le lo k _ hpos hl).trans hh
    · exact common_root _ _ _ hp (projection_root g M _ k hd hg)

end OMA.P_mo_287190

open OMA.P_mo_287190

theorem OMA.solution : type_of% @OMA.S_mo_287190.main := by
  classical
  intro F _ _ g b N lo hi unknown factors hN hg hf
  let M := 2 ^ N - 1
  have hM : 0 < M := by
    dsimp [M]
    have : 2 ≤ 2 ^ N := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow : g ^ M = 1 := by
    dsimp [M]
    rw [← hg, pow_orderOf_eq_one]
  let p := locator (unknown.map fun i => g ^ i)
  change (∀ k : ℕ, (lo ≤ k ∧ k ≤ hi ∧ k % M ∈ solve g b M lo hi unknown factors) ↔
    (lo ≤ k ∧ k ≤ hi ∧ BinarySpan (unknown.map fun i => g ^ i) (g ^ k - b))) ∧ _
  constructor
  · intro k
    simp only [solve, Finset.mem_filter]
    rw [power_mod g M k hpow, ← loc_root]
    constructor
    · rintro ⟨hl, hh, _, hr⟩
      exact ⟨hl, hh, hr⟩
    · rintro ⟨hl, hh, hr⟩
      have hroot : (p.comp (X - C b)).eval (g ^ k) = 0 := by
        simpa [eval_comp, p] using hr
      have hm := residue_complete g (p.comp (X - C b)) M lo hi k hpow hl hh hroot
        factors (hf ▸ dvd_rfl) (hf ▸ hM)
      exact ⟨hl, hh, by simpa only [hf, p] using hm, hr⟩
  · intro r hr
    simp only [solve, Finset.mem_filter] at hr
    have hb := residue_bound _ _ _ _ _ _ _ hr.1
    rw [hf] at hb
    have hs := first_spec lo M r hM hb
    have hfs : factors ≠ [] := by
      intro he
      subst factors
      simp at hf
      have : 4 ≤ 2 ^ N := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN
      omega
    have hh : firstInClass lo M r ≤ hi := by
      cases factors with
      | nil => contradiction
      | cons q qs =>
        simp only [residues, Finset.mem_filter] at hr
        rw [List.prod_cons] at hf
        dsimp [M]
        rw [← hf]
        exact hr.1.2.1
    refine ⟨hs.2, hs.1, hh, (loc_root _ _).mp ?_⟩
    rw [← power_mod g M _ hpow, hs.2]
    exact hr.2

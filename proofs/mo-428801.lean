import OMAStatements.S_mo_428801

open OMA.S_mo_428801

namespace OMA.P_mo_428801

open Polynomial Filter Topology

lemma exists_m (N : ℕ) : ∃ m : ℕ, (4*m+2)^(2*N) * (2*(2*m+3)) < 4^(m+1) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2*N+1) (r := (4:ℝ)) (by norm_num)
  have h2 := h.const_mul ((10:ℝ)*36^N)
  rw [mul_zero] at h2
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1 (h2.eventually (gt_mem_nhds one_pos))
  refine ⟨max m0 1, ?_⟩
  set m := max m0 1 with hmdef
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast le_max_right m0 1
  have hlt := hm0 m (le_max_left _ _)
  have h4 : (0:ℝ) < 4^m := by positivity
  rw [← mul_div_assoc, div_lt_one h4] at hlt
  have e1 : ((4:ℝ)*m+2)^(2*N) ≤ (6*m)^(2*N) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have e2 : (2*(2*(m:ℝ)+3)) ≤ 10*m := by linarith
  have e3 : ((6:ℝ)*m)^(2*N) = 36^N * m^(2*N) := by rw [mul_pow, pow_mul]; norm_num
  have : ((4:ℝ)*m+2)^(2*N) * (2*(2*m+3)) < 4^(m+1) := by
    calc ((4:ℝ)*m+2)^(2*N) * (2*(2*m+3)) ≤ (6*m)^(2*N) * (10*m) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = 10*36^N * (m:ℝ)^(2*N+1) := by rw [e3]; ring
    _ < 4^m := hlt
    _ ≤ 4^(m+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast this

lemma construction (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hpge : 4*m+5 ≤ p) :
    ∃ (D : Finset (ZMod p)) (u : D → ZMod p), D.card = 4*m+2 ∧
      ((2*m+1).choose (m+1) : ℝ) ≤
        (rsList D (2*m+1) (1 - 1/2 - 1/(4*(m:ℝ)+2)) u).ncard := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let a : Fin (2*m+1) → ZMod p := fun i => (((i:ℕ)+1 : ℕ) : ZMod p)
  have castne : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := by
    intro n h0 hn hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact absurd (Nat.le_of_dvd h0 hz) (by omega)
  have ha_add : ∀ i l : Fin (2*m+1), a i + a l ≠ 0 := by
    intro i l
    have := castne ((i:ℕ)+1+((l:ℕ)+1)) (by omega) (by have := i.2; have := l.2; omega)
    rw [Nat.cast_add] at this
    exact this
  have ha_inj : ∀ i l : Fin (2*m+1), a i = a l → i = l := by
    intro i l h
    have h2 := congrArg ZMod.val h
    simp only [a] at h2
    rw [ZMod.val_cast_of_lt (by have := i.2; omega),
      ZMod.val_cast_of_lt (by have := l.2; omega)] at h2
    exact Fin.ext (by omega)
  have hsq : ∀ i l : Fin (2*m+1), a i ^ 2 = a l ^ 2 → i = l := by
    intro i l h
    have : (a i - a l) * (a i + a l) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact ha_inj i l (sub_eq_zero.1 h1)
    · exact absurd h1 (ha_add i l)
  let g : Fin (2*m+1) × Bool → ZMod p := fun q => if q.2 then a q.1 else -a q.1
  have hg2 : ∀ q, g q ^ 2 = a q.1 ^ 2 := by
    intro q; simp only [g]; split_ifs <;> ring
  have hg_inj : Function.Injective g := by
    rintro ⟨i, b⟩ ⟨l, b'⟩ h
    have hil : i = l := hsq i l (by rw [← hg2 (i,b), ← hg2 (l,b'), h])
    subst hil
    cases b <;> cases b' <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at h
    · rfl
    · exact absurd (by linear_combination -h : a i + a i = 0) (ha_add i i)
    · exact absurd (by linear_combination h : a i + a i = 0) (ha_add i i)
    · rfl
  let D : Finset (ZMod p) := Finset.univ.image g
  have hD : D.card = 4*m+2 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring
  have mem : ∀ q, g q ∈ D := fun q => Finset.mem_image_of_mem g (Finset.mem_univ q)
  let φ : Fin (2*m+1) × Bool → D := fun q => ⟨g q, mem q⟩
  have hφ : Function.Injective φ := by
    intro q q' h
    exact hg_inj (congrArg Subtype.val h)
  let u : D → ZMod p := fun x => (x : ZMod p)^(2*(m+1))
  let c : Finset (Fin (2*m+1)) → (D → ZMod p) := fun A x =>
    (x : ZMod p)^(2*(m+1)) - ∏ i ∈ A, ((x : ZMod p)^2 - a i ^ 2)
  -- membership in the list
  have hmemlist : ∀ A : Finset (Fin (2*m+1)), A.card = m+1 →
      c A ∈ rsList D (2*m+1) (1 - 1/2 - 1/(4*(m:ℝ)+2)) u := by
    intro A hA
    refine ⟨?_, ?_⟩
    · let q : (ZMod p)[X] := ∏ i ∈ A, (X - C (a i ^ 2))
      have hqm : q.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
      have hqd : q.natDegree = m+1 := by
        rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _),
          Finset.sum_congr rfl (fun i _ => natDegree_X_sub_C _)]
        simp [hA]
      have hdeg : q.degree = (X^(m+1) : (ZMod p)[X]).degree := by
        rw [degree_X_pow, degree_eq_natDegree hqm.ne_zero, hqd]
      have hr : (q - X^(m+1)).degree < ((m+1 : ℕ) : WithBot ℕ) := by
        have := degree_sub_lt_left hdeg hqm.ne_zero
          (by rw [hqm.leadingCoeff, leadingCoeff_X_pow])
        rwa [degree_eq_natDegree hqm.ne_zero, hqd] at this
      have hrn : (q - X^(m+1)).natDegree ≤ m := by
        by_cases h0 : q - X^(m+1) = 0
        · rw [h0, natDegree_zero]; omega
        · have := (natDegree_lt_iff_degree_lt h0).2 hr
          omega
      have hcomp : ((q - X^(m+1)).comp (X^2)).natDegree < 2*m+1 := by
        have := natDegree_comp_le (p := q - X^(m+1)) (q := (X^2 : (ZMod p)[X]))
        rw [natDegree_X_pow] at this
        nlinarith
      refine ⟨-((q - X^(m+1)).comp (X^2)), ?_, ?_⟩
      · rw [mem_degreeLT, degree_neg]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hcomp)
      · intro x
        simp only [c, q, eval_neg, eval_comp, eval_sub, eval_prod, eval_X, eval_C, eval_pow]
        ring
    · have hle : hammingDist u (c A) ≤ 2*m := by
        let E : Finset D := (A ×ˢ (Finset.univ : Finset Bool)).image φ
        have hE : E.card = 2*(m+1) := by
          rw [Finset.card_image_of_injective _ hφ, Finset.card_product, Finset.card_univ,
            Fintype.card_bool, hA]
          ring
        have hsub : (Finset.univ.filter fun x : D => u x ≠ c A x) ⊆ Eᶜ := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_compl]
          intro hxE
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hxE
          apply hx.2
          simp only [u, c, φ]
          rw [Finset.prod_eq_zero (Finset.mem_product.1 hq).1 (by rw [hg2, sub_self]),
            sub_zero]
        unfold hammingDist
        calc (Finset.univ.filter fun x : D => u x ≠ c A x).card ≤ Eᶜ.card :=
              Finset.card_le_card hsub
        _ = Fintype.card D - E.card := Finset.card_compl E
        _ = 2*m := by rw [Fintype.card_coe, hD, hE]; omega
      rw [hD]
      have e : (1 - 1/2 - 1/(4*(m:ℝ)+2)) * ((4*m+2 : ℕ) : ℝ) = 2*m := by
        push_cast
        field_simp
        ring
      rw [e]
      exact_mod_cast hle
  -- injectivity
  have hinj : Set.InjOn c ((Finset.univ : Finset (Fin (2*m+1))).powersetCard (m+1) : Set _) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    by_contra hne
    have hnot : ¬ A ⊆ B := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hA.2, hB.2]))
    obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.1 hnot
    have hx := congrFun hAB (φ (i, true))
    simp only [c, φ, g, ↓reduceIte] at hx
    rw [Finset.prod_eq_zero hiA (sub_self _), sub_zero] at hx
    have hP : ∏ l ∈ B, (a i ^ 2 - a l ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl h
      apply hiB
      rw [hsq i l (sub_eq_zero.1 h)]
      exact hl
    apply hP
    linear_combination hx
  refine ⟨D, u, hD, ?_⟩
  let S : Finset (D → ZMod p) :=
    ((Finset.univ : Finset (Fin (2*m+1))).powersetCard (m+1)).image c
  have hS : S.card = (2*m+1).choose (m+1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hsubS : (S : Set (D → ZMod p)) ⊆ rsList D (2*m+1) (1 - 1/2 - 1/(4*(m:ℝ)+2)) u := by
    intro x hx
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_powersetCard] at hx
    obtain ⟨A, ⟨_, hA⟩, rfl⟩ := hx
    exact hmemlist A hA
  have := Set.ncard_le_ncard hsubS (Set.toFinite _)
  rw [Set.ncard_coe_finset, hS] at this
  exact_mod_cast this

end OMA.P_mo_428801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428801.main) := by
  intro h
  obtain ⟨C, hC⟩ := h (1/2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge C
  obtain ⟨m, hm⟩ := OMA.P_mo_428801.exists_m N
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (4*m+5)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, u, hD, hlist⟩ := OMA.P_mo_428801.construction p m hpge
  have hne : D.Nonempty := by rw [← Finset.card_pos, hD]; omega
  have hb := hC p hp D (2*m+1) hne (by rw [hD]; push_cast; ring) (1/(4*(m:ℝ)+2))
    (by positivity) u
  rw [hD] at hb
  have hx : (((4*m+2 : ℕ) : ℝ) / (1/(4*(m:ℝ)+2))) = ((4*(m:ℝ)+2))^2 := by
    push_cast
    field_simp
  rw [hx] at hb
  have h0 : (1:ℝ) ≤ 4*(m:ℝ)+2 := by
    have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith
  have h1 : (1:ℝ) ≤ (4*(m:ℝ)+2)^2 := one_le_pow₀ h0
  have hb2 : ((4*(m:ℝ)+2)^2) ^ C ≤ (4*(m:ℝ)+2)^(2*N) := by
    calc ((4*(m:ℝ)+2)^2) ^ C ≤ ((4*(m:ℝ)+2)^2) ^ (N:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hN
    _ = (4*(m:ℝ)+2)^(2*N) := by rw [Real.rpow_natCast, ← pow_mul]
  have hcb := Nat.four_pow_le_two_mul_add_one_mul_central_binom (m+1)
  have hpas : (2*(m+1)).choose (m+1) = 2 * (2*m+1).choose (m+1) := by
    have := Nat.choose_symm_half m
    rw [show 2*(m+1) = (2*m+1)+1 by ring, Nat.choose_succ_succ, ← this]
    ring
  have hL : (4*m+2)^(2*N) < (2*m+1).choose (m+1) := by
    rw [hpas] at hcb
    have h1 : (4*m+2)^(2*N) * (2*(2*m+3)) < (2*m+1).choose (m+1) * (2*(2*m+3)) := by
      calc _ < 4^(m+1) := hm
      _ ≤ (2*(m+1)+1) * (2 * (2*m+1).choose (m+1)) := hcb
      _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hLr : (4*(m:ℝ)+2)^(2*N) < ((2*m+1).choose (m+1) : ℝ) := by exact_mod_cast hL
  linarith

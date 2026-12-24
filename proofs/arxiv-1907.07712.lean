import OMAStatements.S_arxiv_1907_07712
/- References:
Takuro Abe, Double Points of Free Projective Line Arrangements (2019), https://arxiv.org/abs/1911.10754
Krishna Hanumanthu and Brian Harbourne, Real and Complex Supersolvable Line Arrangements in the Projective Plane (2019), https://arxiv.org/abs/1907.07712
-/


open Polynomial

namespace ModularArrangementProof

private abbrev R := Polynomial ℂ

private noncomputable def affine (a b : ℂ) : R := C a * X + C b

private theorem affine_degree (a b : ℂ) : (affine a b).natDegree ≤ 1 := by
  unfold affine
  exact (natDegree_add_le _ _).trans (max_le (by
    simpa using (natDegree_mul_le (p := C a) (q := (X : R)))) (by simp))

private theorem affine_eval (a b x : ℂ) : (affine a b).eval x = a * x + b := by
  simp [affine]

private theorem affine_ne {a b c d : ℂ} (h : a ≠ c) : affine a b ≠ affine c d := by
  intro he
  apply h
  simpa [affine, coeff_add, coeff_C_mul] using congrArg (fun p : R => p.coeff 1) he

private theorem affine_sub_of_eval {a b c d r : ℂ}
    (h : (affine a b).eval r = (affine c d).eval r) :
    affine a b - affine c d = C (a - c) * (X - C r) := by
  simp only [affine_eval] at h
  have hb : b - d = -(a - c) * r := by linear_combination h
  calc
    affine a b - affine c d = C (a - c) * X + C (b - d) := by
      simp only [affine, map_sub]; ring
    _ = _ := by rw [hb]; simp only [map_mul, map_neg]; ring

private theorem affine_sub_eval {a b r : ℂ} :
    affine a b - C ((affine a b).eval r) = C a * (X - C r) := by
  rw [affine_eval]
  simp only [affine, map_add, map_mul]; ring

private theorem prod_dvd_of_eval_zero {D : Type*} [CommRing D] [IsDomain D]
    {ι : Type*} (s : Finset ι) (f : ι → D) (hf : Set.InjOn f ↑s) (G : D[X])
    (hG : ∀ j ∈ s, G.eval (f j) = 0) :
    (∏ j ∈ s, (X - C (f j))) ∣ G := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr (hG i (Finset.mem_insert_self i s)))
    have hinj : Set.InjOn f ↑s := fun j hj k hk hjk =>
      hf (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    have hQ0 : ∀ j ∈ s, Q.eval (f j) = 0 := by
      intro j hj
      have hj0 := hG j (Finset.mem_insert_of_mem hj)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hj0
      exact hj0.resolve_left (sub_ne_zero.mpr (fun he => hi (hf
        (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) he ▸ hj)))
    obtain ⟨W, hW⟩ := ih hinj Q hQ0
    exact ⟨W, by rw [hQ, hW, mul_assoc]⟩

private theorem shifted_coprime {r s : ℂ} (h : r ≠ s) :
    IsCoprime (X - C r : R) (X - C s) := by
  refine ⟨C (s - r)⁻¹, -C (s - r)⁻¹, ?_⟩
  calc
    _ = C (s - r)⁻¹ * C (s - r) := by simp only [map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), map_one]

private noncomputable def directionProduct (S : Finset ℂ) : R := ∏ r ∈ S, (X - C r)

private theorem dir_degree (S : Finset ℂ) : (directionProduct S).natDegree = S.card := by
  simp [directionProduct, natDegree_prod, X_sub_C_ne_zero]

private theorem dir_monic (S : Finset ℂ) : (directionProduct S).Monic :=
  monic_prod_X_sub_C id S

private theorem dir_split {S : Finset ℂ} {r : ℂ} (hr : r ∈ S) :
    directionProduct S = (X - C r) * directionProduct (S.erase r) := by
  classical
  exact (Finset.mul_prod_erase S (fun x => X - C x) hr).symm

private noncomputable def lineProduct {ι : Type*} (s : Finset ι) (f : ι → R) : R[X] :=
  ∏ j ∈ s, (X - C (f j))

private theorem line_eval_degree {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ j ∈ s, (f j).natDegree ≤ 1) (g : R) (hg : g.natDegree ≤ 1) :
    ((lineProduct s f).eval g).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lineProduct]
  | @insert i s hi ih =>
    have hsub : (g - f i).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le hg (hf i (Finset.mem_insert_self i s)))
    have hrest := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [lineProduct, Finset.prod_insert hi, eval_mul, eval_sub, eval_X, eval_C,
      Finset.card_insert_of_notMem hi] at hrest ⊢
    exact natDegree_mul_le.trans (by omega)

private theorem line_deriv_degree {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ j ∈ s, (f j).natDegree ≤ 1) (g : R) (hg : g.natDegree ≤ 1) :
    ((lineProduct s f).derivative.eval g).natDegree ≤ s.card - 1 := by
  classical
  rw [lineProduct, derivative_prod_finset]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  rw [show (∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (f j))) =
      ∑ i ∈ s, lineProduct (s.erase i) f from rfl]
  change ((evalRingHom g) (∑ i ∈ s, lineProduct (s.erase i) f)).natDegree ≤ _
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [← Finset.card_erase_of_mem hi]
  exact line_eval_degree _ _ (fun j hj => hf j (Finset.mem_of_mem_erase hj)) _ hg


private noncomputable def directionValue (S : Finset ℂ) (a b : ℂ) : R :=
  C a * directionProduct S - affine a b * X ^ (S.card - 1)

private theorem directionValue_degree (S : Finset ℂ) (a b : ℂ) (hS : 0 < S.card) :
    (directionValue S a b).natDegree ≤ S.card - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h₁ : (C a * directionProduct S).natDegree ≤ S.card := by
    simpa [dir_degree] using (natDegree_mul_le (p := C a) (q := directionProduct S))
  have h₂ : (affine a b * X ^ (S.card - 1)).natDegree ≤ S.card := by
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; have := affine_degree a b; omega)
  unfold directionValue
  rw [coeff_sub]
  by_cases he : k = S.card
  · subst k
    have hm : (directionProduct S).coeff S.card = 1 := by
      rw [← dir_degree S, coeff_natDegree, dir_monic S]
    have hc : (affine a b).coeff 1 = a := by simp [affine]
    have hcard : S.card = 1 + (S.card - 1) := by omega
    rw [coeff_C_mul, hm, mul_one]
    have hf : (affine a b * X ^ (S.card - 1)).coeff S.card = a := by
      simpa only [← hcard] using
        ((coeff_mul_X_pow (affine a b) (S.card - 1) 1).trans hc)
    rw [hf, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (show _ < k from lt_of_le_of_lt h₁ (by omega)),
      coeff_eq_zero_of_natDegree_lt (show _ < k from lt_of_le_of_lt h₂ (by omega)), sub_zero]

private noncomputable def localModel (S : Finset ℂ) (r v : ℂ) : R[X] :=
  C (directionProduct (S.erase r)) * (X - C (C v)) - X * C (X ^ (S.card - 1))

private theorem localModel_eval {S : Finset ℂ} {r v a b : ℂ} (hr : r ∈ S)
    (hv : (affine a b).eval r = v) :
    (localModel S r v).eval (affine a b) = directionValue S a b := by
  simp only [localModel, directionValue, eval_sub, eval_mul, eval_C, eval_X]
  rw [← hv, affine_sub_eval, dir_split hr]
  ring

private theorem localModel_derivative (S : Finset ℂ) (r v : ℂ) (f : R) :
    (localModel S r v).derivative.eval f = directionProduct (S.erase r) - X ^ (S.card - 1) := by
  simp only [localModel, derivative_sub, derivative_mul, derivative_C, derivative_X,
    zero_mul, mul_zero, zero_add, add_zero, sub_zero, mul_one, one_mul, eval_sub, eval_C]

/- The affine model agrees with the prescribed values on every line in a collision fiber.
This gives the full power of the corresponding linear factor in the interpolation error. -/
private theorem interpolation_error_divisible {ι : Type*} [DecidableEq ι] (S : Finset ℂ) (a b : ι → ℂ)
    (s : Finset ι) (i : ι) (hi : i ∉ s) (G : R[X])
    (hpair : ∀ j ∈ insert i s, ∀ k ∈ insert i s, j ≠ k → a j ≠ a k ∧
      ∃ r ∈ S, (affine (a j) (b j)).eval r = (affine (a k) (b k)).eval r)
    (hG : ∀ j ∈ s, G.eval (affine (a j) (b j)) = directionValue S (a j) (b j)) :
    (lineProduct s (fun j => affine (a j) (b j))).eval (affine (a i) (b i)) ∣
      directionValue S (a i) (b i) - G.eval (affine (a i) (b i)) := by
  classical
  let f (j : ι) := affine (a j) (b j)
  let r (j : ι) := (b j - b i) / (a i - a j)
  let fiber (x : ℂ) := s.filter (fun j => r j = x)
  have hp (j : ι) (hj : j ∈ s) := hpair i (Finset.mem_insert_self _ _) j
    (Finset.mem_insert_of_mem hj) (fun he => hi (he ▸ hj))
  have hr (j : ι) (hj : j ∈ s) : r j ∈ S ∧ (f i).eval (r j) = (f j).eval (r j) := by
    obtain ⟨x, hx, he⟩ := (hp j hj).2
    have hrx : r j = x := by
      apply (div_eq_iff (sub_ne_zero.mpr (hp j hj).1)).mpr
      simp only [affine_eval] at he
      linear_combination -he
    rw [hrx]
    exact ⟨hx, he⟩
  let D : R := directionValue S (a i) (b i) - G.eval (f i)
  have prod_pow_dvd : (∏ x ∈ S, (X - C x : R) ^ (fiber x).card) ∣ D := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact (shifted_coprime hxy).pow
    · intro x hx
      let L := localModel S x ((f i).eval x)
      have hL (j : ι) (hj : j ∈ fiber x) : L.eval (f j) = directionValue S (a j) (b j) := by
        obtain ⟨hjs, hje⟩ := Finset.mem_filter.mp hj
        have h := (hr j hjs).2
        rw [hje] at h
        exact localModel_eval hx h.symm
      have hinj : Set.InjOn f ↑(fiber x) := by
        intro j hj k hk he
        by_contra hne
        exact affine_ne (hpair j (Finset.mem_insert_of_mem (Finset.mem_filter.mp hj).1)
          k (Finset.mem_insert_of_mem (Finset.mem_filter.mp hk).1) hne).1 he
      obtain ⟨Q, hQ⟩ := prod_dvd_of_eval_zero (fiber x) f hinj (L - G) (by
        intro j hj
        rw [eval_sub, hL j hj, hG j (Finset.mem_filter.mp hj).1, sub_self])
      have hD : D = ((lineProduct (fiber x) f).eval (f i)) * Q.eval (f i) := by
        have h := congrArg (fun W : R[X] => W.eval (f i)) hQ
        have hLi : L.eval (f i) = directionValue S (a i) (b i) := localModel_eval hx rfl
        simpa only [D, eval_sub, eval_mul, lineProduct, hLi] using h
      have hf (j : ι) (hj : j ∈ fiber x) : f i - f j = C (a i - a j) * (X - C x) := by
        obtain ⟨hjs, hje⟩ := Finset.mem_filter.mp hj
        exact affine_sub_of_eval (by simpa only [hje] using (hr j hjs).2)
      have hprod : (lineProduct (fiber x) f).eval (f i) =
          (∏ j ∈ fiber x, C (a i - a j)) * (X - C x) ^ (fiber x).card := by
        rw [lineProduct, eval_prod]
        simp only [eval_sub, eval_X, eval_C]
        rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const]
      rw [hD, hprod]
      exact ⟨(∏ j ∈ fiber x, C (a i - a j)) * Q.eval (f i), by ring⟩
  have hprod : (lineProduct s f).eval (f i) =
      (∏ j ∈ s, C (a i - a j)) * ∏ x ∈ S, (X - C x) ^ (fiber x).card := by
    rw [lineProduct, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [Finset.prod_congr rfl (fun j hj => affine_sub_of_eval (hr j hj).2),
      Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to' (fun j hj => (hr j hj).1) (fun x => X - C x)]
    apply Finset.prod_congr rfl
    intro x hx
    exact Finset.prod_const _
  change (lineProduct s f).eval (f i) ∣ D
  rw [hprod]
  have hC : (∏ j ∈ s, C (a i - a j) : R) = C (∏ j ∈ s, (a i - a j)) := by
    rw [map_prod]
  obtain ⟨Q, hQ⟩ := prod_pow_dvd
  let u := ∏ j ∈ s, (a i - a j)
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hp j hj).1
  refine ⟨C u⁻¹ * Q, ?_⟩
  rw [hC, hQ]
  change _ * Q = (C u * _) * (C u⁻¹ * Q)
  rw [show C u * (∏ x ∈ S, (X - C x) ^ (fiber x).card) * (C u⁻¹ * Q) =
    (C u * C u⁻¹) * ((∏ x ∈ S, (X - C x) ^ (fiber x).card) * Q) by ring,
    ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]

/- Newton interpolation, with degree bounds after substitution along any affine line. -/
private theorem directionInterpolation {ι : Type*} (S : Finset ℂ) (a b : ι → ℂ)
    (s : Finset ι) (hS : 0 < S.card)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≠ a j ∧
      ∃ r ∈ S, (affine (a i) (b i)).eval r = (affine (a j) (b j)).eval r) :
    ∃ G : R[X], (∀ i ∈ s, G.eval (affine (a i) (b i)) = directionValue S (a i) (b i)) ∧
      ∀ g : R, g.natDegree ≤ 1 → (G.eval g).natDegree ≤ S.card - 1 ∧
        (G.derivative.eval g).natDegree ≤ S.card - 2 := by
  classical
  let f (j : ι) := affine (a j) (b j)
  have hf (j : ι) : (f j).natDegree ≤ 1 := affine_degree _ _
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G, hG, hdeg⟩ := ih (fun j hj k hk =>
      hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    obtain ⟨E, hE⟩ := interpolation_error_divisible S a b s i hi G hpair hG
    change directionValue S (a i) (b i) - G.eval (f i) =
      (lineProduct s f).eval (f i) * E at hE
    let N := lineProduct s f
    refine ⟨G + C E * N, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        change (G + C E * N).eval (f i) = _
        rw [eval_add, eval_mul, eval_C, mul_comm E, ← hE]
        ring
      · have hn : N.eval (f j) = 0 := by
          rw [show N = ∏ k ∈ s, (X - C (f k)) from rfl, eval_prod]
          apply Finset.prod_eq_zero hj
          simp
        simp only [eval_add, eval_mul, eval_C]
        change G.eval (f j) + E * N.eval (f j) = _
        rw [hn, mul_zero, add_zero, hG j hj]
    · intro g hg
      have hbase := hdeg g hg
      by_cases he : E = 0
      · simpa [he] using hbase
      have hl (j : ι) (hj : j ∈ s) : ((f i) - (f j)).natDegree = 1 := by
        obtain ⟨hne, x, _, hx⟩ := hpair i (Finset.mem_insert_self _ _) j
          (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
        rw [affine_sub_of_eval hx, natDegree_C_mul (sub_ne_zero.mpr hne), natDegree_X_sub_C]
      have hn : (N.eval (f i)).natDegree = s.card := by
        rw [show N = ∏ j ∈ s, (X - C (f j)) from rfl, eval_prod]
        simp only [eval_sub, eval_X, eval_C]
        rw [natDegree_prod _ _ (fun j hj hz => by simpa [hz] using hl j hj)]
        rw [Finset.sum_congr rfl hl]
        simp
      have hc : E.natDegree + s.card ≤ S.card - 1 := by
        have hd := (natDegree_sub_le (directionValue S (a i) (b i)) (G.eval (f i))).trans
          (max_le (directionValue_degree S _ _ hS) (hdeg _ (hf i)).1)
        by_cases hs : s.Nonempty
        · have hN : N.eval (f i) ≠ 0 := by
            intro hz
            have hp := Finset.card_pos.mpr hs
            simp [hz] at hn
            omega
          rw [hE, natDegree_mul hN he, hn] at hd
          omega
        · have h0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          simp [h0, lineProduct] at hE
          simpa [h0, ← hE] using hd
      constructor
      · simp only [eval_add, eval_mul, eval_C]
        apply (natDegree_add_le _ _).trans (max_le hbase.1 _)
        exact natDegree_mul_le.trans (by
          have h := line_eval_degree s f (fun j _ => hf j) g hg
          change (N.eval g).natDegree ≤ _ at h
          omega)
      · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
          eval_add, eval_mul, eval_C]
        apply (natDegree_add_le _ _).trans (max_le hbase.2 _)
        by_cases hs : s.Nonempty
        · exact natDegree_mul_le.trans (by
            have h := line_deriv_degree s f (fun j _ => hf j) g hg
            change (N.derivative.eval g).natDegree ≤ _ at h
            have := Finset.card_pos.mpr hs
            omega)
        · simp [N, Finset.not_nonempty_iff_eq_empty.mp hs, lineProduct]

private theorem derivative_agrees_at_collision (L G : R[X]) (f g : R) (r : ℂ)
    (hne : f ≠ g) (hfg : g.eval r = f.eval r)
    (hf : L.eval f = G.eval f) (hg : L.eval g = G.eval g) :
    (L.derivative.eval f).eval r = (G.derivative.eval f).eval r := by
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot (a := f) (p := L - G)).mpr (by
    change (L - G).eval f = 0
    rw [eval_sub, hf, sub_self])
  have hQg : Q.eval g = 0 := by
    have h := congrArg (fun F : R[X] => F.eval g) hQ
    simp only [eval_sub, eval_mul, eval_X, eval_C, hg, sub_self, zero_eq_mul] at h
    exact h.resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨W, hW⟩ := (dvd_iff_isRoot (a := g) (p := Q)).mpr hQg
  rw [hW] at hQ
  have h := congrArg (fun F : R[X] => (F.derivative.eval f).eval r) hQ
  simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
    eval_sub, eval_mul, eval_add, eval_X, eval_C, hfg, sub_self, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

/- If the chosen line collided at every allowed parameter, a polynomial of degree at
most one less than the number of parameters would vanish at all of them. -/
private theorem misses_direction {ι : Type*} (S : Finset ℂ) (a b : ι → ℂ)
    (s : Finset ι) (hS : 1 < S.card) {i : ι} (hi : i ∈ s)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≠ a j ∧
      ∃ r ∈ S, a i * r + b i = a j * r + b j) :
    ∃ r ∈ S, ∀ j ∈ s, a j * r + b j = a i * r + b i → j = i := by
  classical
  let f (j : ι) := affine (a j) (b j)
  obtain ⟨G, hG, hdeg⟩ := directionInterpolation S a b s (by omega) (by
    simpa only [affine_eval] using hpair)
  by_contra! hbad
  let P := directionProduct S
  let T : R := X ^ (S.card - 1)
  let Z := P.derivative - T - G.derivative.eval (f i)
  have hroot (r : ℂ) (hr : r ∈ S) : Z.eval r = 0 := by
    obtain ⟨j, hj, he, hji⟩ := hbad r hr
    have hij : i ≠ j := Ne.symm hji
    have hfi : (f j).eval r = (f i).eval r := by simpa only [f, affine_eval] using he
    let L := localModel S r ((f i).eval r)
    have hLi : L.eval (f i) = G.eval (f i) := (localModel_eval hr rfl).trans (hG i hi).symm
    have hLj : L.eval (f j) = G.eval (f j) := (localModel_eval hr hfi).trans (hG j hj).symm
    have hvanish := derivative_agrees_at_collision L G (f i) (f j) r
      (affine_ne (hpair i hi j hj hij).1) hfi hLi hLj
    rw [show L.derivative.eval (f i) = directionProduct (S.erase r) - T from
      localModel_derivative S r _ _] at hvanish
    have hderiv : P.derivative.eval r = (directionProduct (S.erase r)).eval r := by
      rw [show P = _ from dir_split hr, derivative_mul]
      simp
    rw [eval_sub] at hvanish
    simp only [Z, eval_sub, hderiv, hvanish, sub_self]
  have hzdeg : Z.natDegree ≤ S.card - 1 := by
    have hd := (hdeg (f i) (affine_degree _ _)).2
    have hp := natDegree_derivative_le P
    change _ ≤ P.natDegree - 1 at hp
    rw [show P.natDegree = S.card from dir_degree S] at hp
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le hp (natDegree_X_pow _).le)) (by omega))
  have hz0 : Z ≠ 0 := by
    intro h
    have hn : S.card - 1 + 1 = S.card := by omega
    have htop : P.coeff S.card = 1 := by
      rw [← show P.natDegree = S.card from dir_degree S, coeff_natDegree]
      exact dir_monic S
    have hsmall : (G.derivative.eval (f i)).coeff (S.card - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg _ (affine_degree _ _)).2 (by omega))
    have hc := congrArg (fun p : R => p.coeff (S.card - 1)) h
    simp only [Z, coeff_sub, coeff_derivative, hn, htop, one_mul, T, coeff_X_pow,
      if_true, hsmall, sub_zero, coeff_zero, add_sub_cancel_right] at hc
    exact (Nat.cast_ne_zero.mpr (show S.card - 1 ≠ 0 by omega)) hc
  have hsub : S ⊆ Z.roots.toFinset := by
    intro r hr
    exact Multiset.mem_toFinset.mpr ((mem_roots hz0).mpr (hroot r hr))
  have hcount := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le Z.roots)
  have := card_roots' Z
  omega

end ModularArrangementProof

open OMA.S_arxiv_1907_07712
open Polynomial

namespace ModularArrangementProof

private theorem on_mk (ℓ : P2) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    OnLine ℓ (Projectivization.mk ℂ v hv) ↔ ℓ.rep ⬝ᵥ v = 0 := by
  let q := Projectivization.mk ℂ v hv
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ q.rep v q.rep_nonzero hv).mp
    (Projectivization.mk_rep q)
  change (c : ℂ) • v = q.rep at hc
  have hc0 : (c : ℂ) ≠ 0 := Units.ne_zero c
  change ℓ.rep ⬝ᵥ q.rep = 0 ↔ _
  rw [← hc, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc0]

private theorem crossing_of_two {A : Finset P2} {q ℓ m : P2} (hℓ : ℓ ∈ A) (hm : m ∈ A)
    (hne : ℓ ≠ m) (hqℓ : OnLine ℓ q) (hqm : OnLine m q) : IsCrossing A q := by
  classical
  have hsub : {ℓ, m} ⊆ A.filter (fun L => OnLine L q) := by
    intro L hL
    rcases (show L = ℓ ∨ L = m by simpa using hL) with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hℓ, hqℓ⟩
    · exact Finset.mem_filter.mpr ⟨hm, hqm⟩
  simpa [IsCrossing, mult, Finset.card_pair hne] using Finset.card_le_card hsub

private theorem exact_two {A : Finset P2} {q ℓ m : P2} (hℓ : ℓ ∈ A) (hm : m ∈ A)
    (hne : ℓ ≠ m) (hqℓ : OnLine ℓ q) (hqm : OnLine m q)
    (hall : ∀ L ∈ A, OnLine L q → L = ℓ ∨ L = m) : mult A q = 2 := by
  classical
  have hfilter : A.filter (fun L => OnLine L q) = {ℓ, m} := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hL, hqL⟩
      exact hall L hL hqL
    · rintro (rfl | rfl)
      · exact ⟨hℓ, hqℓ⟩
      · exact ⟨hm, hqm⟩
  unfold mult
  rw [hfilter, Finset.card_pair hne]

private noncomputable def basisVector (i : Fin 3) : Fin 3 → ℂ := Pi.single i 1

private noncomputable def chartU (e : Fin 3 ≃ Fin 3) (c : ℂ) : Fin 3 → ℂ :=
  basisVector (e 0) + c • basisVector (e 1)

private noncomputable def chartV (e : Fin 3 ≃ Fin 3) : Fin 3 → ℂ := basisVector (e 1)

private theorem coord_faithful {p d : Fin 3 → ℂ} (e : Fin 3 ≃ Fin 3) (hp : p (e 2) ≠ 0)
    (c : ℂ) (hu : d ⬝ᵥ chartU e c = 0)
    (hv : d ⬝ᵥ chartV e = 0) (hw : d ⬝ᵥ p = 0) : d = 0 := by
  simp only [chartU, chartV, basisVector, dotProduct_add, dotProduct_smul, dotProduct_single_one,
    smul_eq_mul] at hu hv
  have h0 : d (e 0) = 0 := by simpa [hv] using hu
  have h2 : d (e 2) = 0 := by
    have hsum : ∑ i : Fin 3, d (e i) * p (e i) = 0 :=
      ((e.sum_comp fun i => d i * p i).trans hw)
    simp only [Fin.sum_univ_three, h0, hv, zero_mul, zero_add] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hp
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  fin_cases i
  · exact h0
  · exact hv
  · exact h2

private theorem proj_coord_eq {p ℓ m : P2} (e : Fin 3 ≃ Fin 3) (hp : p.rep (e 2) ≠ 0)
    (c k : ℂ)
    (hu : ℓ.rep ⬝ᵥ chartU e c = k * (m.rep ⬝ᵥ chartU e c))
    (hv : ℓ.rep ⬝ᵥ chartV e = k * (m.rep ⬝ᵥ chartV e))
    (hw : ℓ.rep ⬝ᵥ p.rep = k * (m.rep ⬝ᵥ p.rep)) : ℓ = m := by
  have eqDot (x : Fin 3 → ℂ) :
      (ℓ.rep - k • m.rep) ⬝ᵥ x = (ℓ.rep ⬝ᵥ x) - k * (m.rep ⬝ᵥ x) := by
    rw [dotProduct_comm _ x, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x ℓ.rep, dotProduct_comm x m.rep]
  have h : ℓ.rep - k • m.rep = 0 :=
    coord_faithful e hp c (by rw [eqDot, hu, sub_self])
      (by rw [eqDot, hv, sub_self]) (by rw [eqDot, hw, sub_self])
  rw [← Projectivization.mk_rep ℓ, ← Projectivization.mk_rep m, Projectivization.mk_eq_mk_iff]
  have he := sub_eq_zero.mp h
  have hk : k ≠ 0 := by
    intro hz
    exact ℓ.rep_nonzero (by simpa [hz] using he)
  exact ⟨Units.mk0 k hk, he.symm⟩

private theorem chart_indep {p : Fin 3 → ℂ} (e : Fin 3 ≃ Fin 3) (hp : p (e 2) ≠ 0)
    (c s t z : ℂ)
    (h : s • chartU e c + t • chartV e + z • p = 0) : s = 0 ∧ t = 0 ∧ z = 0 := by
  have h01 : e 0 ≠ e 1 := fun he => by simpa using e.injective he
  have h20 : e 2 ≠ e 0 := fun he => by simpa using e.injective he
  have h21 : e 2 ≠ e 1 := fun he => by simpa using e.injective he
  have h2 : z * p (e 2) = 0 := by
    simpa [chartU, chartV, basisVector, Pi.single_apply, Pi.smul_apply, h20, h21, smul_eq_mul] using
      congrFun h (e 2)
  have hz := (mul_eq_zero.mp h2).resolve_right hp
  have hs : s = 0 := by
    simpa [chartU, chartV, basisVector, Pi.single_apply, Pi.smul_apply, h01, hz, smul_eq_mul] using
      congrFun h (e 0)
  have ht : t = 0 := by
    simpa [chartV, basisVector, Pi.single_apply, Pi.smul_apply, hs, hz, smul_eq_mul] using
      congrFun h (e 1)
  exact ⟨hs, ht, hz⟩

private theorem point_of_coords {p : P2} (e : Fin 3 ≃ Fin 3) (hp : p.rep (e 2) ≠ 0)
    (c s t z : ℂ) (hst : s ≠ 0 ∨ t ≠ 0) :
    ∃ q : P2, q ≠ p ∧ ∀ L : P2, OnLine L q ↔
      s * (L.rep ⬝ᵥ chartU e c) + t * (L.rep ⬝ᵥ chartV e) + z * (L.rep ⬝ᵥ p.rep) = 0 := by
  let w := s • chartU e c + t • chartV e + z • p.rep
  have hw : w ≠ 0 := by
    intro h
    obtain ⟨hs, ht, _⟩ := chart_indep e hp c s t z (h := h)
    exact hst.elim (fun h => h hs) (fun h => h ht)
  refine ⟨Projectivization.mk ℂ w hw, ?_, ?_⟩
  · intro he
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff] at he
    obtain ⟨k, hk⟩ := he
    have hh : s • chartU e c + t • chartV e + (z - k) • p.rep = 0 := by
      rw [sub_smul, ← add_sub_assoc]
      change w - (k : ℂ) • p.rep = 0
      exact sub_eq_zero.mpr hk.symm
    obtain ⟨hs, ht, _⟩ := chart_indep e hp c s t (z - k) (h := hh)
    exact hst.elim (fun h => h hs) (fun h => h ht)
  · intro L
    simp only [on_mk, w, dotProduct_add, dotProduct_smul, smul_eq_mul]

end ModularArrangementProof

namespace ModularArrangementProof

/- Choose a chart whose points at infinity avoid the lines through the modular point. -/
private theorem solveArrangement (A : Finset P2) (hPencil : ¬ IsPencil A)
    (hSup : IsSupersolvable A) : ∃ q, mult A q = 2 := by
  classical
  obtain ⟨p, hpMod⟩ := hSup
  obtain ⟨k, hk⟩ : ∃ k, p.rep k ≠ 0 := by
    by_contra! h
    exact p.rep_nonzero (funext h)
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 2 k
  have hp : p.rep (e 2) ≠ 0 := by simpa [e] using hk
  let M := A.filter (fun L => OnLine L p)
  let B := A.filter (fun L => ¬ OnLine L p)
  have hm (L : P2) : L ∈ M ↔ L ∈ A ∧ OnLine L p := Finset.mem_filter
  have hb (L : P2) : L ∈ B ↔ L ∈ A ∧ ¬ OnLine L p := Finset.mem_filter
  have hmCard : 1 < M.card := hpMod.1
  obtain ⟨i, hiA, hiP⟩ : ∃ i ∈ A, ¬ OnLine i p := by
    by_contra! h
    exact hPencil ⟨p, h⟩
  have hi : i ∈ B := (hb i).mpr ⟨hiA, hiP⟩
  obtain ⟨c, hc⟩ := (M.image (fun L => -L.rep (e 0) / L.rep (e 1))).exists_notMem
  let U (L : P2) := L.rep ⬝ᵥ chartU e c
  let V (L : P2) := L.rep ⬝ᵥ chartV e
  let W (L : P2) := L.rep ⬝ᵥ p.rep
  have ha (L : P2) (hL : L ∈ M) : U L ≠ 0 := by
    intro hu
    by_cases hv : V L = 0
    · exact L.rep_nonzero (coord_faithful e hp c hu hv (hm L |>.mp hL).2)
    · apply hc
      apply Finset.mem_image.mpr
      refine ⟨L, hL, ?_⟩
      apply (div_eq_iff (show L.rep (e 1) ≠ 0 by
        simpa [V, chartV, basisVector, dotProduct_single_one] using hv)).mpr
      simp only [U, chartU, basisVector, dotProduct_add, dotProduct_smul,
        dotProduct_single_one, smul_eq_mul] at hu
      linear_combination -hu
  let r (L : P2) := -V L / U L
  let a (L : P2) := -U L / W L
  let b (L : P2) := -V L / W L
  let S := M.image r
  have hpV (L : P2) (hL : L ∈ M) : V L = -r L * U L := by
    dsimp only [r]
    field_simp [ha L hL]
  have hpW (L : P2) (hL : L ∈ M) : W L = 0 := (hm L |>.mp hL).2
  have hbW (L : P2) (hL : L ∈ B) : W L ≠ 0 := (hb L |>.mp hL).2
  have hbU (L : P2) (hL : L ∈ B) : U L = -a L * W L := by
    dsimp only [a]
    field_simp [hbW L hL]
  have hbV (L : P2) (hL : L ∈ B) : V L = -b L * W L := by
    dsimp only [b]
    field_simp [hbW L hL]
  have hinj : Set.InjOn r ↑M := by
    intro L hL K hK he
    have hscale : U L = U L / U K * U K := by
      field_simp [ha K hK]
    apply proj_coord_eq e hp c (U L / U K) hscale
    · change V L = (U L / U K) * V K
      rw [hpV L hL, hpV K hK, he]
      linear_combination (-r K) * hscale
    · change W L = (U L / U K) * W K
      rw [hpW L hL, hpW K hK, mul_zero]
  have hsCard : 1 < S.card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hmCard
  have on_m (L : P2) (hL : L ∈ M) (s t z : ℂ) :
      s * U L + t * V L + z * W L = 0 ↔ s = t * r L := by
    rw [hpV L hL, hpW L hL]
    rw [show s * U L + t * (-r L * U L) + z * 0 = (s - t * r L) * U L by ring,
      mul_eq_zero, or_iff_left (ha L hL), sub_eq_zero]
  have on_b (L : P2) (hL : L ∈ B) (s t z : ℂ) :
      s * U L + t * V L + z * W L = 0 ↔ z = s * a L + t * b L := by
    rw [show s * U L + t * V L + z * W L = (z - (s * a L + t * b L)) * W L by
      nth_rw 1 [hbU L hL, hbV L hL]
      ring, mul_eq_zero, or_iff_left (hbW L hL), sub_eq_zero]
  have collision (L : P2) (hL : L ∈ B) (K : P2) (hK : K ∈ B) (hne : L ≠ K) :
      a L ≠ a K ∧ ∃ x ∈ S, a L * x + b L = a K * x + b K := by
    have hslope : a L ≠ a K := by
      intro he
      obtain ⟨q, hqp, hq⟩ := point_of_coords e hp c 1 0 (a L) (Or.inl one_ne_zero)
      have hqL : OnLine L q := (hq L).mpr ((on_b L hL _ _ _).mpr (by ring))
      have hqK : OnLine K q := (hq K).mpr ((on_b K hK _ _ _).mpr (by simpa using he))
      obtain ⟨D, hDA, hDp, hDq⟩ := hpMod.2 q
        (crossing_of_two (hb L |>.mp hL).1 (hb K |>.mp hK).1 hne hqL hqK) hqp
      have hh := (on_m D ((hm D).mpr ⟨hDA, hDp⟩) 1 0 (a L)).mp ((hq D).mp hDq)
      simp at hh
    let x := (b K - b L) / (a L - a K)
    have he : a L * x + b L = a K * x + b K := by
      have h := (div_eq_iff (sub_ne_zero.mpr hslope)).mp (rfl : x = _)
      linear_combination -h
    obtain ⟨q, hqp, hq⟩ := point_of_coords e hp c x 1 (a L * x + b L) (Or.inr one_ne_zero)
    have hqL : OnLine L q := (hq L).mpr ((on_b L hL _ _ _).mpr (by ring))
    have hqK : OnLine K q := (hq K).mpr ((on_b K hK _ _ _).mpr
      (by simpa only [mul_comm x, one_mul] using he))
    obtain ⟨D, hDA, hDp, hDq⟩ := hpMod.2 q
      (crossing_of_two (hb L |>.mp hL).1 (hb K |>.mp hK).1 hne hqL hqK) hqp
    have hD := (hm D).mpr ⟨hDA, hDp⟩
    have hh : x = r D := by simpa using (on_m D hD _ _ _).mp ((hq D).mp hDq)
    exact ⟨hslope, x, Finset.mem_image.mpr ⟨D, hD, hh.symm⟩, he⟩
  obtain ⟨x, hx, huniq⟩ := misses_direction S a b B hsCard hi collision
  obtain ⟨D, hD, hDx⟩ := Finset.mem_image.mp hx
  obtain ⟨q, _, hq⟩ := point_of_coords e hp c x 1 (a i * x + b i) (Or.inr one_ne_zero)
  have hqD : OnLine D q := (hq D).mpr ((on_m D hD _ _ _).mpr (by simpa using hDx.symm))
  have hqi : OnLine i q := (hq i).mpr ((on_b i hi _ _ _).mpr (by ring))
  refine ⟨q, exact_two (hm D |>.mp hD).1 hiA (fun he => hiP (he ▸ (hm D |>.mp hD).2))
    hqD hqi ?_⟩
  intro L hLA hLq
  by_cases hLp : OnLine L p
  · have hL := (hm L).mpr ⟨hLA, hLp⟩
    have hLx : x = r L := by simpa using (on_m L hL _ _ _).mp ((hq L).mp hLq)
    exact Or.inl (hinj hL hD (hLx.symm.trans hDx.symm))
  · have hL := (hb L).mpr ⟨hLA, hLp⟩
    have hLx : a i * x + b i = a L * x + b L := by
      simpa only [mul_comm x, one_mul] using (on_b L hL _ _ _).mp ((hq L).mp hLq)
    exact Or.inr (huniq L hL hLx.symm)

end ModularArrangementProof

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_07712.main := by
  intro A _ hPencil _ hSup
  exact ModularArrangementProof.solveArrangement A hPencil hSup

import FormalConjectures.ErdosProblems.«974»

section
open Finset Matrix Complex Function ComplexConjugate

private lemma v_zero {ι : Type*} [Fintype ι] {z w : ι → ℂ} (hz : Injective z)
    (hw : ∀ k < Fintype.card ι, ∑ i, w i * z i ^ k = 0) (i : ι) : w i = 0 := by
  let e := (Fintype.equivFin ι).symm
  have h := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hz.comp e.injective) (v := w ∘ e) fun k =>
    (e.sum_comp fun j => w j * z j ^ (k : ℕ)).trans (hw k k.isLt)
  simpa [e] using congr_fun h (e.symm i)

private lemma w_eq {n : ℕ} [NeZero n] {z v w : Fin n → ℂ} (hz : Injective z)
    (hv : ∀ k < n - 1, ∑ i, v i * z i ^ k = 0) (hw : ∀ k < n - 1, ∑ i, w i * z i ^ k = 0) (h0 : v 0 = w 0) (i : Fin n) : v i = w i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine Fin.cases h0 (fun j => sub_eq_zero.1 <| congr_fun (eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hz.comp (Fin.succ_injective n))
      (v := fun j => v j.succ - w j.succ) fun k => by
        have h := (hv k k.isLt).trans (hw k k.isLt).symm
        simp only [Fin.sum_univ_succ, h0, add_right_inj] at h
        simp [sub_mul, sum_sub_distrib, h]) j) i

private noncomputable def E {ι : Type*} [Fintype ι] (z : ι → ℂ) (k : ℕ) : ℂ := (MvPolynomial.esymm ι ℂ k).eval z

private lemma E_top {ι : Type*} [Fintype ι] (z : ι → ℂ) : E z (Fintype.card ι) = ∏ i, z i := by
  rw [E, MvPolynomial.esymm, ← card_univ, powersetCard_self, sum_singleton]; simp

private lemma E_compl {ι : Type*} [Fintype ι] {z : ι → ℂ} (hu : ∀ i, ‖z i‖ = 1) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    E z (Fintype.card ι - k) = E z (Fintype.card ι) * conj (E z k) := by
  classical
  rw [E_top]; simp only [E, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, mul_sum]
  refine sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ (fun s => by simp only [mem_powersetCard_univ, Equiv.coe_fn_mk, card_compl]; have := s.card_le_univ; omega) fun s _ => ?_
  change ∏ i ∈ s, z i = (∏ i, z i) * ∏ i ∈ sᶜ, conj (z i)
  rw [← prod_mul_prod_compl s, mul_assoc, ← prod_mul_distrib]; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]

private lemma expan {ι : Type*} [Fintype ι] (z : ι → ℂ) (x : ℂ) :
    ∏ i, (x - z i) = ∑ k ∈ range (Fintype.card ι + 1), (-1 : ℂ) ^ k * (E z k * x ^ (Fintype.card ι - k)) := by
  have coeff (k) : (univ.val.map z).esymm k = E z k := by simp [esymm_map_val, E, MvPolynomial.esymm]
  simpa only [prod_eq_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Multiset.card_map, card_val, card_univ, coeff] using
    congrArg (Polynomial.eval x) (univ.val.map z).prod_X_sub_X_eq_sum_esymm

private lemma paired {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → ℂ} {v : κ → ℂ} {m : ℕ} (hm : 0 < m)
    (hU : Fintype.card ι = m) (hV : Fintype.card κ = m) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (h1 : 1 ∈ Set.range u) (hd : 1 ∉ Set.range v) (hs : ∀ k < m, ∑ i, u i ^ k = ∑ i, v i ^ k) :
    Set.range u = {x | x ^ m = 1} ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧ Set.range v = {x | x ^ m = c} := by
  have nwt {α : Type} [Fintype α] (z : α → ℂ) (k : ℕ) : (k : ℂ) * E z k = (-1) ^ (k + 1) * ∑ a ∈ (antidiagonal k).filter (·.1 < k), (-1) ^ a.1 * E z a.1 * ∑ i, z i ^ a.2 := by
    simpa only [E, MvPolynomial.psum, map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.eval_X] using congrArg (MvPolynomial.eval z) (MvPolynomial.mul_esymm_eq_sum α ℂ k)
  have eqE (k) (hk : k < m) : E u k = E v k := by
    induction k using Nat.strong_induction_on with | h k ih =>
      obtain rfl | hp := k.eq_zero_or_pos
      · simp [E]
      refine mul_left_cancel₀ (by exact_mod_cast hp.ne' : (k : ℂ) ≠ 0) ?_
      rw [nwt u k, nwt v k]; congr 1; refine sum_congr rfl fun a ha => ?_
      obtain ⟨hadd, hlt⟩ := mem_filter.1 ha; have := mem_antidiagonal.1 hadd; rw [ih _ hlt (by omega), hs _ (by omega)]
  have htop : E u m ≠ E v m := fun h => by
    have he : ∏ i, (1 - u i) = ∏ i, (1 - v i) := by
      rw [expan, expan, hU, hV]; refine sum_congr rfl fun k hk => ?_
      obtain hk | rfl := lt_or_eq_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
      · rw [eqE k hk]
      · rw [h]
    obtain ⟨i, hi⟩ := h1; rw [prod_eq_zero (mem_univ i) (by simp [hi]), eq_comm, prod_eq_zero_iff] at he
    obtain ⟨j, _, hj⟩ := he; exact hd ⟨j, (sub_eq_zero.1 hj).symm⟩
  have zc (k) (hk0 : 0 < k) (hk : k < m) : E u k = 0 ∧ E v k = 0 := by
    have h := E_compl hu (k := k) (by omega); have h' := E_compl hv (k := k) (by omega)
    simp only [hU, hV] at h h'; rw [eqE _ (by omega), eqE k hk, h', ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero] at h
    have hz : E v k = 0 := by simpa [htop.symm] using h
    exact ⟨(eqE k hk).trans hz, hz⟩
  have rng {α : Type} [Fintype α] {z : α → ℂ} (hc : Fintype.card α = m) (hz : ∀ k, 0 < k → k < m → E z k = 0) :
      Set.range z = {x | x ^ m = -((-1) ^ m * E z m)} := by
    ext x
    have hp : ∏ i, (x - z i) = x ^ m - (-((-1) ^ m * E z m)) := by
      rw [expan, hc, ← sum_subset (by simp [insert_subset_iff] : ({0, m} : Finset ℕ) ⊆ range (m + 1))]
      · simp [sum_pair hm.ne, E]
      · intro k hk hnot; simp at hk hnot; simp [hz k (by omega) (by omega)]
    have h : (∏ i, (x - z i)) = 0 ↔ x ^ m = -((-1) ^ m * E z m) := by rw [hp, sub_eq_zero]
    simp only [prod_eq_zero_iff, mem_univ, true_and, sub_eq_zero] at h
    exact (exists_congr fun _ => eq_comm).trans h
  have hru := rng hU fun k h k' => (zc k h k').1
  have hrv := rng hV fun k h k' => (zc k h k').2
  rw [hru] at h1; have hc : -((-1 : ℂ) ^ m * E u m) = 1 := by simpa using h1.symm
  exact ⟨by simpa [hc] using hru, -((-1) ^ m * E v m), by simp [← hV, E_top, norm_pow, norm_prod, hv],
    fun h => htop (mul_left_cancel₀ (by simp) (neg_injective (hc.trans h.symm))), hrv⟩

private lemma ord {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : z 0 = 1) {a b : ℕ} (hab : a < b)
    (ha : ∀ k < n - 1, ∑ i, z i ^ (a + k) = 0) (hb : ∀ k < n - 1, ∑ i, z i ^ (b + k) = 0) :
    Erdos974.IsTuranConfiguration z := by
  classical
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by have := NeZero.pos n; omega
  · simp [Erdos974.IsTuranConfiguration, show z = fun _ => 1 from funext fun i => by simpa [i.fin_one_eq_zero] using hz]
  have ha0 : 0 < a := by by_contra! h; have h' := ha 0 (by omega); simp [show a = 0 by omega] at h'; omega
  have hdn : Injective z ∧ ∀ i, z i ≠ 0 := by
    let S := univ.image z; let T := S.erase 0
    have hS : #S ≤ n := card_image_le.trans (by simp)
    have hT : #T = n := by
      have hle : #T ≤ n := card_erase_le.trans hS; by_contra hne
      let w (x : ℂ) : ℂ := #{i | z i = x} * x ^ a
      have mom (k) (hk : k < Fintype.card T) : ∑ x : T, w x * (x : ℂ) ^ k = 0 := by
        have hk' : k < #T := by simpa using hk
        rw [sum_coe_sort T (fun x => w x * x ^ k), ← ha k (by omega)]
        calc ∑ x ∈ T, w x * x ^ k = ∑ x ∈ S, w x * x ^ k := sum_subset (erase_subset _ _) fun x hx hxt => by simp [show x = 0 by simpa [T, hx] using hxt, w, ha0.ne']
          _ = ∑ i, z i ^ (a + k) := by rw [← sum_fiberwise_of_maps_to' (s := univ) (t := S) (g := z) (by simp [S]) (· ^ (a + k))]; simp [w, pow_add, mul_assoc, nsmul_eq_mul]
      have h := v_zero Subtype.val_injective mom ⟨1, mem_erase.2 ⟨one_ne_zero, mem_image.2 ⟨0, mem_univ _, hz⟩⟩⟩
      exact absurd hz ((by simpa [w] using h : ∀ x, z x ≠ 1) 0)
    have hc : #S = n := hS.antisymm (hT ▸ card_erase_le)
    refine ⟨by simpa using (card_image_iff (s := univ) (f := z)).1 (by simpa using hc), fun i hi => by
      have : #T < #S := card_erase_lt_of_mem (mem_image.2 ⟨i, mem_univ _, hi⟩); omega⟩
  obtain ⟨hi, hnz⟩ := hdn
  have wtd {c : ℕ} (h : ∀ k < n - 1, ∑ i, z i ^ (c + k) = 0) (k) (hk : k < n - 1) : ∑ i, z i ^ c * z i ^ k = 0 := by simpa only [pow_add] using h k hk
  have hu (i) : ‖z i‖ = 1 := norm_eq_one_of_pow_eq_one (n := b - a)
    (by rw [pow_sub₀ _ (hnz i) hab.le, ← w_eq hi (wtd ha) (wtd hb) (by simp [hz]) i, mul_inv_cancel₀ (pow_ne_zero _ (hnz i))]) (by omega)
  have hp (i) : z i ^ (2 * a + (n - 2)) = 1 := by
    let e := a + (n - 2)
    have ref (k) (hk : k < n - 1) : ∑ i, (z i)⁻¹ ^ e * z i ^ k = 0 := by
      have h := congrArg (starRingEnd ℂ) (ha (n - 2 - k) (by omega))
      simp only [map_sum, map_pow, map_zero] at h; rw [← h]; refine sum_congr rfl fun i _ => ?_
      rw [← inv_eq_conj (hu i), show a + (n - 2 - k) = e - k by dsimp [e]; omega, inv_pow_sub₀ (hnz i) (by dsimp [e]; omega), inv_pow]
    rw [show 2 * a + (n - 2) = a + e by dsimp [e]; omega, pow_add, w_eq hi (wtd ha) ref (by simp [hz]) i, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hnz i))]
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ?_⟩
  · let v (i : Fin n) := z i ^ (a + m)
    have vsq (i) : v i ^ 2 = z i := by change (z i ^ (a + m)) ^ 2 = z i; rw [← pow_mul, show (a + m) * 2 = (2 * a + (n - 2)) + 1 by omega, pow_succ, hp, one_mul]
    have vu (i) : ‖v i‖ = 1 := by simp [v, norm_pow, hu]
    have vneg : 1 ∉ Set.range (fun i => -v i) := fun ⟨i, hi'⟩ => by
      have h : v i = -1 := by linear_combination -hi'
      have hzi : z i = z 0 := by rw [← vsq i, h, hz]; norm_num
      norm_num [hi hzi, v, hz] at hi'
    have mom (k) (hk : k < n) : ∑ i, v i ^ k = ∑ i, (-v i) ^ k := by
      rcases Nat.even_or_odd k with he | ⟨l, rfl⟩
      · simp [he.neg_pow]
      have h : ∑ i, v i ^ (2 * l + 1) = 0 := by
        have hz0 := congrArg (starRingEnd ℂ) (ha (m - 1 - l) (by omega))
        simp only [map_sum, map_zero] at hz0; rw [← hz0]; refine sum_congr rfl fun i _ => ?_
        rw [pow_succ, pow_mul, vsq]; dsimp [v]
        rw [map_pow, ← inv_eq_conj (hu i), inv_pow]
        exact eq_inv_of_mul_eq_one_left (by simpa only [← pow_add, show l + (a + m) + (a + (m - 1 - l)) = 2 * a + (n - 2) by omega] using hp i)
      simp [(show Odd (2 * l + 1) from ⟨l, rfl⟩).neg_pow, sum_neg_distrib, h]
    have hr := (paired (m := n) (NeZero.pos n) (by simp) (by simp) vu (fun i => by simp [vu]) ⟨0, by simp [v, hz]⟩ vneg mom).1
    have rts (i) : z i ^ n = 1 := by have hv : v i ∈ {x | x ^ n = (1 : ℂ)} := hr ▸ ⟨i, rfl⟩; rw [← vsq, pow_right_comm, show v i ^ n = 1 from hv, one_pow]
    have ht : univ.image z = Polynomial.nthRootsFinset n 1 := eq_of_subset_of_card_le
      (by simp [subset_iff, Polynomial.mem_nthRootsFinset (NeZero.pos n), rts])
      (by rw [card_image_of_injective _ hi, card_fin, Polynomial.nthRootsFinset]; exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..))
    ext x; simpa [Polynomial.mem_nthRootsFinset (NeZero.pos n)] using Finset.ext_iff.1 ht x
  · have hm0 : 0 < m := by have := NeZero.pos n; omega
    let r := a + (m - 1)
    have sgn (i) : z i ^ r = 1 ∨ z i ^ r = -1 := by rw [← sq_eq_one_iff, ← pow_mul, show r * 2 = 2 * a + (n - 2) by dsimp [r]; omega]; exact hp i
    let S : Finset (Fin n) := {i | z i ^ r = 1}; let T := Sᶜ; let u (i : S) := z i; let v (i : T) := z i
    have mS {i} (hi : i ∈ S) : z i ^ r = 1 := by simpa [S] using hi
    have mT {i} (hi : i ∈ T) : z i ^ r = -1 := (sgn i).resolve_left (by simpa [T, S] using hi)
    have mom (k) (hk : k < m) : ∑ i, u i ^ k = ∑ i, v i ^ k := by
      have h := ha (m - 1 + k) (by omega); rw [show a + (m - 1 + k) = r + k by simp [r, add_assoc], ← sum_add_sum_compl S] at h
      have hs' : ∑ i ∈ S, z i ^ (r + k) = ∑ i ∈ S, z i ^ k := sum_congr rfl fun i hi => by rw [pow_add, mS hi, one_mul]
      have ht' : ∑ i ∈ T, z i ^ (r + k) = -(∑ i ∈ T, z i ^ k) := by rw [← sum_neg_distrib]; exact sum_congr rfl fun i hi => by rw [pow_add, mT hi, neg_one_mul]
      rw [hs', ht', add_neg_eq_zero] at h; simpa only [u, v, sum_coe_sort _ (z · ^ k)] using h
    have same : #S = #T := by simpa using mom 0 hm0
    have hcs : #S + #T = n := by simpa only [Fintype.card_fin] using S.card_add_card_compl
    have hU : Fintype.card S = m := by simp only [Fintype.card_coe]; omega
    have hV : Fintype.card T = m := by simp only [Fintype.card_coe]; omega
    obtain ⟨hru, c, hc, hc1, hrv⟩ := paired hm0 hU hV (fun i => hu i) (fun i => hu i) ⟨⟨0, by simp [S, hz]⟩, hz⟩
      (fun ⟨i, hi'⟩ => by have h := mT i.2; norm_num [show z i = 1 from hi'] at h) mom
    refine ⟨c, hc, hc1, ?_⟩; rw [show n / 2 = m by omega, ← hru, ← hrv]; ext x
    exact ⟨fun ⟨i, e⟩ => if hi : i ∈ S then Or.inl ⟨⟨i, hi⟩, e⟩ else Or.inr ⟨⟨i, mem_compl.2 hi⟩, e⟩, fun h => h.elim (fun ⟨i, e⟩ => ⟨i, e⟩) fun ⟨i, e⟩ => ⟨i, e⟩⟩

theorem OMA.solution : type_of% @Erdos974.erdos_974.variants.two_tuples := by
  intro _ _ _ hz _ _ hab ha hb
  exact (lt_or_gt_of_ne hab).elim (fun h => ord hz h ha hb) fun h => ord hz h hb ha

end

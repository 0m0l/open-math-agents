import OMAStatements.S_mo_405649

open OMA.S_mo_405649
open Filter Ideal
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_405649.main := by
  classical
  intro O Γ₀ _ _ p _ _ _ v hO π hπ hpπ hc ι terms a b f r hrπ hr hf hold ht hs
  have hp : p.Prime := Fact.out
  change 0 < v π.untilt at hπ
  change v π.untilt ≤ r at hrπ
  change ∀ i, v (terms i).untilt ≤ r * v f at ht
  have hpos : 0 < r * v f := mul_pos (hπ.trans_le hrπ) hf
  have hlt : r * v f < v f := by
    simpa using mul_lt_mul_of_pos_right hr hf
  have hpv : v (p : O) ≤ v π.untilt := by
    obtain ⟨k, hk⟩ := hpπ
    rw [hk, map_mul]
    simpa using mul_le_mul_of_nonneg_left (hO k) (zero_le : 0 ≤ v π.untilt)
  obtain ⟨m, -, hm⟩ := (Ideal.hasBasis_nhds_zero_adic (Ideal.span {π.untilt})).mem_iff.mp (hc _ hpos)
  have hsmall : v π.untilt ^ m < r * v f := by
    have hx : π.untilt ^ m ∈ (Ideal.span {π.untilt}) ^ m := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    have hx' := hm hx
    simpa only [Set.mem_setOf_eq, map_pow] using hx'
  let N := p ^ m
  have hN : N ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hpn : v (p : O) ^ N ≤ r * v f :=
    (pow_le_pow_left₀ (zero_le) hpv _).trans
      ((pow_le_pow_of_le_one zero_le (hO π.untilt) (Nat.lt_pow_self hp.one_lt).le).trans hsmall.le)
  let e := (frobeniusEquiv (PreTilt O p) p).symm
  let u := fun x : PreTilt O p => ((e^[m]) x).untilt
  have hu (x : PreTilt O p) : u x ^ N = x.untilt :=
    PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x m
  have hvu (x : PreTilt O p) : v (u x) ^ N = v x.untilt := by
    rw [← map_pow, hu]
  have herr (x y : PreTilt O p) : v (u (x + y) - (u x + u y)) ≤ v (p : O) := by
    have he : e^[m] (x + y) = e^[m] x + e^[m] y := by
      exact iterate_map_add e m x y
    have hmod : (p : O) ∣ u (x + y) - (u x + u y) := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp
      simp [u, he]
    obtain ⟨k, hk⟩ := hmod
    rw [hk, map_mul]
    simpa using mul_le_mul_of_nonneg_left (hO k) (zero_le : 0 ≤ v (p : O))
  have hadd (x y : PreTilt O p) (hx : v x.untilt ≤ r * v f)
      (hy : v y.untilt ≤ r * v f) : v (x + y).untilt ≤ r * v f := by
    rw [← hvu] at hx hy ⊢
    have h' : v (u (x + y)) ≤ max (max (v (u x)) (v (u y))) (v (p : O)) := by
      calc
        v (u (x + y)) = v ((u x + u y) + (u (x + y) - (u x + u y))) := by ring_nf
        _ ≤ max (max (v (u x)) (v (u y))) (v (p : O)) :=
          v.map_add_le ((v.map_add _ _).trans (le_max_left _ _))
            ((herr x y).trans (le_max_right _ _))
    apply (pow_le_pow_left₀ (zero_le) h' N).trans
    rcases max_cases (max (v (u x)) (v (u y))) (v (p : O)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      rcases max_cases (v (u x)) (v (u y)) with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h]
      · rwa [h]
    · rwa [h]
  have hfin (s : Finset ι) : v (∑ i ∈ s, terms i).untilt ≤ r * v f := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change v (Perfection.teichmuller₀ p (Ideal.span {(p : O)}) 0) ≤ _
      rw [map_zero, map_zero]
      exact hpos.le
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using hadd (terms i) _ (ht i) ih
  have hnb : (fun y : PreTilt O p => b + y) '' (((Ideal.span {π}) ^ m : Ideal (PreTilt O p)) : Set (PreTilt O p))
      ∈ @nhds (PreTilt O p) (Ideal.span {π}).adicTopology b :=
    (Ideal.hasBasis_nhds_adic (Ideal.span {π}) b).mem_iff.mpr ⟨m, trivial, Set.Subset.rfl⟩
  obtain ⟨s, h_s⟩ := Filter.eventually_atTop.mp (hs hnb)
  obtain ⟨c, hc', hc_eq⟩ := h_s s le_rfl
  change c ∈ (Ideal.span {π}) ^ m at hc'
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc'
  obtain ⟨k, rfl⟩ := hc'
  change b + π ^ m * k = (∑ i ∈ s, terms i) at hc_eq
  have hbeq : b = (∑ i ∈ s, terms i) + π ^ m * (-k) := by
    rw [← hc_eq]
    ring
  have hb : v b.untilt ≤ r * v f := by
    rw [hbeq]
    apply hadd _ _ (hfin s)
    simp only [map_mul, map_pow]
    have hh : v π.untilt ^ m * v (-k).untilt ≤ v π.untilt ^ m := by
      simpa using mul_le_mul_of_nonneg_left (hO ((-k).untilt)) (zero_le : 0 ≤ v π.untilt ^ m)
    exact hh.trans hsmall.le
  have ha : v a.untilt = v f :=
    (v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact hold.trans_lt hlt))
  let d := u (a + b) - u a
  have hd : v d ≤ max (v (u b)) (v (p : O)) := by
    calc
      v d = v (u b + (u (a+b) - (u a + u b))) := by congr 1; dsimp [d]; ring
      _ ≤ _ := v.map_add_le (le_max_left _ _) ((herr a b).trans (le_max_right _ _))
  have hdp : v d ^ N ≤ r * v f := by
    apply (pow_le_pow_left₀ (zero_le) hd N).trans
    rcases max_cases (v (u b)) (v (p : O)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, hvu]; exact hb
    · rwa [h]
  have hda : v d ≤ v (u a) := by
    apply le_of_pow_le_pow_left₀ hN (zero_le)
    rw [hvu, ha]
    exact hdp.trans hlt.le
  have herror : v ((a+b).untilt - a.untilt) ≤ r * v f := by
    rw [← hu (a+b), ← hu a]
    have heq : u (a+b) = d + u a := by dsimp [d]; ring
    rw [heq, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, add_sub_cancel_right]
    apply v.map_sum_le
    intro i hi
    have hi' : i + 1 ≤ N := by simpa using Finset.mem_range.mp hi
    by_cases h : i + 1 = N
    · simpa [h] using hdp
    · have hdvd : p ∣ N.choose (i+1) := hp.dvd_choose_pow (by omega) h
      obtain ⟨k', hk'⟩ := hdvd
      rw [hk', Nat.cast_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
      have hx : v d ^ (i+1) * v (u a) ^ (N-(i+1)) ≤ v f := by
        calc
          _ ≤ v (u a) ^ (i+1) * v (u a) ^ (N-(i+1)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hda _) zero_le
          _ = v f := by rw [← pow_add, Nat.add_sub_of_le hi', hvu, ha]
      have hh : v (p : O) * v (k' : O) ≤ v (p : O) := by
        simpa using mul_le_mul_of_nonneg_left (hO (k' : O)) (zero_le : 0 ≤ v (p : O))
      have hy : v (p : O) * v (k' : O) ≤ r := hh.trans (hpv.trans hrπ)
      calc
        _ ≤ v f * r := mul_le_mul' hx hy
        _ = _ := mul_comm _ _
  rw [show f - (a + b).untilt = (f - a.untilt) - ((a+b).untilt - a.untilt) by ring]
  exact v.map_sub_le hold herror

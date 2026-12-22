import OMAStatements.S_mo_219283

open scoped BigOperators

namespace OMA.S_mo_219283

section Fourier

variable {L M H : Type*} [Field L] [CommGroup M] [Fintype M] [Group H]

private theorem groupElement_mul (x y : H) :
    (groupElement (x * y) : MonoidAlgebra L H) = groupElement x * groupElement y := by
  simp [groupElement]

private theorem projector_eigen (τ : M →* H) (χ : M →* Lˣ) (u : M) :
    projector τ χ * groupElement (τ u) = (↑(χ u) : L) • projector τ χ := by
  unfold projector
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ ?_
  intro t
  rw [smul_mul_assoc, ← groupElement_mul, ← map_mul, smul_smul]
  congr 1
  change (↑((χ t)⁻¹) : L) = (↑(χ u) : L) * ↑((χ (t * u))⁻¹)
  simp [map_mul, mul_inv_rev, mul_comm]

open Classical in
private theorem projector_mul (τ : M →* H) (χ η : M →* Lˣ)
    (hcard : (Fintype.card M : L) = 1) :
    projector τ χ * projector τ η = if χ = η then projector τ χ else 0 := by
  classical
  have hterm : ∀ t : M,
      projector τ χ * ((↑((η t)⁻¹) : L) • groupElement (τ t)) =
        ((↑((η t)⁻¹) : L) * (↑(χ t) : L)) • projector τ χ := by
    intro t
    rw [mul_smul_comm, projector_eigen, smul_smul]
  have hprod : projector τ χ * projector τ η =
      (∑ t : M, (↑((η t)⁻¹) : L) * (↑(χ t) : L)) • projector τ χ := by
    conv_lhs => rw [show projector τ η = ∑ t : M,
      (↑((η t)⁻¹) : L) • groupElement (τ t) from rfl]
    simp only [Finset.mul_sum, hterm, Finset.sum_smul]
  by_cases h : χ = η
  · subst η
    simp [hprod, hcard]
  · rw [if_neg h, hprod]
    have hex : ∃ t : M, χ t ≠ η t := by
      by_contra! hh
      exact h (MonoidHom.ext hh)
    obtain ⟨u, hu⟩ := hex
    let F (t : M) : L := ↑((η t)⁻¹ * χ t)
    have hF : ∀ t : M, F (t * u) = F t * F u := by
      intro t
      simp [F, map_mul, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    have hs : (∑ t : M, F t) = (∑ t : M, F t) * F u := by
      have hperm : (∑ t : M, F (t * u)) = ∑ t : M, F t :=
        Fintype.sum_equiv (Equiv.mulRight u) _ _ (fun _ => rfl)
      calc
        (∑ t : M, F t) = ∑ t : M, F (t * u) := hperm.symm
        _ = (∑ t : M, F t) * F u := by simp only [hF, Finset.sum_mul]
    have hne : F u ≠ 1 := by
      intro hh
      have hv : (η u)⁻¹ * χ u = 1 := Units.val_injective hh
      apply hu
      calc
        χ u = η u * ((η u)⁻¹ * χ u) := by group
        _ = η u := by simp [hv]
    have hz : (∑ t : M, F t) = 0 := by
      by_contra hh
      apply hne
      simpa using (mul_left_cancel₀ hh (hs.symm.trans (mul_one _).symm))
    simpa [F, Units.val_mul] using congrArg (fun v : L => v • projector τ χ) hz

private theorem move_projector (τ : M →* H) (s : H) (r : M ≃* M)
    (h : ∀ t, s⁻¹ * τ t * s = τ (r t)) (χ : M →* Lˣ) :
    groupElement s * projector τ χ =
      projector τ (χ.comp r.toMonoidHom) * groupElement s := by
  unfold projector
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv r.symm.toEquiv _ _ ?_
  intro t
  have hm : s * τ t = τ (r.symm t) * s := by
    have hh := congrArg (fun a : H => s * a) (h (r.symm t))
    simpa [mul_assoc] using hh.symm
  simp only [mul_smul_comm, smul_mul_assoc, ← groupElement_mul]
  rw [hm]
  simp

omit [Fintype M] in
private theorem power_conjugation (τ : M →* H) (s : H) (q : M ≃* M)
    (h : ∀ t, s⁻¹ * τ t * s = τ (q t)) (j : ℕ) (t : M) :
    (s ^ j)⁻¹ * τ t * s ^ j = τ ((q ^ j) t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ s, pow_succ' q]
    change (s ^ j * s)⁻¹ * τ t * (s ^ j * s) = τ (q ((q ^ j) t))
    rw [show (s ^ j * s)⁻¹ * τ t * (s ^ j * s) =
      s⁻¹ * ((s ^ j)⁻¹ * τ t * s ^ j) * s by group, ih, h]

omit [CommGroup M] [Group H] in
private theorem coefficient_at (f j₀ : ℕ) (hj : j₀ < f) (g : ℕ → M → H)
    (a : ℕ → M → L) (t₀ : M)
    (he : ∀ j < f, ∀ t, g j t = g j₀ t₀ → j = j₀ ∧ t = t₀) :
    (∑ j ∈ Finset.range f, ∑ t : M, MonoidAlgebra.single (g j t) (a j t) :
        MonoidAlgebra L H).coeff (g j₀ t₀) = a j₀ t₀ := by
  classical
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single t₀]
    · simp
    · intro t _ ht
      exact if_neg (fun h => ht (he j₀ hj t h).2)
    · simp
  · intro j hj' hne
    exact Finset.sum_eq_zero (fun t _ => if_neg (fun h => hne (he j (Finset.mem_range.mp hj') t h).1))
  · simp [hj]

end Fourier

private theorem gen_pow (n j : ℕ) : gen n ^ j = Multiplicative.ofAdd (j : ZMod n) := by
  change Multiplicative.ofAdd (j • (1 : ZMod n)) = _
  rw [nsmul_one]

@[simp] private theorem cycleHom_gen {H : Type*} [CommGroup H] (n : ℕ) (u : H) (hu : u ^ n = 1) :
    cycleHom n u hu (gen n) = u := by
  change (cycleLift n u hu 1).toMul = u
  unfold cycleLift
  rw [← Int.cast_one (R := ZMod n), ZMod.lift_coe]
  simp

private theorem doubling_period (f : ℕ) [NeZero f] : doublingUnit f ^ f = 1 :=
  (doublingData f).property

section Concrete

variable {f f0 : ℕ} [NeZero f] {z : Kˣ} (hz : IsPrimitiveRoot z (inertiaOrder f))

private theorem cycleHom_val {H : Type*} [CommGroup H] {n : ℕ} [NeZero n]
    (u : H) (hu : u ^ n = 1) (t : ZMod n) :
    cycleHom n u hu (Multiplicative.ofAdd t) = u ^ t.val := by
  have ht : gen n ^ t.val = Multiplicative.ofAdd t := by
    rw [gen_pow, ZMod.natCast_zmod_val]
  rw [← ht, map_pow, cycleHom_gen]

private theorem character_injective : Function.Injective (character z hz) := by
  intro k l he
  have hh := congrArg (fun χ : Cycle (inertiaOrder f) →* Kˣ => χ (gen (inertiaOrder f))) he
  change cycleHom _ z hz.pow_eq_one (Multiplicative.ofAdd (k * 1)) =
    cycleHom _ z hz.pow_eq_one (Multiplicative.ofAdd (l * 1)) at hh
  simp only [mul_one, cycleHom_val] at hh
  exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hh)

omit [NeZero f] in
private theorem character_move (u : (ZMod (inertiaOrder f))ˣ) (k : ZMod (inertiaOrder f)) :
    (character z hz k).comp (unitAction _ u).toMonoidHom = character z hz ((↑u : _) * k) := by
  apply MonoidHom.ext
  intro t
  change cycleHom _ z hz.pow_eq_one (Multiplicative.ofAdd (k * (↑u * t.toAdd))) =
    cycleHom _ z hz.pow_eq_one (Multiplicative.ofAdd ((↑u * k) * t.toAdd))
  rw [mul_left_comm k, ← mul_assoc]

omit [NeZero f] in
private theorem character_neg (k : ZMod (inertiaOrder f)) (t : Cycle (inertiaOrder f)) :
    character z hz (-k) t = (character z hz k t)⁻¹ := by
  change cycleHom _ z hz.pow_eq_one (Multiplicative.ofAdd (-k * t.toAdd)) =
    (cycleHom _ z hz.pow_eq_one (Multiplicative.ofAdd (k * t.toAdd)))⁻¹
  rw [neg_mul, ← map_inv]
  rfl

private theorem sigma_pow (j : ℕ) :
    sigma f f0 ^ j = (1, SemidirectProduct.inr (gen f ^ j)) := by
  apply Prod.ext
  · change (1 : Cycle 2) ^ j = 1
    simp
  · change SemidirectProduct.inr (gen f) ^ j = SemidirectProduct.inr (gen f ^ j)
    exact (map_pow _ _ _).symm

private theorem sigma_period : sigma f f0 ^ f = 1 := by
  rw [sigma_pow, gen_pow, ZMod.natCast_self]
  simp

private theorem inertia_sigma (j : ℕ) (t : Cycle (inertiaOrder f)) :
    inertia f f0 t * sigma f f0 ^ j = normalForm f f0 (1, t, gen f ^ j) := by
  rw [sigma_pow]
  apply Prod.ext
  · change (1 : Cycle 2) * 1 = 1
    simp
  · change SemidirectProduct.inl t * SemidirectProduct.inr (gen f ^ j) = _
    exact (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm

private theorem normal_injective (i j : ℕ) (hi : i < f) (hj : j < f)
    (t u : Cycle (inertiaOrder f))
    (he : inertia f f0 t * sigma f f0 ^ i = inertia f f0 u * sigma f f0 ^ j) :
    i = j ∧ t = u := by
  rw [inertia_sigma, inertia_sigma] at he
  have h := (normalForm f f0).injective he
  have hgen := congrArg (fun p : Cycle 2 × Cycle (inertiaOrder f) × Cycle f => p.2.2) h
  change gen f ^ i = gen f ^ j at hgen
  rw [gen_pow, gen_pow] at hgen
  have hval := congrArg (fun t : Cycle f => t.toAdd.val) hgen
  change (i : ZMod f).val = (j : ZMod f).val at hval
  rw [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj] at hval
  exact ⟨hval, congrArg (fun p : Cycle 2 × Cycle (inertiaOrder f) × Cycle f => p.2.1) h⟩

private theorem conjugate (t : Cycle (inertiaOrder f)) :
    (sigma f f0)⁻¹ * inertia f f0 t * sigma f f0 =
      inertia f f0 (unitAction _ (conjugationUnit f f0) t) := by
  apply Prod.ext
  · change (1 : Cycle 2)⁻¹ * 1 * 1 = 1
    simp
  · change (SemidirectProduct.inr (gen f))⁻¹ * SemidirectProduct.inl t *
      SemidirectProduct.inr (gen f) = _
    rw [← map_inv, ← SemidirectProduct.inl_aut_inv]
    change SemidirectProduct.inl ((action f f0 (gen f))⁻¹ t) =
      SemidirectProduct.inl (unitAction _ (conjugationUnit f f0) t)
    rw [action, MonoidHom.comp_apply, cycleHom_gen, ← map_inv, inv_inv]

private theorem inertia_card : (Fintype.card (Cycle (inertiaOrder f)) : K) = 1 := by
  rw [Fintype.card_multiplicative, ZMod.card]
  have h : inertiaOrder f + 1 = 2 ^ f := by
    unfold inertiaOrder
    have := Nat.two_pow_pos f
    omega
  have hc := congrArg (fun n : ℕ => (n : K)) h
  have hzero : (2 : K) = 0 := CharP.cast_eq_zero K 2
  push_cast at hc
  rw [hzero, zero_pow (NeZero.ne f)] at hc
  have hh := congrArg (fun x : K => x - 1) hc
  have h2 : (1 : K) + 1 = 0 := (one_add_one_eq_two (R := K)).trans hzero
  rw [add_sub_cancel_right, zero_sub] at hh
  exact hh.trans (neg_eq_of_add_eq_zero_left h2)

open Classical in
private theorem a_mul (k l : ZMod (inertiaOrder f)) :
    a (f0 := f0) hz k * a hz l = if k = l then a hz k else 0 := by
  rw [a, a, projector_mul _ _ _ inertia_card]
  simp [(character_injective hz).eq_iff]

private theorem a_move (j : ℕ) (l : ZMod (inertiaOrder f)) :
    groupElement (sigma f f0 ^ j) * a hz l =
      a hz ((↑(conjugationUnit f f0 ^ j) : ZMod (inertiaOrder f)) * l) *
        groupElement (sigma f f0 ^ j) := by
  unfold a
  have h := power_conjugation (inertia f f0) (sigma f f0) (unitAction _ (conjugationUnit f f0))
    (conjugate (f := f) (f0 := f0)) j
  rw [← map_pow] at h
  rw [move_projector _ _ _ h, character_move]

private theorem star_single (c : R f f0) (g : G f f0) (hg : g.1 = 1) (v : K) :
    starMap c (MonoidAlgebra.single g v) = MonoidAlgebra.single g⁻¹ v := by
  change Finsupp.lsum K
    (fun t : G f f0 => (LinearMap.id : K →ₗ[K] K).smulRight
      ((if t.1 = 1 then 1 else c) * groupElement t⁻¹)) (Finsupp.single g v) = _
  rw [Finsupp.lsum_single]
  simp [LinearMap.smulRight_apply, hg, groupElement]

private theorem star_term (c : R f f0) (k : ZMod (inertiaOrder f)) (b : ℕ) :
    starMap c (a hz k * groupElement (sigma f f0 ^ b)) =
      groupElement ((sigma f f0 ^ b)⁻¹) * a hz (-k) := by
  unfold a projector
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← groupElement_mul, map_sum, map_smul]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ ?_
  intro t
  have h : (inertia f f0 t * sigma f f0 ^ b).1 = 1 := by rw [inertia_sigma]; rfl
  change (↑((character z hz k t)⁻¹) : K) •
      starMap c (MonoidAlgebra.single (inertia f f0 t * sigma f f0 ^ b) 1) = _
  rw [star_single c _ h]
  simp [character_neg, groupElement, mul_inv_rev, ← map_inv]

private theorem star_weighted (c : R f f0) (k : ZMod (inertiaOrder f)) (ν : ℕ) (b : ℕ → ℕ) :
    starMap c (weighted hz k ν b) = ∑ j ∈ Finset.range f, weight z j ν •
      (groupElement ((sigma f f0 ^ b j)⁻¹) * a hz (-label f j k)) := by
  simp only [weighted, map_sum, map_smul, star_term]

private theorem blocks_expansion (k : ZMod (inertiaOrder f)) (w : ℕ → K) :
    (∑ j ∈ Finset.range f, w j • (a hz (label f j k) * groupElement (sigma f f0 ^ j))) =
      ∑ j ∈ Finset.range f, ∑ t : Cycle (inertiaOrder f),
        MonoidAlgebra.single (inertia f f0 t * sigma f f0 ^ j)
          (w j * ↑((character z hz (label f j k) t)⁻¹)) := by
  simp only [a, projector, Finset.sum_mul, Finset.smul_sum,
    groupElement, MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single,
    smul_eq_mul, mul_one]

private theorem coefficient_blocks (k : ZMod (inertiaOrder f)) (w : ℕ → K) (j : ℕ) (hj : j < f) :
    (∑ i ∈ Finset.range f, w i •
      (a hz (label f i k) * groupElement (sigma f f0 ^ i))).coeff (sigma f f0 ^ j) = w j := by
  rw [blocks_expansion]
  simpa using coefficient_at f j hj (fun i t => inertia f f0 t * sigma f f0 ^ i)
    (fun i t => w i * ↑((character z hz (label f i k) t)⁻¹)) 1
    (fun i hi t he => normal_injective i j hi hj t 1 he)

private theorem coefficient_star (c : R f f0) (k : ZMod (inertiaOrder f)) (ν : ℕ) (hf : 1 < f) :
    (starMap c (A hz k ν)).coeff (sigma f f0)⁻¹ = weight z 1 ν := by
  change (starMap c (∑ i ∈ Finset.range f, weight z i ν •
    (a hz (label f i k) * groupElement (sigma f f0 ^ i)))).coeff _ = _
  rw [blocks_expansion]
  have hs (i : ℕ) (t : Cycle (inertiaOrder f)) (v : K) :
      starMap c (MonoidAlgebra.single (inertia f f0 t * sigma f f0 ^ i) v) =
        MonoidAlgebra.single (inertia f f0 t * sigma f f0 ^ i)⁻¹ v :=
    star_single c _ (by rw [inertia_sigma]; rfl) v
  simp only [map_sum, hs]
  simpa using coefficient_at f 1 hf (fun i t => (inertia f f0 t * sigma f f0 ^ i)⁻¹)
    (fun i t => weight z i ν * ↑((character z hz (label f i k) t)⁻¹)) 1
    (fun i hi t he => normal_injective i 1 hi hf t 1 (inv_injective he))

omit [NeZero f] in
include hz in
private theorem weight_ne (hf : 1 < f) (ho : Odd f) (ν : ℕ) :
    weight z 1 ν ≠ weight z (f - 1) ν := by
  have hf3 : 3 ≤ f := by obtain ⟨j, hj⟩ := ho; omega
  have ha : (2 : ℕ) ≤ 2 ^ (f - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ f - 1 by omega)
  have hb : 2 ^ f = 2 ^ (f - 1) * (2 : ℕ) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ]
  have hc : 2 ^ (f - 1) < inertiaOrder f := by unfold inertiaOrder; omega
  intro h
  unfold weight at h
  simp only [pow_add, pow_mul] at h
  have hh : (z : K) ^ (2 ^ (1 : ℕ)) = (z : K) ^ (2 ^ (f - 1)) :=
    (iterateFrobenius_inj K 2 ν) h
  have hu : z ^ (2 ^ (1 : ℕ)) = z ^ (2 ^ (f - 1)) := Units.val_injective hh
  have he := hz.pow_inj (show 2 ^ (1 : ℕ) < inertiaOrder f by simpa using ha.trans_lt hc) hc hu
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (show 1 < f - 1 by omega)).ne he

private theorem weight_nonzero (j ν : ℕ) : weight z j ν ≠ 0 :=
  pow_ne_zero _ (Units.ne_zero z)

omit [NeZero f] in
include hz in
private theorem weight_period (j ν : ℕ) : weight z j (ν + f) = weight z j ν := by
  have hpow : 2 ^ f = inertiaOrder f + 1 := by
    unfold inertiaOrder
    have := Nat.two_pow_pos f
    omega
  have hroot : (z : K) ^ (2 ^ f) = (z : K) := by
    have he : z ^ (2 ^ f) = z := by rw [hpow, pow_succ, hz.pow_eq_one, one_mul]
    exact congrArg (fun u : Kˣ => (u : K)) he
  unfold weight
  rw [show j + (ν + f) = f + (j + ν) by omega, pow_add, pow_mul, hroot]

private theorem shift_sigma (k : ZMod (inertiaOrder f)) (ν : ℕ) :
    A hz k (ν + 1) * groupElement (sigma f f0) =
      A hz ((↑(doublingUnit f)⁻¹ : ZMod (inertiaOrder f)) * k) ν := by
  let k' := (↑(doublingUnit f)⁻¹ : ZMod (inertiaOrder f)) * k
  let B (j : ℕ) := weight z j ν • (a hz (label f j k') * groupElement (sigma f f0 ^ j))
  have hlabel (j : ℕ) : label f (j + 1) k' = label f j k := by
    unfold k' label
    rw [pow_succ, Units.val_mul, mul_assoc, ← mul_assoc (↑(doublingUnit f) : ZMod (inertiaOrder f)),
      Units.mul_inv, one_mul]
  have hB : B f = B 0 := by
    have hw : weight z f ν = weight z 0 ν := by
      rw [← weight_period hz 0 ν]
      simp [weight, Nat.add_comm]
    have hl : label f f k' = label f 0 k' := by
      unfold label
      rw [doubling_period, pow_zero]
    unfold B
    rw [hw, hl, sigma_period, pow_zero]
  have he := (Finset.sum_range_succ B f).symm.trans (Finset.sum_range_succ' B f)
  rw [hB] at he
  change A hz k (ν + 1) * groupElement (sigma f f0) = ∑ j ∈ Finset.range f, B j
  rw [add_right_cancel he]
  unfold A weighted
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [B, id_eq, hlabel, smul_mul_assoc, mul_assoc, ← groupElement_mul, ← pow_succ]
  rw [show weight z j (ν + 1) = weight z (j + 1) ν by
    unfold weight
    rw [show j + (ν + 1) = j + 1 + ν by omega]]

open Classical in
private theorem project_sum (k l : ZMod (inertiaOrder f)) (ν : ℕ) :
    A (f0 := f0) hz k ν * a hz l =
      ∑ j ∈ Finset.range f,
        if label f j k = (↑(conjugationUnit f f0 ^ j) : ZMod (inertiaOrder f)) * l then
          weight z j ν • (a hz (label f j k) * groupElement (sigma f f0 ^ j)) else 0 := by
  unfold A weighted
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_mul_assoc, mul_assoc, a_move, ← mul_assoc, a_mul]
  split <;> simp_all

open Classical in
private theorem project_iff (k l : ZMod (inertiaOrder f)) (ν : ℕ) :
    (A (f0 := f0) hz k ν * a hz l = if k = l then A hz k ν else 0) ↔
      ∀ j < f, (label f j k =
        (↑(conjugationUnit f f0 ^ j) : ZMod (inertiaOrder f)) * l) ↔ k = l := by
  classical
  rw [project_sum]
  let p (j : ℕ) := label f j k = (↑(conjugationUnit f f0 ^ j) : ZMod (inertiaOrder f)) * l
  let v (j : ℕ) := if p j then weight z j ν else 0
  let w (j : ℕ) := if k = l then weight z j ν else 0
  have hv : (∑ j ∈ Finset.range f, if p j then weight z j ν •
      (a hz (label f j k) * groupElement (sigma f f0 ^ j)) else 0) =
      ∑ j ∈ Finset.range f, v j • (a hz (label f j k) * groupElement (sigma f f0 ^ j)) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : p j <;> simp [v, h]
  have hw : (if k = l then A (f0 := f0) hz k ν else 0) =
      ∑ j ∈ Finset.range f, w j • (a hz (label f j k) * groupElement (sigma f f0 ^ j)) := by
    by_cases h : k = l <;> simp [w, h, A, weighted]
  change ((∑ j ∈ Finset.range f, if p j then _ else 0) = _) ↔ ∀ j < f, p j ↔ _
  rw [hv, hw]
  constructor
  · intro he j hj
    have hh := congrArg (fun x : R f f0 => x.coeff (sigma f f0 ^ j)) he
    rw [coefficient_blocks hz _ _ _ hj, coefficient_blocks hz _ _ _ hj] at hh
    by_cases hp : p j <;> by_cases hk : k = l <;>
      simp_all [v, w, weight_nonzero, Ne.symm (weight_nonzero (z := z) j ν)]
  · intro he
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp [v, w, he j (Finset.mem_range.mp hj)]

private theorem diagonal_iff (k : ZMod (inertiaOrder f)) (ν : ℕ) (hf : 1 < f) :
    A (f0 := f0) hz k ν * a hz k = A hz k ν ↔
      label f 1 k = (↑(conjugationUnit f f0) : ZMod (inertiaOrder f)) * k := by
  have h := project_iff (f0 := f0) hz k k ν
  simp only [if_true, eq_self, iff_true] at h
  rw [h]
  constructor
  · intro he
    simpa using he 1 hf
  · intro he j hj
    clear hj
    have h₁ : (↑(doublingUnit f) : ZMod (inertiaOrder f)) * k =
        (↑(conjugationUnit f f0) : ZMod (inertiaOrder f)) * k := by
      simpa [label] using he
    unfold label
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (doublingUnit f), pow_succ' (conjugationUnit f f0), Units.val_mul,
        Units.val_mul, mul_assoc, mul_assoc, h₁, mul_left_comm, ih]

private theorem tau_eigen_iff (k : ZMod (inertiaOrder f)) (ν : ℕ) (hf : 1 < f) :
    (A hz k ν * groupElement (tau f f0) =
      (↑(character z hz k (gen (inertiaOrder f))) : K) • A hz k ν) ↔
      label f 1 k = (↑(conjugationUnit f f0) : ZMod (inertiaOrder f)) * k := by
  rw [← diagonal_iff (f0 := f0) hz k ν hf]
  let X : R f f0 := A hz k ν
  let χ := character z hz k
  let u := gen (inertiaOrder f)
  let s : K := ↑(χ u)
  change (X * groupElement (inertia f f0 u) = s • X) ↔ X * a hz k = X
  constructor
  · intro h
    have hp (n : ℕ) : X * groupElement (inertia f f0 (u ^ n)) = s ^ n • X := by
      induction n with
      | zero =>
        simp only [pow_zero, map_one, one_smul, groupElement, ← MonoidAlgebra.one_def, mul_one]
      | succ n ih =>
        rw [pow_succ u, map_mul, groupElement_mul, ← mul_assoc, ih, smul_mul_assoc,
          h, smul_smul, pow_succ]
    unfold a projector
    rw [Finset.mul_sum]
    calc
      _ = ∑ _t : Cycle (inertiaOrder f), X := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        change X * ((↑((χ t)⁻¹) : K) • groupElement (inertia f f0 t)) = X
        have ht : u ^ t.toAdd.val = t := by
          rw [show u = gen (inertiaOrder f) from rfl, gen_pow, ZMod.natCast_zmod_val]
          rfl
        rw [mul_smul_comm, ← ht, hp, map_pow, smul_smul]
        change ((↑((χ u ^ t.toAdd.val)⁻¹) : K) * (↑(χ u) : K) ^ t.toAdd.val) • X = X
        rw [← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]
      _ = X := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, inertia_card, one_smul]
  · intro h
    have he : a (f0 := f0) hz k * groupElement (inertia f f0 u) = s • a hz k :=
      projector_eigen (inertia f f0) χ u
    calc
      _ = (X * a hz k) * groupElement (inertia f f0 u) := by rw [h]
      _ = _ := by rw [mul_assoc, he, mul_smul_comm, h]

private theorem literal_premise (k l : ZMod (inertiaOrder f)) :
    (∀ x : ℤ, (↑(doublingUnit f ^ x) : ZMod (inertiaOrder f)) * k = -l) ↔
      k = 0 ∧ l = 0 := by
  constructor
  · intro h
    have h₀ : k = -l := by simpa using h 0
    have h₁ : 2 * k = -l := by
      have hh := h 1
      rw [zpow_one] at hh
      exact hh
    have hk : k = 0 := by linear_combination h₁ - h₀
    exact ⟨hk, by simpa [hk, eq_comm] using h₀⟩
  · rintro ⟨rfl, rfl⟩ x
    simp

private theorem printed_zero_index (c : R f f0)
    (hn : LinearIndependent (ZMod 2) (fun j : Fin f => weight z j.val 0)) :
    starMap c (weighted hz 0 f (fun _ => f)) * weighted hz 0 f (fun _ => f) ≠ 0 := by
  classical
  let w := ∑ j ∈ Finset.range f, weight z j 0
  have hw : w ≠ 0 := by
    intro he
    have hh : ∑ j : Fin f, (1 : ZMod 2) • weight z j.val 0 = 0 := by
      have hsum : w = ∑ j : Fin f, weight z j.val 0 :=
        Finset.sum_range (fun j => weight z j 0)
      simpa only [one_smul] using hsum.symm.trans he
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hn (fun _ => 1) hh
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne f)⟩)
  have hB : weighted (f0 := f0) hz 0 f (fun _ => f) = w • a hz 0 := by
    have hper (j : ℕ) : weight z j f = weight z j 0 := by simpa using weight_period hz j 0
    simp only [weighted, hper, label, mul_zero, sigma_period, groupElement,
      ← MonoidAlgebra.one_def, mul_one, ← Finset.sum_smul, w]
  have hS : starMap c (a hz 0) = a hz 0 := by
    simpa only [sigma_period, inv_one, groupElement, ← MonoidAlgebra.one_def, mul_one, one_mul,
      neg_zero] using star_term hz c 0 f
  have ha : a (f0 := f0) hz 0 ≠ 0 := by
    have hc : (a (f0 := f0) hz 0).coeff (inertia f f0 1) = 1 := by
      unfold a projector
      simp only [groupElement, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      rw [Finset.sum_eq_single (1 : Cycle (inertiaOrder f))]
      · simp
      · intro t _ ht
        apply if_neg
        intro he
        have hp := Nat.pos_of_ne_zero (NeZero.ne f)
        exact ht (normal_injective (f0 := f0) 0 0 hp hp t 1 (by simpa using he)).2
      · simp
    intro he
    rw [he] at hc
    exact zero_ne_one hc
  rw [hB, map_smul, hS, smul_mul_assoc, mul_smul_comm, a_mul, if_pos rfl]
  exact smul_ne_zero hw (smul_ne_zero hw ha)

private theorem signed_orthogonality (c : R f f0) (k l : ZMod (inertiaOrder f)) (ν μ : ℕ)
    (b b' : ℕ → ℕ)
    (hsep : ∀ x : ℤ, (↑(doublingUnit f ^ x) : ZMod (inertiaOrder f)) * k ≠ -l) :
    starMap c (weighted hz k ν b) * weighted hz l μ b' = 0 := by
  rw [star_weighted]
  have hdis (i j : ℕ) : -label f i k ≠ label f j l := by
    intro he
    apply hsep ((i : ℤ) - (j : ℤ))
    have hh : label f i k = -label f j l := by rw [← he, neg_neg]
    rw [zpow_sub, zpow_natCast, zpow_natCast, mul_comm (doublingUnit f ^ i),
      Units.val_mul, mul_assoc]
    change (↑((doublingUnit f ^ j)⁻¹) : ZMod (inertiaOrder f)) * label f i k = -l
    rw [hh, label, mul_neg, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [weighted, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [smul_mul_assoc, mul_smul_comm]
  rw [mul_assoc, ← mul_assoc (a hz _), a_mul, if_neg (hdis j i)]
  simp

end Concrete

private theorem example_residues :
    (2 : ZMod 7) ≠ 4 ∧ (1 : ZMod 7) ≠ 4 ∧ (2 : ZMod 7) = 4 * 4 := by decide

end OMA.S_mo_219283

open OMA.S_mo_219283 in
theorem OMA.solution : type_of% @OMA.S_mo_219283.main := by
  classical
  intro f f0 _ z hz c hf ho _
  refine ⟨fun k ν => star_weighted hz c k ν id, weight_ne hz hf ho, ?_, project_sum hz,
    project_iff hz, ?_, shift_sigma hz, ?_, fun k ν => tau_eigen_iff hz k ν hf,
    literal_premise, printed_zero_index hz c, ?_⟩
  · intro k ν h
    have hpow : sigma f f0 ^ (f - 1) = (sigma f f0)⁻¹ := by
      have he : sigma f f0 ^ (f - 1) * sigma f f0 = 1 := by
        rw [← pow_succ, show f - 1 + 1 = f by omega, sigma_period]
      simpa [mul_assoc] using congrArg (fun s : G f f0 => s * (sigma f f0)⁻¹) he
    have he := congrArg (fun x : R f f0 => x.coeff (sigma f f0)⁻¹) h
    rw [coefficient_star hz c k ν hf, ← hpow] at he
    change weight z 1 ν = (∑ j ∈ Finset.range f, weight z j ν •
      (a hz (label f j (-k)) * groupElement (sigma f f0 ^ j))).coeff _ at he
    rw [coefficient_blocks hz _ _ _ (by omega)] at he
    exact weight_ne hz hf ho ν he
  · intro ν h3 h2
    subst f
    subst f0
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have hp := (project_iff (f0 := 2) hz 1 1 ν).mp (by simpa using he)
      have hh := (hp 1 (by decide)).mpr rfl
      exact example_residues.1 hh
    · intro he
      have hk : (1 : ZMod (inertiaOrder 3)) ≠ 4 := example_residues.2.1
      have hp := (project_iff (f0 := 2) hz 1 4 ν).mp (by simpa [hk] using he)
      exact hk ((hp 1 (by decide)).mp example_residues.2.2)
    · rw [character_move, character_move]
      exact fun he => example_residues.1 (character_injective hz he)
  · intro k
    rw [shift_sigma (ν := 0)]
    unfold A weighted
    simp only [← weight_period hz _ 0, Nat.zero_add]
  · intro k l ν μ hs
    exact ⟨signed_orthogonality hz c k l ν μ id id hs,
      signed_orthogonality hz c k l ν μ (fun _ => ν) (fun _ => μ) hs⟩

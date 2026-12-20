import OMAStatements.S_mo_102531
import Mathlib

-- Problem: mo-102531
-- Upstream: https://mathoverflow.net/questions/102531
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial OMA.S_mo_102531
namespace OMA.Aux_mo_102531
variable {k : Type} [Field k] {d : k[X]}

lemma divisibility (G : Type) [Group G] (ι : Type) [Fintype ι]
    (L : ι → Type) [∀ i, Group (L i)] (φ : ∀ i, G →* L i)
    (H : ∀ i, Subgroup (L i)) [∀ i, (H i).Normal] :
    (⨅ i, (H i).comap (φ i)).index ∣ ∏ i : ι, (H i).index := by
  let f : G →* ∀ i, L i ⧸ H i :=
    MonoidHom.pi fun i => (QuotientGroup.mk' (H i)).comp (φ i)
  have e : (⨅ i, (H i).comap (φ i)) = f.ker := by
    ext x
    rw [Subgroup.mem_iInf, MonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => QuotientGroup.eq_one_iff (N := H i) (φ i x) |>.symm
  rw [e, Subgroup.index_ker]
  have h := f.range.card_subgroup_dvd_card
  rw [Nat.card_pi] at h
  exact h

lemma integral (x : FractionRing k[X])
    (h : ∀ (p : Ideal k[X]) [p.IsPrime], p ≠ ⊥ →
      ∃ w, atPrimeToFrac p w = x) : ∃ a : k[X], algebraMap k[X] _ a = x := by
  apply Algebra.mem_bot.mp
  rw [← IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot, Algebra.mem_iInf]
  intro v
  obtain ⟨w, rfl⟩ := h v.asIdeal v.ne_bot
  obtain ⟨⟨a,s⟩, hs⟩ := IsLocalization.surj v.asIdeal.primeCompl w
  refine ⟨a, s.val, s.property, ?_⟩
  rw [← div_eq_mul_inv, eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (v.asIdeal.primeCompl_le_nonZeroDivisors s.property))]
  simpa only [map_mul, AlgHom.commutes] using congrArg (atPrimeToFrac v.asIdeal) hs

lemma glue (z : NormTorus d (FractionRing k[X]))
    (h : ∀ (p : Ideal k[X]) [p.IsPrime], p ≠ ⊥ →
      ∃ w, NormTorus.map (atPrimeToFrac p) w = z) :
    ∃ a : NormTorus d k[X], NormTorus.map (Algebra.ofId k[X] (FractionRing k[X])) a = z := by
  obtain ⟨x,hx⟩ := integral z.x fun p _ hp => by
    obtain ⟨w,hw⟩ := h p hp
    exact ⟨w.x, congrArg NormTorus.x hw⟩
  obtain ⟨y,hy⟩ := integral z.y fun p _ hp => by
    obtain ⟨w,hw⟩ := h p hp
    exact ⟨w.y, congrArg NormTorus.y hw⟩
  have hn : x ^ 2 - d * y ^ 2 = 1 := by
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    rw [map_sub, map_mul, map_pow, map_pow, hx, hy, map_one]
    exact z.norm_eq_one
  refine ⟨⟨x,y,hn⟩, ?_⟩
  cases z
  exact NormTorus.mk.injEq .. |>.mpr ⟨hx,hy⟩

lemma signs {c : k} (hc : ∀ r : k, r ^ 2 ≠ c)
    (a : NormTorus (C c * X * (X - 1)) k[X]) : a.x = 1 ∨ a.x = -1 := by
  have h : a.x ^ 2 - C c * X * (X - 1) * a.y ^ 2 = 1 := a.norm_eq_one
  by_cases hy : a.y = 0
  · apply sq_eq_one_iff.mp
    simpa [hy] using h
  have hc0 : c ≠ 0 := by simpa [ne_comm] using hc 0
  have hn : (X - 1 : k[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : k)
  have hd : (1 : k[X]).degree < (C c * X * (X - 1) * a.y ^ 2).degree := by
    apply degree_lt_degree
    rw [natDegree_mul (by exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) X_ne_zero) hn)
      (pow_ne_zero _ hy), natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc0) X_ne_zero) hn,
      natDegree_mul (C_ne_zero.mpr hc0) X_ne_zero, natDegree_X, natDegree_one]
    omega
  have hl := congrArg leadingCoeff (sub_eq_iff_eq_add.mp h)
  rw [leadingCoeff_add_of_degree_lt hd, leadingCoeff_pow, leadingCoeff_mul,
    leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
    (show (X - 1 : k[X]).leadingCoeff = 1 by simpa using (monic_X_sub_C (1 : k)).leadingCoeff),
    leadingCoeff_pow, mul_one, mul_one] at hl
  exact False.elim (hc (a.x.leadingCoeff / a.y.leadingCoeff)
    (by rw [div_pow, div_eq_iff (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hy)), hl]))

def flipPoint (d : k[X]) (R : Type) [CommRing R] [Algebra k[X] R] :
    NormTorus d R := ⟨-1, 0, by simp⟩

lemma flip_x {R : Type} [CommRing R] [Algebra k[X] R] (a : NormTorus d R) :
    (a * flipPoint d R).x = -a.x := by
  change a.x * (-1) + algebraMap k[X] R d * a.y * 0 = _
  simp

lemma minus_out (ht : (2 : k) ≠ 0) (p : Ideal k[X]) [p.IsPrime] :
    (-1 : Localization.AtPrime p) - 1 ∉ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  let f := (algebraMap k[X] (Localization.AtPrime p)).comp C
  have hu : IsUnit ((-1 : Localization.AtPrime p) - 1) := by
    rw [show (-1 : Localization.AtPrime p) - 1 = f (-2) by rw [map_neg, map_ofNat]; ring]
    exact (neg_ne_zero.mpr ht).isUnit.map f
  exact fun h => h hu

lemma local_index (ht : (2 : k) ≠ 0) (p : Ideal k[X]) [p.IsPrime]
    (hd : algebraMap k[X] (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    (localIdentityComponent d p hd).index = 2 := by
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨flipPoint d _, minus_out ht p, fun b => ?_⟩
  let m := IsLocalRing.maximalIdeal (Localization.AtPrime p)
  have he : (-b.x - 1) * (b.x - 1) = -(algebraMap k[X] (Localization.AtPrime p) d * b.y ^ 2) := by
    linear_combination -b.norm_eq_one
  change (b * flipPoint d _).x - 1 ∈ m ∨ b.x - 1 ∈ m
  rw [flip_x, ← (inferInstance : m.IsPrime).mul_mem_iff_mem_or_mem, he]
  exact m.neg_mem (Ideal.mul_mem_right _ _ hd)

lemma global_index (ht : (2 : k) ≠ 0) (p q : Ideal k[X]) [p.IsPrime] [q.IsPrime]
    (hp : algebraMap k[X] (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p))
    (hq : algebraMap k[X] (Localization.AtPrime q) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (hs : ∀ a : NormTorus d k[X], a.x = 1 ∨ a.x = -1) :
    ((localIdentityComponent d p hp).comap
      (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime p))) ⊓
     (localIdentityComponent d q hq).comap
      (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime q)))).index = 2 := by
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨flipPoint d _, fun h => ?_, fun b => ?_⟩
  · apply minus_out ht p
    have hh : algebraMap k[X] (Localization.AtPrime p) (-1) - 1 ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p) := h.1
    rwa [map_neg, map_one] at hh
  · have good (a : NormTorus d k[X]) (ha : a.x = 1) (r : Ideal k[X]) [r.IsPrime] :
        algebraMap k[X] (Localization.AtPrime r) a.x - 1 ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime r) := by simp [ha]
    rcases hs b with h | h
    · exact Or.inr ⟨good b h p, good b h q⟩
    · have he : (b * flipPoint d _).x = 1 := by rw [flip_x, h, neg_neg]
      exact Or.inl ⟨good _ he p, good _ he q⟩

end OMA.Aux_mo_102531
open OMA.Aux_mo_102531

theorem OMA.solution : type_of% @OMA.S_mo_102531.main := by
  refine ⟨divisibility, ?_⟩
  intro k _ _ ht
  have ns : ¬ Function.Surjective (fun r : k => r ^ 2) := by
    intro h
    have he : (-1 : k) = 1 := Finite.injective_iff_surjective.mpr h (by simp)
    apply ht
    linear_combination -he
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨c,hc⟩ := ns
  refine ⟨c, by simpa [ne_comm] using hc 0, ?_⟩
  let d : k[X] := C c * X * (X - 1)
  have hp : (primeAtZero k).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hq : (primeAtOne k).IsPrime := by
    have h : Prime (X - 1 : k[X]) := by simpa using prime_X_sub_C (1 : k)
    exact (Ideal.span_singleton_prime h.ne_zero).mpr h
  have hx : X ∈ primeAtZero k := Ideal.subset_span (by simp)
  have hy : X - 1 ∈ primeAtOne k := Ideal.subset_span (by simp)
  have hd (p : Ideal k[X]) [p.IsPrime] (h : d ∈ p) :
      algebraMap k[X] (Localization.AtPrime p) d ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    rwa [← Ideal.mem_under, IsLocalization.AtPrime.under_maximalIdeal _ p]
  have h1 := hd _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx))
  have h2 := hd _ (Ideal.mul_mem_left _ _ hy)
  refine ⟨hp,hq,h1,h2,?_,glue,?_⟩
  · intro e
    rw [← e] at hy
    apply hp.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    simpa using (primeAtZero k).sub_mem hx hy
  · have a := local_index ht _ h1
    have b := local_index ht _ h2
    have g := global_index ht _ _ h1 h2 (signs hc)
    exact ⟨a,b,g,by rw [g,a,b]; decide⟩

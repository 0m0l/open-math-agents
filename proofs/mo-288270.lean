import OMAStatements.S_mo_288270
import Mathlib

namespace OMA.Aux288270

open OMA.S_mo_288270

private noncomputable def content {R : Type*} [CommRing R] (x : R) : ℕ :=
  sSup {n : ℕ | (n : R) ∣ x}

theorem atomic_of_degree_and_divisors {R : Type*} [CommRing R] [IsDomain R]
    (degree : R → ℕ)
    (hmul : ∀ x y : R, x ≠ 0 → y ≠ 0 → degree (x * y) = degree x + degree y)
    (hconst : ∀ x : R, degree x = 0 → ∃ z : ℤ, x = z)
    (hbd : ∀ x : R, x ≠ 0 → BddAbove {n : ℕ | (n : R) ∣ x}) :
    IsAtomicRing R := by
  classical
  have hone (x : R) : 1 ∈ {n : ℕ | (n : R) ∣ x} := by simp
  have hm (x : R) (hx : x ≠ 0) : ((content x : ℕ) : R) ∣ x :=
    Nat.sSup_mem ⟨1, hone x⟩ (hbd x hx)
  have hp (x : R) (hx : x ≠ 0) : 1 ≤ content x :=
    le_csSup (hbd x hx) (hone x)
  have decrease {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (huy : ¬IsUnit y) :
      degree x < degree (x * y) ∨
        degree x = degree (x * y) ∧ content x < content (x * y) := by
    rw [hmul x y hx hy]
    by_cases hz : degree y = 0
    · refine Or.inr ⟨by omega, ?_⟩
      obtain ⟨z, rfl⟩ := hconst y hz
      have hza : 2 ≤ z.natAbs := by
        by_contra! h
        have : z = 0 ∨ z = 1 ∨ z = -1 := by omega
        rcases this with rfl | rfl | rfl <;> simp_all
      have hdiv : (z.natAbs : R) ∣ (z : R) := by
        have hz' : (z.natAbs : ℤ) ∣ z := Int.natCast_dvd.mpr dvd_rfl
        simpa only [Int.coe_castRingHom, Int.cast_natCast] using (map_dvd (Int.castRingHom R) hz')
      have ht : content x * z.natAbs ≤ content (x * (z : R)) := by
        apply le_csSup (hbd _ (mul_ne_zero hx hy))
        change (((content x * z.natAbs : ℕ) : R) ∣ _)
        rw [Nat.cast_mul]
        exact mul_dvd_mul (hm x hx) hdiv
      have htwo : content x * 2 ≤ content x * z.natAbs := Nat.mul_le_mul_left _ hza
      have hpos := hp x hx
      omega
    · exact Or.inl (by omega)
  let P := fun x : R => ∃ l : List R, (∀ y ∈ l, Irreducible y) ∧ l.prod = x
  have hall : ∀ n m : ℕ, ∀ x : R, degree x = n → content x = m → x ≠ 0 → ¬ IsUnit x → P x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro x hd hc hx hu
        by_cases hir : Irreducible x
        · exact ⟨[x], by simpa using hir, by simp⟩
        have hf : ∃ a b : R, x = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
          by_contra! h
          exact hir ⟨hu, fun {a b} hab => or_iff_not_imp_left.mpr (h a b hab)⟩
        obtain ⟨a,b,rfl,ha,hb⟩ := hf
        have hab := mul_ne_zero_iff.mp hx
        have factor_one (w : R) (hw : w ≠ 0) (hu' : ¬IsUnit w)
            (dec : degree w < degree (a*b) ∨ degree w = degree (a*b) ∧ content w < content (a*b)) : P w := by
          rcases dec with h | ⟨h,h'⟩
          · exact ihn _ (hd ▸ h) _ w rfl rfl hw hu'
          · exact ihm _ (hc ▸ h') w (h.trans hd) rfl hw hu'
        obtain ⟨l, hl, el⟩ := factor_one a hab.1 ha (decrease hab.1 hab.2 hb)
        obtain ⟨k, hk, ek⟩ := factor_one b hab.2 hb (by simpa only [mul_comm b a] using decrease hab.2 hab.1 ha)
        exact ⟨l ++ k, by simpa [List.mem_append] using fun (v : R) (hv : v ∈ l ∨ v ∈ k) => hv.elim (hl v) (hk v),
          by rw [List.prod_append, el, ek]⟩
  exact fun x hx hu => hall _ _ x rfl rfl hx hu

end OMA.Aux288270

namespace OMA.Aux288270
open Filter Polynomial
open scoped Topology
open OMA.S_mo_288270

def polynomialRing (U : Ultrafilter ℤ) : Subring ℚ[X] where
  carrier := {P | ∀ᶠ n : ℤ in U, ∃ z : ℤ, P.eval (n : ℚ) = z}
  one_mem' := Eventually.of_forall fun n => ⟨1, by simp⟩
  zero_mem' := Eventually.of_forall fun n => ⟨0, by simp⟩
  add_mem' := by
    rintro P Q hP hQ
    filter_upwards [hP, hQ] with n ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w, by simp [hv, hw]⟩
  neg_mem' := by
    rintro P hP
    filter_upwards [hP] with n ⟨v,hv⟩
    exact ⟨-v, by simp [hv]⟩
  mul_mem' := by
    rintro P Q hP hQ
    filter_upwards [hP, hQ] with n ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v*w, by simp [hv, hw]⟩

private lemma clear_fractions (P : ℚ[X]) :
    ∃ (D : ℤ) (F : ℤ[X]), 0 < D ∧
      (∀ n : ℤ, ((F.eval n : ℤ) : ℚ) = (D : ℚ) * P.eval (n : ℚ)) ∧ (P ≠ 0 → F ≠ 0) := by
  let F := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hcn : c ≠ 0 := by simpa using hc
  have h (n : ℤ) : ((F.eval n : ℤ) : ℚ) = (c : ℚ) * P.eval (n : ℚ) := by
    have e := congrArg (Polynomial.eval (n : ℚ)) he
    change (F.map (algebraMap ℤ ℚ)).eval ((algebraMap ℤ ℚ) n) = _ at e
    rw [eval_map_apply] at e
    simpa only [eq_intCast, zsmul_eq_mul, eval_mul, eval_intCast] using e
  have hn : P ≠ 0 → F ≠ 0 := fun hp => mt (IsFractionRing.integerNormalization_eq_zero_iff.mp) hp
  rcases lt_or_gt_of_ne hcn with hc'|hc'
  · refine ⟨-c, -F, by omega, fun n => ?_, fun hp => neg_ne_zero.mpr (hn hp)⟩
    simp [h]
  · exact ⟨c,F,hc',h,hn⟩

theorem atomic_polynomialRing (U : Ultrafilter ℤ)
    (hbound : ∀ P : ℤ[X], P ≠ 0 → BddAbove {n : ℕ | ∀ᶠ z : ℤ in U, (n : ℤ) ∣ P.eval z}) :
    IsAtomicRing (polynomialRing U) := by
  apply atomic_of_degree_and_divisors (fun P => P.val.natDegree)
  · intro x y hx hy
    apply natDegree_mul
    · exact fun h => hx (Subtype.ext h)
    · exact fun h => hy (Subtype.ext h)
  · intro P hz
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hz
    obtain ⟨n,z, hn⟩ := P.property.exists
    rw [hC, eval_C] at hn
    exact ⟨z, Subtype.ext (by rw [hC, hn]; exact map_intCast (C : ℚ →+* ℚ[X]) z)⟩
  · intro P hP
    obtain ⟨D,F,hD,h,hn⟩ := clear_fractions P.val
    apply (hbound F (hn (fun h0 => hP (Subtype.ext h0)))).mono
    rintro d ⟨V, hV⟩
    filter_upwards [V.property] with t ⟨w, hw⟩
    refine ⟨D*w, ?_⟩
    have hp : P.val.eval (t : ℚ) = d * V.val.eval (t : ℚ) := by
      have he := congrArg (fun x : polynomialRing U => x.val.eval (t : ℚ)) hV
      simpa using he
    exact_mod_cast (show ((F.eval t : ℤ) : ℚ) = (d : ℚ) * ((D : ℚ) * w) by rw [h, hp, hw]; ring)

end OMA.Aux288270

namespace OMA.Aux288270
open Filter Polynomial
open scoped Topology
open OMA.S_mo_288270

private lemma fraction_residue (U : Ultrafilter ℤ) (P : ℚ[X]) :
    ∃ (V : polynomialRing U) (c : ℚ), 0 ≤ c ∧ c < 1 ∧ P = V.val + C c := by
  obtain ⟨D,F,hD,he,-⟩ := clear_fractions P
  have hmem : ∀ᶠ n : ℤ in U, ∃ r ∈ Set.Ico 0 D, F.eval n % D = r :=
    Eventually.of_forall fun n => ⟨_, ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩, rfl⟩
  obtain ⟨r,hr,heq⟩ := (U.eventually_exists_mem_iff (Set.finite_Ico ..)).mp hmem
  let c : ℚ := (r : ℚ) / D
  have hD' : 0 < (D : ℚ) := by exact_mod_cast hD
  have hP : P - C c ∈ polynomialRing U := by
    filter_upwards [heq] with n hn
    refine ⟨F.eval n / D, ?_⟩
    have h := Int.emod_add_mul_ediv (F.eval n) D
    rw [hn] at h
    have h' : (r : ℚ) + D * ((F.eval n / D : ℤ) : ℚ) = ((F.eval n : ℤ) : ℚ) := by exact_mod_cast h
    rw [he] at h'
    change (P - C c).eval (n : ℚ) = _
    simp only [eval_sub, eval_C, c]
    field_simp
    linarith
  refine ⟨⟨_,hP⟩,c,div_nonneg (by exact_mod_cast hr.1) hD'.le,
    (div_lt_one hD').mpr (by exact_mod_cast hr.2), ?_⟩
  simp

private def germHom (U : Ultrafilter ℤ) : ℚ[X] →+* Germ U.toFilter ℚ where
  toFun P := Germ.ofFun fun n : ℤ => P.eval (n : ℚ)
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun n => by simp)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun n => by simp)
  map_add' _ _ := Germ.coe_eq.mpr (Eventually.of_forall fun n => by simp)
  map_mul' _ _ := Germ.coe_eq.mpr (Eventually.of_forall fun n => by simp)

private lemma nonzero_eventually (U : Ultrafilter ℤ) (hu : U.toFilter ≤ atTop)
    {P : ℚ[X]} (hP : P ≠ 0) : ∀ᶠ n : ℤ in U, P.eval (n : ℚ) ≠ 0 :=
  (tendsto_intCast_atTop_atTop.mono_left hu).eventually (P.eventually_atTop_not_isRoot hP)

private lemma germ_inj (U : Ultrafilter ℤ) (hu : U.toFilter ≤ atTop) :
    Function.Injective (germHom U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P h
  by_contra hn
  have h0 : ∀ᶠ n : ℤ in U, P.eval (n : ℚ) = 0 := Germ.coe_eq.mp h
  exact (h0.and (nonzero_eventually U hu hn)).exists.elim fun _ he => he.2 he.1

private lemma floor_quotient (U : Ultrafilter ℤ) (hu : U.toFilter ≤ atTop)
    (A B : ℚ[X]) (hB : B ≠ 0) : ∃ Q : polynomialRing U,
    ∀ᶠ n : ℤ in U, Q.val.eval (n : ℚ) = (⌊A.eval (n : ℚ) / B.eval (n : ℚ)⌋ : ℤ) := by
  obtain ⟨V,c,hc,hc',hq⟩ := fraction_residue U (A/B)
  let rem := A % B
  have lim := (Polynomial.div_tendsto_atTop_zero_of_degree_lt rem B (Polynomial.degree_mod_lt A hB)).comp
    (tendsto_intCast_atTop_atTop.mono_left hu)
  have bound : ∀ᶠ n : ℤ in U, rem.eval (n : ℚ) / B.eval (n : ℚ) ∈ Set.Ioo (-1:ℚ) 1 :=
    lim.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have H : ∀ᶠ n : ℤ in U, ∃ j ∈ Set.Icc (-1:ℤ) 1,
      ((⌊A.eval (n : ℚ) / B.eval (n : ℚ)⌋ : ℤ) : ℚ) = V.val.eval (n : ℚ) + j := by
    filter_upwards [bound, nonzero_eventually U hu hB, V.property] with n hr hne ⟨v,hv⟩
    have ident := congrArg (Polynomial.eval (n : ℚ)) (EuclideanDomain.div_add_mod A B)
    have ha : A.eval (n : ℚ) / B.eval (n : ℚ) = v + c + rem.eval (n : ℚ) / B.eval (n : ℚ) := by
      rw [hq, eval_add, eval_mul, eval_add, eval_C, hv] at ident
      dsimp only [rem]
      field_simp
      linarith
    let w := ⌊A.eval (n : ℚ) / B.eval (n : ℚ)⌋
    have h1 := Int.floor_le (A.eval (n : ℚ) / B.eval (n : ℚ))
    have h2 := Int.lt_floor_add_one (A.eval (n : ℚ) / B.eval (n : ℚ))
    change (w : ℚ) ≤ _ at h1
    change _ < (w : ℚ) + 1 at h2
    rw [ha] at h1 h2
    have hlow : (v : ℚ) - 2 < w := by linarith [hr.1]
    have hhigh : (w : ℚ) < v + 2 := by linarith [hr.2]
    have hl : v - 2 < w := by exact_mod_cast hlow
    have hh : w < v + 2 := by exact_mod_cast hhigh
    refine ⟨w-v, ⟨by omega, by omega⟩, ?_⟩
    rw [hv, Int.cast_sub]
    change (w : ℚ) = _
    ring
  obtain ⟨j,-,hj⟩ := (U.eventually_exists_mem_iff (Set.finite_Icc ..)).mp H
  refine ⟨V + (j : polynomialRing U), ?_⟩
  filter_upwards [hj] with n hn
  simpa using hn.symm

end OMA.Aux288270

namespace OMA.Aux288270
open Filter Polynomial
open scoped Topology
open OMA.S_mo_288270

theorem example_of_bounded_divisors (U : Ultrafilter ℤ) (hu : U.toFilter ≤ atTop)
    (hbound : ∀ P : ℤ[X], P ≠ 0 → BddAbove {n : ℕ | ∀ᶠ z : ℤ in U, (n : ℤ) ∣ P.eval z}) :
    ∃ (R : Type) (_ : CommRing R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R),
      IsDiscreteOrdered R ∧ HasEuclideanDivisions R ∧ IsAtomicRing R ∧ ¬ Nonempty (R ≃+* ℤ) := by
  classical
  let R := polynomialRing U
  let f : R →+* Germ U.toFilter ℚ := (germHom U).comp R.subtype
  have hinj : Function.Injective f := (germ_inj U hu).comp Subtype.val_injective
  letI : LinearOrder R := LinearOrder.lift' f hinj
  letI : IsStrictOrderedRing R := Function.Injective.isStrictOrderedRing f
    f.map_zero f.map_one f.map_add f.map_mul .rfl .rfl
  have leval (a b : R) : a ≤ b ↔ ∀ᶠ n : ℤ in U, a.val.eval (n:ℚ) ≤ b.val.eval (n:ℚ) := Germ.coe_le
  have lteval (a b : R) : a < b ↔ ∀ᶠ n : ℤ in U, a.val.eval (n:ℚ) < b.val.eval (n:ℚ) := Germ.coe_lt
  have divpos (a b : R) (hb : 0 < b) : ∃ q r : R, a = b*q+r ∧ 0 ≤ r ∧ r < b := by
    obtain ⟨q,hq⟩ := floor_quotient U hu a.val b.val (fun h => hb.ne' (Subtype.ext h))
    refine ⟨q, a - b*q, by ring, (leval ..).mpr ?_, (lteval ..).mpr ?_⟩
    · filter_upwards [hq, (lteval 0 b).mp hb] with n hn h
      change (0 : ℚ[X]).eval (n:ℚ) ≤ (a.val - b.val*q.val).eval (n:ℚ)
      simp only [eval_zero, eval_sub, eval_mul, hn]
      change (0 : ℚ[X]).eval (n:ℚ) < _ at h
      rw [eval_zero] at h
      have H := (le_div_iff₀ h).mp (Int.floor_le (a.val.eval (n:ℚ) / b.val.eval (n:ℚ)))
      linarith
    · filter_upwards [hq, (lteval 0 b).mp hb] with n hn h
      change (a.val - b.val*q.val).eval (n:ℚ) < _
      simp only [eval_sub, eval_mul, hn]
      change (0 : ℚ[X]).eval (n:ℚ) < _ at h
      rw [eval_zero] at h
      have H := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (a.val.eval (n:ℚ) / b.val.eval (n:ℚ)))
      linarith
  refine ⟨R, inferInstance, inferInstance, inferInstance, ?_, ?_, atomic_polynomialRing U hbound, ?_⟩
  · intro x hx
    apply (leval _ _).mpr
    filter_upwards [x.property, (lteval 0 x).mp hx] with n ⟨z,hz⟩ hn
    change (0 : ℚ[X]).eval (n:ℚ) < _ at hn
    change (1 : ℚ[X]).eval (n:ℚ) ≤ _
    rw [eval_zero, hz] at hn
    rw [eval_one, hz]
    have h : 0 < z := by exact_mod_cast hn
    exact_mod_cast (show 1 ≤ z by omega)
  · intro a b hb
    rcases lt_or_gt_of_ne hb with hn | hp
    · obtain ⟨q,r,h,hr,hs⟩ := divpos a (-b) (neg_pos.mpr hn)
      exact ⟨-q,r,by simpa using h,hr,by rwa [abs_of_neg hn]⟩
    · simpa [abs_of_pos hp] using divpos a b hp
  · rintro ⟨e⟩
    let x : R := ⟨X, Eventually.of_forall fun n => ⟨n, by simp⟩⟩
    have H : x = (e x : ℤ) := e.injective (by simp)
    have h := congrArg (fun t : R => t.val.coeff 1) H
    change (X : ℚ[X]).coeff 1 = ((e x : ℤ) : ℚ[X]).coeff 1 at h
    rw [← map_intCast (C : ℚ →+* ℚ[X]) (e x)] at h
    rw [coeff_C_of_ne_zero (by decide : (1:ℕ) ≠ 0), coeff_X_one] at h
    exact one_ne_zero h

end OMA.Aux288270

namespace OMA.Aux288270
open Filter Polynomial
open scoped Topology

private theorem count_poly : Countable ℤ[X] :=
  by
  apply Cardinal.mk_le_aleph0_iff.mp
  simp

private lemma large_prime_residues : ∃ r : ℕ → ℤ, ∀ P : ℤ[X], P ≠ 0 →
    ∀ᶠ p : ℕ in atTop, ¬(p : ℤ) ∣ P.eval (r p) := by
  classical
  letI := count_poly
  let polys : Type := {P : ℤ[X] // P ≠ 0}
  letI : Nonempty polys := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨seq, hseq⟩ := exists_surjective_nat polys
  have find_x (s : Finset ℕ) : ∃ z : ℤ, ∀ i ∈ s, (seq i).val.eval z ≠ 0 := by
    have h (i : ℕ) : ∀ᶠ z : ℤ in atTop, (seq i).val.eval z ≠ 0 :=
      atTop_le_cofinite ((Polynomial.finite_setOfPred_isRoot (seq i).property).compl_mem_cofinite)
    exact ((s.eventually_all).mpr (fun i _ => h i)).exists
  choose x hx using fun k => find_x (Finset.range (k+1))
  let B := fun k => (Finset.range (k+1)).sup (fun i => ((seq i).val.eval (x k)).natAbs)
  let k := fun p => Nat.findGreatest (fun k => B k < p) p
  refine ⟨fun p => x (k p), ?_⟩
  intro P hP
  obtain ⟨i, hi⟩ := hseq (⟨P,hP⟩ : polys)
  filter_upwards [eventually_ge_atTop (max i (B i + 1))] with p hp
  have hip : i ≤ p := le_trans (le_max_left ..) hp
  have hb : B i < p := by have := le_trans (le_max_right ..) hp; omega
  have hi' : i ≤ k p := Nat.le_findGreatest hip hb
  have hk : B (k p) < p := Nat.findGreatest_spec (P := fun j => B j < p) hip hb
  have hr : i ∈ Finset.range (k p + 1) := Finset.mem_range.mpr (by omega)
  have hp' : (seq i).val = P := congrArg Subtype.val hi
  rw [← hp']
  intro hd
  have hle := Int.natAbs_le_of_dvd_ne_zero hd (hx _ i hr)
  have hsup : ((seq i).val.eval (x (k p))).natAbs ≤ B (k p) := Finset.le_sup (f := fun j => ((seq j).val.eval (x (k p))).natAbs) hr
  simp only [Int.natAbs_natCast] at hle
  omega

private lemma padic_point (p : ℕ) [Fact p.Prime] (r : ℤ) :
    ∃ t : ℤ_[p], PadicInt.toZMod t = (r : ZMod p) ∧
      ∀ F : ℤ[X], F ≠ 0 → F.eval₂ (Int.castRingHom ℤ_[p]) t ≠ 0 := by
  classical
  letI := count_poly
  let bad : Set ℚ_[p] := ⋃ P : {F : ℤ[X] // F ≠ 0},
    {x | (P.val.map (Int.castRingHom ℚ_[p])).IsRoot x}
  have hbad : bad.Countable := Set.countable_iUnion fun P =>
    (Polynomial.finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ_[p]) Int.cast_injective).mpr P.property)).countable
  obtain ⟨t,ht',ht⟩ := (hbad.dense_compl ℚ_[p]).exists_mem_open
    (Metric.isOpen_ball (x := (r : ℚ_[p])) (ε := 1)) (Metric.nonempty_ball.mpr zero_lt_one)
  have hnorm : ‖t - r‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
  have hnr : ‖(r : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one r
  have hnt : ‖t‖ ≤ 1 := by
    have H := Padic.nonarchimedean (t - (r : ℚ_[p])) (r : ℚ_[p])
    simpa using H.trans (max_le hnorm.le hnr)
  let a : ℤ_[p] := ⟨t,hnt⟩
  refine ⟨a, ?_, ?_⟩
  · have h : a - r ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
        ← PadicInt.norm_lt_one_iff_dvd]
      exact hnorm
    simpa [RingHom.mem_ker, sub_eq_zero] using h
  · intro F hF hz
    apply ht'
    apply Set.mem_iUnion.mpr
    refine ⟨⟨F,hF⟩, ?_⟩
    change (F.map _).eval t = 0
    have he := congrArg (PadicInt.Coe.ringHom (p := p)) hz
    rw [Polynomial.hom_eval₂, map_zero] at he
    have ec : PadicInt.Coe.ringHom.comp (Int.castRingHom ℤ_[p]) = (Int.castRingHom ℚ_[p]) := Subsingleton.elim _ _
    rw [ec] at he
    exact (Polynomial.eval_map ..).trans he

end OMA.Aux288270

namespace OMA.Aux288270
open Filter Polynomial
open scoped Topology

private abbrev Pr := {p : ℕ // p.Prime}
private instance primeFact (p : Pr) : Fact p.val.Prime := ⟨p.property⟩

private lemma approximate (t : (p : Pr) → ℤ_[p.val]) :
    ∃ U : Ultrafilter ℤ, U.toFilter ≤ atTop ∧ ∀ (p : Pr) (k : ℕ),
      ∀ᶠ z : ℤ in U, (z : ZMod (p.val^k)) = PadicInt.toZModPow k (t p) := by
  classical
  have finiteCRT (N : ℕ) : ∃ v : ℕ, N ≤ v ∧ ∀ p : Pr, p.val ≤ N →
      (v : ZMod (p.val^N)) = PadicInt.toZModPow N (t p) := by
    let s : Finset Pr := (Finset.range (N+1)).subtype Nat.Prime
    have hs (p : Pr) (hp : p.val ≤ N) : p ∈ s := Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega))
    let d := fun p : Pr => p.val ^ N
    let b := fun p : Pr => (PadicInt.toZModPow N (t p)).val
    have hd (p : Pr) : d p ≠ 0 := pow_ne_zero _ p.property.ne_zero
    have hp : Set.Pairwise (s : Set Pr) (fun i j => Nat.Coprime (d i) (d j)) := by
      intro p _ q _ h
      exact ((Nat.coprime_primes p.property q.property).mpr (fun he => h (Subtype.ext he))).pow _ _
    obtain ⟨v,hv⟩ := Nat.chineseRemainderOfFinset b d s (fun p _ => hd p) hp
    let M := ∏ i ∈ s, d i
    have hM : 0 < M := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (hd i)
    refine ⟨v + N*M, by nlinarith, ?_⟩
    intro p hp
    have dm : d p ∣ M := Finset.dvd_prod_of_mem d (hs p hp)
    have hv' := (ZMod.natCast_eq_natCast_iff v (b p) (d p)).mpr (hv _ (hs p hp))
    have hM0 : (M : ZMod (d p)) = 0 := (ZMod.natCast_eq_zero_iff M _).mpr dm
    change ((v+N*M : ℕ) : ZMod (d p)) = _
    rw [Nat.cast_add, Nat.cast_mul, hM0, mul_zero, add_zero, hv']
    exact ZMod.natCast_zmod_val _
  choose v hv hres using finiteCRT
  let U := (hyperfilter ℕ).map (fun N => (v N : ℤ))
  refine ⟨U, ?_, ?_⟩
  · change Tendsto (fun n : ℕ => (v n : ℤ)) (hyperfilter ℕ) atTop
    exact tendsto_natCast_atTop_atTop.comp ((tendsto_atTop_mono hv tendsto_id).mono_left Nat.hyperfilter_le_atTop)
  · intro p k
    change ∀ᶠ N : ℕ in hyperfilter ℕ, ((v N : ℤ) : ZMod (p.val ^ k)) = _
    apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [eventually_ge_atTop (max p.val k)] with N hN
    have h1 : p.val ≤ N := le_trans (le_max_left ..) hN
    have h2 : k ≤ N := le_trans (le_max_right ..) hN
    let h := ZMod.castHom (pow_dvd_pow p.val h2) (ZMod (p.val^k))
    have e := congrArg h (hres N p h1)
    rw [map_natCast] at e
    simpa only [Int.cast_natCast] using e.trans (PadicInt.cast_toZModPow k N h2 (t p))

end OMA.Aux288270

namespace OMA.Aux288270
open Filter Polynomial
open scoped Topology

theorem exists_good_filter : ∃ U : Ultrafilter ℤ, U.toFilter ≤ atTop ∧
    ∀ P : ℤ[X], P ≠ 0 → BddAbove {n : ℕ | ∀ᶠ z : ℤ in U, (n : ℤ) ∣ P.eval z} := by
  classical
  obtain ⟨r,hr⟩ := large_prime_residues
  choose t ht hnon using fun p : Pr => padic_point p.val (r p.val)
  obtain ⟨U,hu,hrep⟩ := approximate t
  refine ⟨U,hu,?_⟩
  intro F hF
  let v := fun p : Pr => F.eval₂ (Int.castRingHom ℤ_[p.val]) (t p)
  have hn (p : Pr) : v p ≠ 0 := hnon p F hF
  have hK (p : Pr) : ∃ k : ℕ, PadicInt.toZModPow k (v p) ≠ 0 := by
    by_contra! h
    apply hn p
    exact PadicInt.ext_of_toZModPow.mp (fun n => by simp [h])
  choose k hk using hK
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hr F hF)
  let K (p : ℕ) : ℕ := if hp : p.Prime then k ⟨p,hp⟩ else 0
  refine ⟨∏ p ∈ Finset.range B, p ^ K p, ?_⟩
  intro d hd
  by_cases hd0 : d = 0
  · simp [hd0]
  have vanish (p : Pr) (j : ℕ) (hj : p.val ^ j ∣ d) :
      PadicInt.toZModPow j (v p) = 0 := by
    obtain ⟨z, hz, hdiv⟩ := ((hrep p j).and hd).exists
    have he : F.eval₂ (Int.castRingHom (ZMod (p.val ^ j))) (z : ZMod (p.val ^ j)) = 0 := by
      rw [show (z : ZMod (p.val^j)) = (Int.castRingHom (ZMod (p.val^j))) z from rfl,
        Polynomial.eval₂_at_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans (by exact_mod_cast hj) hdiv)
    rw [hz] at he
    change PadicInt.toZModPow j (F.eval₂ _ _) = _
    rw [Polynomial.hom_eval₂]
    have eh : (PadicInt.toZModPow j).comp (Int.castRingHom ℤ_[p.val]) =
        Int.castRingHom (ZMod (p.val ^ j)) := Subsingleton.elim _ _
    rwa [eh]
  have small (p : ℕ) (hp : p ∈ d.primeFactors) : p < B := by
    by_contra! h
    let q : Pr := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
    letI : Fact p.Prime := ⟨q.property⟩
    letI : Fact q.val.Prime := ⟨q.property⟩
    have hz := vanish q 1 (by simpa using Nat.dvd_of_mem_primeFactors hp)
    have hm : v q ∈ RingHom.ker (PadicInt.toZModPow 1) := hz
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod] at hm
    change PadicInt.toZMod (F.eval₂ _ _) = 0 at hm
    rw [Polynomial.hom_eval₂, ht] at hm
    have eh : PadicInt.toZMod.comp (Int.castRingHom ℤ_[q.val]) = Int.castRingHom (ZMod q.val) :=
      Subsingleton.elim _ _
    rw [eh] at hm
    change F.eval₂ (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p)) (r p)) = 0 at hm
    rw [Polynomial.eval₂_at_apply] at hm
    exact hB p h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hm)
  have bd (p : ℕ) (hp : p ∈ d.primeFactors) : d.factorization p ≤ K p := by
    let q : Pr := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    have h : ¬p ^ k q ∣ d := fun h => hk q (vanish q _ h)
    have hh : d.factorization p < k q := by
      by_contra! ge
      exact h ((pow_dvd_pow _ ge).trans (Nat.ordProj_dvd d p))
    simpa [K, Nat.prime_of_mem_primeFactors hp, q] using hh.le
  calc
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := Nat.prod_primeFactors_pow_factorization hd0
    _ ≤ ∏ p ∈ d.primeFactors, p ^ K p :=
      Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (bd p hp)
    _ ≤ ∏ p ∈ Finset.range B, p ^ K p := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · exact fun p hp => Finset.mem_range.mpr (small p hp)
      · intro p hp h
        by_cases hh : p.Prime
        · exact Nat.one_le_pow _ _ hh.pos
        · simp [K, hh]

end OMA.Aux288270

theorem OMA.solution : type_of% @OMA.S_mo_288270.main := by
  obtain ⟨U, hu, hd⟩ := OMA.Aux288270.exists_good_filter
  exact OMA.Aux288270.example_of_bounded_divisors U hu hd

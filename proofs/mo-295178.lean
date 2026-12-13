import OMAStatements.S_mo_295178

/-!
# Irreducibility of the generic Sylvester resultant

Source: Mariano Suárez-Álvarez, https://mathoverflow.net/questions/295178
(CC BY-SA 3.0). François Brunault observed the product-ring obstruction.
Credit: @connoranderson

After adjoining independent roots of the first generic polynomial, the
resultant splits into a power of its leading coefficient and one prime for
each root. Permuting those roots acts transitively on the primes. The
leading coefficient cannot divide the original resultant, by specialization.
Finally we descend from residue fields: for a factorization, the loci on
which the two factors become constant are disjoint closed complements.
-/

namespace OMA.S_mo_295178
namespace Split
open MvPolynomial

abbrev Old (r s : ℕ) := Fin (r+1) ⊕ Fin (s+1)
abbrev V (r s : ℕ) := Option (Fin r ⊕ Fin (s+1))
abbrev P (K : Type*) [CommRing K] (r s : ℕ) := MvPolynomial (V r s) K
variable {K : Type*} [CommRing K] {r s : ℕ}

noncomputable def lead : P K r s := X none
noncomputable def rootVar (i : Fin r) : P K r s := X (some (.inl i))
noncomputable def bVar (j : Fin (s+1)) : P K r s := X (some (.inr j))

noncomputable def rootProduct (K : Type*) [CommRing K] (r s : ℕ) : Polynomial (P K r s) :=
  Polynomial.C lead * ∏ i : Fin r, (Polynomial.X - Polynomial.C (rootVar i))

noncomputable def splitHom (K : Type*) [CommRing K] (r s : ℕ) :
    MvPolynomial (Old r s) K →ₐ[K] P K r s :=
  aeval (Sum.elim (fun i : Fin (r+1) => (rootProduct K r s).coeff i.val)
    (fun j : Fin (s+1) => bVar j))

noncomputable def factor (K : Type*) [CommRing K] (r s : ℕ) (i : Fin r) : P K r s :=
  (withCoefficients (fun j : Fin (s+1) => bVar j)).eval (rootVar i)

end Split
end OMA.S_mo_295178

namespace OMA.S_mo_295178
open MvPolynomial

theorem map_withCoefficients {A B : Type*} [CommRing A] [CommRing B] {d : ℕ}
    (φ : A →+* B) (v : Fin (d+1) → A) :
    (withCoefficients v).map φ=withCoefficients (fun i => φ (v i)) := by
  simp [withCoefficients,Polynomial.map_sum]

theorem withCoefficients_coeff {A : Type*} [CommRing A] (p : Polynomial A) {d : ℕ}
    (h : p.natDegree≤d) : withCoefficients (fun i : Fin (d+1) => p.coeff i.val) = p := by
  unfold withCoefficients
  exact (Fin.sum_univ_eq_sum_range (fun t : ℕ => Polynomial.C (p.coeff t)*Polynomial.X^t) (d+1)).trans
    (p.as_sum_range_C_mul_X_pow' (by omega)).symm

theorem withCoefficients_degree {A : Type*} [CommRing A] {d : ℕ} (v : Fin (d+1) → A) :
    (withCoefficients v).natDegree≤d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))

theorem map_genericResultant {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r s : ℕ) :
    MvPolynomial.map φ (genericResultant R r s)=genericResultant S r s := by
  unfold genericResultant
  rw [← Polynomial.resultant_map_map,map_withCoefficients,map_withCoefficients]
  apply congrArg₂ (fun f g => Polynomial.resultant f g r s)
  · apply congrArg (withCoefficients (d:=r))
    funext i
    exact MvPolynomial.map_X φ _
  · apply congrArg (withCoefficients (d:=s))
    funext i
    exact MvPolynomial.map_X φ _

namespace Split
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] {r s : ℕ}

private lemma prod_degree (K : Type*) [Field K] (r s : ℕ) :
    (∏ i : Fin r, (Polynomial.X - Polynomial.C (rootVar i : P K r s))).natDegree=r := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

private lemma rootProduct_degree (K : Type*) [Field K] (r s : ℕ) :
    (rootProduct K r s).natDegree ≤ r := by
  exact (natDegree_C_mul_le ..).trans (prod_degree K r s).le

lemma split_on_top (K : Type*) [Field K] (r s : ℕ) :
    splitHom K r s (MvPolynomial.X (.inl (Fin.last r)))=lead := by
  let f := ∏ i : Fin r, (Polynomial.X - Polynomial.C (rootVar i : P K r s))
  have hm : f.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hc : f.coeff r=1 := by
    calc
      f.coeff r = f.coeff f.natDegree := congrArg f.coeff (prod_degree K r s).symm
      _ = 1 := hm
  change (splitHom K r s) (MvPolynomial.X (.inl (Fin.last r)))=_
  simp only [splitHom,MvPolynomial.aeval_X,Sum.elim_inl,Fin.val_last,rootProduct,Polynomial.coeff_C_mul]
  exact (congrArg (lead * ·) hc).trans (mul_one _)

lemma split_resultant (K : Type*) [Field K] (r s : ℕ) :
    splitHom K r s (genericResultant K r s)=lead^s*∏ i : Fin r, factor K r s i := by
  unfold genericResultant
  change (splitHom K r s).toRingHom _=_
  rw [← resultant_map_map,map_withCoefficients,map_withCoefficients]
  change (withCoefficients (fun i => splitHom K r s (MvPolynomial.X (.inl i)))).resultant
    (withCoefficients (fun j => splitHom K r s (MvPolynomial.X (.inr j)))) r s = _
  have hA : (fun i : Fin (r+1) => splitHom K r s (MvPolynomial.X (.inl i))) =
      (fun i => (rootProduct K r s).coeff i.val) := by
    funext i
    simp [splitHom]
  have hB : (fun j : Fin (s+1) => splitHom K r s (MvPolynomial.X (.inr j))) =
      (fun j => (bVar j : P K r s)) := by
    funext j
    simp [splitHom]
  rw [hA,hB,withCoefficients_coeff _ (rootProduct_degree K r s)]
  unfold rootProduct
  rw [resultant_C_mul_left]
  congr 1
  have e := resultant_prod_left Finset.univ
    (fun i : Fin r => Polynomial.X - Polynomial.C (rootVar i : P K r s))
    (withCoefficients (fun j : Fin (s+1) => (bVar j : P K r s))) s (by simp)
    (withCoefficients_degree _)
  rw [prod_degree K r s] at e
  rw [e]
  apply Finset.prod_congr rfl
  intro i _
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ (withCoefficients_degree _)]
  rfl

lemma top_not_dvd (K : Type*) [Field K] (r s : ℕ) (hr : 0<r) :
    ¬ (MvPolynomial.X (.inl (Fin.last r)) : MvPolynomial (Old r s) K) ∣ genericResultant K r s := by
  let v : Old r s → K := Sum.elim
    (fun i : Fin (r+1) => (1 : K[X]).coeff i.val)
    (fun j : Fin (s+1) => (Polynomial.X^s : K[X]).coeff j.val)
  have ve : MvPolynomial.eval v (genericResultant K r s) ≠ 0 := by
    unfold genericResultant
    rw [← resultant_map_map,map_withCoefficients,map_withCoefficients]
    change (withCoefficients (fun i : Fin (r+1) => MvPolynomial.eval v (MvPolynomial.X (.inl i)))).resultant
      (withCoefficients (fun j : Fin (s+1) => MvPolynomial.eval v (MvPolynomial.X (.inr j)))) r s ≠ 0
    have hA : (fun i : Fin (r+1) => MvPolynomial.eval v (MvPolynomial.X (.inl i))) =
        (fun i => (1 : K[X]).coeff i.val) := by funext i; exact MvPolynomial.eval_X _
    have hB : (fun j : Fin (s+1) => MvPolynomial.eval v (MvPolynomial.X (.inr j))) =
        (fun j => (Polynomial.X^s : K[X]).coeff j.val) := by funext j; exact MvPolynomial.eval_X _
    rw [hA,hB,withCoefficients_coeff _ (by simp),withCoefficients_coeff _ (by simp),
      resultant_X_pow_right _ _ _ (by simp)]
    simp
  intro h
  have dv := map_dvd (MvPolynomial.eval v) h
  have v0 : v (.inl (Fin.last r))=0 := by simp [v,Polynomial.coeff_one,hr.ne']
  rw [MvPolynomial.eval_X,v0,zero_dvd_iff] at dv
  exact ve dv

end Split
end OMA.S_mo_295178

namespace OMA.S_mo_295178.Split
open MvPolynomial
noncomputable section

private theorem evalCoeff {K : Type*} [Field K] {d : ℕ} (v : Fin (d+1) → K)
    (i : Fin (d+1)) : (withCoefficients v).coeff i.val = v i := by
  classical
  simp only [withCoefficients,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm (Fin.val_ne_of_ne hji)]
  · simp

private theorem evalDegree {K : Type*} [Field K] {d : ℕ} (v : Fin (d+1) → K)
    (h : v (Fin.last d) ≠ 0) : (withCoefficients v).natDegree = d := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [withCoefficients,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ n := by omega
    simp [Ne.symm hj]
  · apply Polynomial.le_natDegree_of_ne_zero
    have hf := evalCoeff v (Fin.last d)
    change (withCoefficients v).coeff d = v (Fin.last d) at hf
    rwa [hf]

private theorem ordered_roots {K : Type*} [Field K] [IsAlgClosed K] (f : Polynomial K)
    (d : ℕ) (hd : f.natDegree=d) :
    ∃ v : Fin d → K, f = Polynomial.C f.leadingCoeff * ∏ i, (Polynomial.X - Polynomial.C (v i)) := by
  classical
  let e : Fin d ≃ f.roots := (Fintype.equivFinOfCardEq (by
    rw [Multiset.card_coe,← (IsAlgClosed.splits f).natDegree_eq_card_roots,hd])).symm
  refine ⟨fun i => (e i : K),?_⟩
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
  congr 1
  let g : K → Polynomial K := fun y => Polynomial.X - Polynomial.C y
  change (f.roots.map g).prod = ∏ i, g (e i)
  calc
    _ = ∏ a : f.roots, g a := by
      change (f.roots.map g).prod = ((Finset.univ : Finset f.roots).val.map (fun a : f.roots => g (a:K))).prod
      rw [Multiset.map_univ]
    _ = _ := (Fintype.prod_equiv e (fun i => g (e i)) (fun a => g (a:K)) (fun _ => rfl)).symm

theorem splitHom_injective (K : Type*) [Field K] [IsAlgClosed K] (r s : ℕ) :
    Function.Injective (splitHom K r s) := by
  classical
  intro p q hpq
  apply MvPolynomial.funext_set (fun _ => ({0}:Set K)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro x hx
  let a : Fin (r+1) → K := fun i => x (.inl i)
  let f := withCoefficients a
  have ha : a (Fin.last r) ≠ 0 := hx (.inl (Fin.last r)) (Set.mem_univ _)
  obtain ⟨v,hv⟩ := ordered_roots f r (evalDegree a ha)
  let z : V r s → K := fun i => i.elim f.leadingCoeff (Sum.elim v (fun j => x (.inr j)))
  let E : P K r s →ₐ[K] K := aeval z
  have hmap : (rootProduct K r s).map E.toRingHom = f := by
    rw [hv]
    simp [rootProduct, E,z,lead,rootVar,Polynomial.map_prod]
  have he : E.comp (splitHom K r s) = aeval x := by
    ext i
    cases i with
    | inl i =>
      change E (splitHom K r s (X (.inl i))) = (aeval x) (X (.inl i))
      simp only [splitHom,aeval_X,Sum.elim_inl]
      have hc := congrArg (fun g : Polynomial K => g.coeff i.val) hmap
      simpa only [Polynomial.coeff_map,AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        f,evalCoeff,a] using hc
    | inr j => simp [splitHom,bVar,E,z]
  have hp := congrArg (fun w => E w) hpq
  change (E.comp (splitHom K r s)) p = (E.comp (splitHom K r s)) q at hp
  rw [he] at hp
  exact hp
end
end OMA.S_mo_295178.Split

namespace OMA.S_mo_295178.Split
open MvPolynomial
variable {K : Type*} [Field K] {r s : ℕ}

lemma factor_sum (i : Fin r) :
    factor K r s i = ∑ j : Fin (s+1), bVar j*(rootVar i)^j.val := by
  simp [factor,withCoefficients,Polynomial.eval_finsetSum]

lemma factor_prime (i : Fin r) : Prime (factor K r s i) := by
  classical
  let beta : V r s := some (.inr (0 : Fin (s+1)))
  let tail : P K r s := ∑ j : Fin s, bVar j.succ * (rootVar i : P K r s)^j.succ.val
  have htail : beta ∉ tail.vars := by
    intro h
    obtain ⟨j,_,hh⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
    rcases Finset.mem_union.mp (vars_mul _ _ hh) with hb|ht
    · have he : (0 : Fin (s+1)) = j.succ := by simpa [beta,bVar] using hb
      exact j.succ_ne_zero he.symm
    · simpa [beta,rootVar] using (vars_pow _ _ ht)
  have hirr := irreducible_mul_X_add (1 : P K r s) tail beta one_ne_zero
    (by simp) htail isRelPrime_one_left
  have hsum : factor K r s i = X beta + tail := by
    rw [factor_sum,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one]
    rfl
  rw [hsum]
  simpa only [one_mul] using hirr.prime

lemma factor_not_associated {i j : Fin r} (hij : i≠j) (hs : 0<s) :
    ¬ Associated (factor K r s i) (factor K r s j) := by
  classical
  let v : V r s → K := fun u => u.elim 0 (Sum.elim
    (fun a : Fin r => if a=j then 1 else 0)
    (fun b : Fin (s+1) => (Polynomial.X : Polynomial K).coeff b.val))
  have ev (a : Fin r) : eval v (factor K r s a) = if a=j then 1 else 0 := by
    rw [factor_sum,map_sum]
    simp only [map_mul,map_pow,rootVar,bVar,eval_X]
    change (∑ b : Fin (s+1), (Polynomial.X : Polynomial K).coeff b.val *
      (if a=j then 1 else 0)^b.val) = _
    calc
      _ = (withCoefficients (fun b : Fin (s+1) => (Polynomial.X : Polynomial K).coeff b.val)).eval
        (if a=j then 1 else 0) := by simp [withCoefficients, Polynomial.eval_finsetSum]
      _ = _ := by rw [withCoefficients_coeff _ (by rw [Polynomial.natDegree_X];omega),Polynomial.eval_X]
  intro eq
  have dv := map_dvd (eval v) eq.dvd
  rw [ev,ev,if_neg hij,if_pos rfl,zero_dvd_iff] at dv
  exact one_ne_zero dv

noncomputable def permute (π : Equiv.Perm (Fin r)) : P K r s →ₐ[K] P K r s :=
  rename (Option.map (Sum.map π id))

private lemma permute_rootVar (π : Equiv.Perm (Fin r)) (i : Fin r) :
    permute (K:=K) (s:=s) π (rootVar i)=rootVar (π i) := by simp [permute,rootVar]
private lemma permute_lead (π : Equiv.Perm (Fin r)) :
    permute (K:=K) (s:=s) π lead=lead := by simp [permute,lead]
private lemma permute_bVar (π : Equiv.Perm (Fin r)) (j : Fin (s+1)) :
    permute (K:=K) π (bVar j)=bVar j := by simp [permute,bVar]

private lemma permute_product (π : Equiv.Perm (Fin r)) :
    (rootProduct K r s).map (permute π).toRingHom = rootProduct K r s := by
  simp only [rootProduct,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,
    Polynomial.map_sub,Polynomial.map_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    permute_lead,permute_rootVar]
  congr 1
  exact Fintype.prod_equiv π _ _ (fun _ => rfl)

lemma permute_split (π : Equiv.Perm (Fin r)) (a : MvPolynomial (Old r s) K) :
    permute π (splitHom K r s a)=splitHom K r s a := by
  have eq : (permute π).comp (splitHom K r s)=splitHom K r s := by
    apply algHom_ext
    intro v
    cases v with
    | inl i =>
      simp only [AlgHom.comp_apply,splitHom,aeval_X,Sum.elim_inl]
      have h := congrArg (fun f : Polynomial (P K r s) => f.coeff i.val) (permute_product π)
      simpa only [Polynomial.coeff_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using h
    | inr j => simp [splitHom,permute_bVar]
  exact DFunLike.congr_fun eq a

lemma uniform_divisibility (a : MvPolynomial (Old r s) K) (i j : Fin r) :
    factor K r s i ∣ splitHom K r s a ↔ factor K r s j ∣ splitHom K r s a := by
  classical
  have move (v w : Fin r) (h : factor K r s v ∣ splitHom K r s a) :
      factor K r s w ∣ splitHom K r s a := by
    have dv := map_dvd (permute (Equiv.swap v w)) h
    rw [permute_split] at dv
    simpa only [factor_sum,map_sum,map_mul,map_pow,permute_bVar,permute_rootVar,
      Equiv.swap_apply_left] using dv
  exact ⟨move i j,move j i⟩

end OMA.S_mo_295178.Split

namespace OMA.S_mo_295178.Split
open MvPolynomial
variable {K : Type*} [Field K] {r s : ℕ}

theorem orbit_divides_lead_power (hs : 0 < s) (a b : MvPolynomial (Old r s) K)
    (h : splitHom K r s a * splitHom K r s b =
      (lead : P K r s)^s * ∏ i, factor K r s i) :
    splitHom K r s a ∣ (lead : P K r s)^s ∨ splitHom K r s b ∣ (lead : P K r s)^s := by
  classical
  let F : Fin r → P K r s := factor K r s
  have hpair : Pairwise (fun i j => IsRelPrime (F i) (F j)) := by
    intro i j hij
    apply (factor_prime i).irreducible.isRelPrime_iff_not_dvd.mpr
    intro hd
    exact factor_not_associated hij hs ((factor_prime i).associated_of_dvd (factor_prime j) hd)
  have hprod : (∏ i, F i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (factor_prime i).ne_zero
  have cancel (A B : P K r s) (hab : A*B = (lead : P K r s)^s * ∏ i, F i)
      (hA : ∀ i, F i ∣ A) : B ∣ (lead : P K r s)^s := by
    obtain ⟨d,hd⟩ := Fintype.prod_dvd_of_isRelPrime hpair hA
    refine ⟨d,?_⟩
    apply mul_right_cancel₀ hprod
    calc
      _ = A*B := hab.symm
      _ = _ := by rw [hd]; ring
  by_cases ha : ∀ i, F i ∣ splitHom K r s a
  · exact Or.inr (cancel _ _ h ha)
  · left
    apply cancel (splitHom K r s b) (splitHom K r s a) (by rw [mul_comm];exact h)
    push Not at ha
    obtain ⟨j,hj⟩ := ha
    intro i
    have hno : ¬ F i ∣ splitHom K r s a := fun hia =>
      hj ((uniform_divisibility a i j).mp hia)
    have hi : F i ∣ splitHom K r s a * splitHom K r s b := by
      rw [h]
      exact (Finset.dvd_prod_of_mem F (Finset.mem_univ i)).trans (dvd_mul_left _ _)
    exact ((factor_prime i).dvd_or_dvd hi).resolve_left hno

theorem associated_lead_pow_of_dvd {a : P K r s} (h : a ∣ (lead : P K r s)^s) :
    ∃ k : ℕ, Associated a ((lead : P K r s)^k) := by
  have hprime : Prime (lead : P K r s) := MvPolynomial.X_prime
  obtain ⟨k,_,hk⟩ := (dvd_prime_pow hprime s).mp h
  exact ⟨k,hk⟩

end OMA.S_mo_295178.Split

namespace OMA.S_mo_295178.Split
open MvPolynomial
variable {K : Type*} [Field K] [IsAlgClosed K] {r s : ℕ}

private theorem unit_of_image_power {a : MvPolynomial (Old r s) K} {k : ℕ}
    (hr : 0<r) (hd : a ∣ genericResultant K r s)
    (ha : Associated (splitHom K r s a) ((lead : P K r s)^k)) : IsUnit a := by
  obtain ⟨u,hu⟩ := ha.symm
  obtain ⟨c,hc,huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  let t : MvPolynomial (Old r s) K := X (.inl (Fin.last r))
  have he : a = t^k * C c := by
    apply splitHom_injective K r s
    rw [map_mul,map_pow,show splitHom K r s t=lead from split_on_top K r s]
    simpa only [splitHom,aeval_C,algebraMap_eq,huc] using hu.symm
  cases k with
  | zero =>
    rw [he,pow_zero,one_mul]
    exact hc.map _
  | succ n =>
    exfalso
    apply top_not_dvd K r s hr
    exact ((dvd_pow_self t (Nat.succ_ne_zero n)).mul_right _).trans (he ▸ hd)

theorem irreducible_closed (K : Type*) [Field K] [IsAlgClosed K] (r s : ℕ)
    (hr : 0<r) (hs : 0<s) : Irreducible (genericResultant K r s) := by
  classical
  let i : Fin r := ⟨0,hr⟩
  refine ⟨?_,?_⟩
  · intro h
    have hu := h.map (splitHom K r s)
    rw [split_resultant] at hu
    exact (factor_prime (K:=K) (s:=s) i).not_isUnit (isUnit_of_dvd_unit
      ((Finset.dvd_prod_of_mem (factor K r s) (Finset.mem_univ i)).mul_left _) hu)
  · intro a b hab
    have hmap := congrArg (splitHom K r s) hab
    rw [split_resultant,map_mul] at hmap
    rcases orbit_divides_lead_power hs a b hmap.symm with h | h
    · obtain ⟨k,hk⟩ := associated_lead_pow_of_dvd h
      exact Or.inl (unit_of_image_power hr (hab ▸ dvd_mul_right ..) hk)
    · obtain ⟨k,hk⟩ := associated_lead_pow_of_dvd h
      exact Or.inr (unit_of_image_power hr (hab ▸ dvd_mul_left ..) hk)

end OMA.S_mo_295178.Split

namespace OMA.S_mo_295178
open MvPolynomial PrimeSpectrum
noncomputable section
variable {R σ : Type*} [CommRing R]

/-- Evaluate coefficients in the fraction field of the prime quotient. -/
def residueMap (x : PrimeSpectrum R) : R →+* FractionRing (R ⧸ x.asIdeal) :=
  (algebraMap (R ⧸ x.asIdeal) (FractionRing (R ⧸ x.asIdeal))).comp (Ideal.Quotient.mk x.asIdeal)

private lemma residue_eq_zero (x : PrimeSpectrum R) (a : R) :
    residueMap x a = 0 ↔ a ∈ x.asIdeal := by
  rw [residueMap,RingHom.comp_apply,IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]

private def constantLocus (g : MvPolynomial σ R) : Set (PrimeSpectrum R) :=
  zeroLocus (Set.range fun s : {s : σ →₀ ℕ // s≠0} => coeff s.1 g)

private lemma in_constantLocus (x : PrimeSpectrum R) (g : MvPolynomial σ R) :
    x ∈ constantLocus g ↔ ∀ s ≠ 0, coeff s g ∈ x.asIdeal := by
  rw [constantLocus,mem_zeroLocus,Set.range_subset_iff]
  exact ⟨fun h s hs => h ⟨s,hs⟩,fun h s => h s.1 s.2⟩

private lemma unit_iff_in_constantLocus (x : PrimeSpectrum R) (g : MvPolynomial σ R)
    (hn : MvPolynomial.map (residueMap x) g≠0) :
    IsUnit (MvPolynomial.map (residueMap x) g) ↔ x ∈ constantLocus g := by
  classical
  rw [in_constantLocus]
  constructor
  · intro h s hs
    have h0 := (MvPolynomial.isUnit_iff.mp h).2 s hs
    simpa only [coeff_map,isNilpotent_iff_eq_zero,residue_eq_zero] using h0
  · intro h
    have he : MvPolynomial.map (residueMap x) g = C (residueMap x (coeff 0 g)) := by
      ext s
      by_cases hs : s=0
      · simp [hs,coeff_map]
      · simp [coeff_map,coeff_C,Ne.symm hs,(residue_eq_zero x _).2 (h s hs)]
    have hn0 : residueMap x (coeff 0 g) ≠ 0 := by intro hh; simp [he,hh] at hn
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hn0).map C

private lemma global_unit_of_residue_units (g : MvPolynomial σ R)
    (h : ∀ x : PrimeSpectrum R, IsUnit (MvPolynomial.map (residueMap x) g)) : IsUnit g := by
  rw [MvPolynomial.isUnit_iff]
  constructor
  · by_contra hh
    obtain ⟨I,hm,hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hh)
    let x : PrimeSpectrum R := ⟨I,hm.isPrime⟩
    have hu := (MvPolynomial.isUnit_iff.mp (h x)).1
    rw [coeff_map,(residue_eq_zero x _).2 hmem] at hu
    exact not_isUnit_zero hu
  · intro s hs
    apply nilpotent_iff_mem_prime.mpr
    intro I hI
    let x : PrimeSpectrum R := ⟨I,hI⟩
    exact ((in_constantLocus x g).1 ((unit_iff_in_constantLocus x g (h x).ne_zero).1 (h x))) s hs

private lemma irreducible_of_connected_residues (f : MvPolynomial σ R)
    (hf : ∀ x : PrimeSpectrum R, Irreducible (MvPolynomial.map (residueMap x) f))
    [ConnectedSpace (PrimeSpectrum R)] : Irreducible f := by
  classical
  obtain ⟨x0⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  refine ⟨fun hu => (hf x0).not_isUnit (hu.map _), ?_⟩
  intro g h hgh
  have hsplit (x : PrimeSpectrum R) : IsUnit (MvPolynomial.map (residueMap x) g) ∨
      IsUnit (MvPolynomial.map (residueMap x) h) :=
    (hf x).isUnit_or_isUnit (by rw [hgh,map_mul])
  have hnot (x : PrimeSpectrum R) : ¬(IsUnit (MvPolynomial.map (residueMap x) g) ∧
      IsUnit (MvPolynomial.map (residueMap x) h)) := by
    rintro ⟨hg,hh⟩
    apply (hf x).not_isUnit
    rw [hgh,map_mul]
    exact hg.mul hh
  have hne (x : PrimeSpectrum R) : MvPolynomial.map (residueMap x) g≠0 ∧
      MvPolynomial.map (residueMap x) h≠0 := by
    have hn := (hf x).ne_zero
    rw [hgh,map_mul] at hn
    exact mul_ne_zero_iff.mp hn
  have he : (constantLocus g)ᶜ=constantLocus h := by
    ext x
    rw [Set.mem_compl_iff,← unit_iff_in_constantLocus x g (hne x).1,
      ← unit_iff_in_constantLocus x h (hne x).2]
    exact ⟨fun hn => (hsplit x).resolve_left hn,fun hh hg => hnot x ⟨hg,hh⟩⟩
  have cl : IsClopen (constantLocus g) :=
    ⟨isClosed_zeroLocus _,isClosed_compl_iff.mp (he ▸ isClosed_zeroLocus _)⟩
  rcases _root_.isClopen_iff.mp cl with hem|hall
  · right
    apply global_unit_of_residue_units
    intro x
    apply (unit_iff_in_constantLocus x h (hne x).2).2
    simp [← he,hem]
  · left
    apply global_unit_of_residue_units
    intro x
    apply (unit_iff_in_constantLocus x g (hne x).1).2
    simp [hall]

private lemma connected_of_irreducible_residues (f : MvPolynomial σ R) (hir : Irreducible f)
    (hf : ∀ x : PrimeSpectrum R, Irreducible (MvPolynomial.map (residueMap x) f)) :
    ConnectedSpace (PrimeSpectrum R) := by
  classical
  rcases subsingleton_or_nontrivial R with hzero|hnon
  · exact (hir.not_isUnit (isUnit_of_subsingleton f)).elim
  apply connectedSpace_iff_clopen.mpr
  refine ⟨inferInstance,?_⟩
  intro S hS
  obtain ⟨e,hei,rfl⟩ := exists_idempotent_basicOpen_eq_of_isClopen hS
  let E : MvPolynomial σ R := C e
  have hE : E*E=E := (hei.map (C (σ := σ))).eq
  have heq : f = (E*f+(1-E))*((1-E)*f+E) := by
    linear_combination (f-1)^2*hE
  rcases hir.isUnit_or_isUnit heq with hL|hR
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : residueMap x e ≠ 0 := fun h0 => hx ((residue_eq_zero x _).1 h0)
    have e1 : residueMap x e=1 := (IsIdempotentElem.iff_eq_zero_or_one.mp (hei.map (residueMap x))).resolve_left hx'
    have hm := hL.map (MvPolynomial.map (σ := σ) (residueMap x))
    apply (hf x).not_isUnit
    simpa [E,e1] using hm
  · right
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_contra hx
    have e0 : residueMap x e=0 := (residue_eq_zero x _).2 (not_not.mp hx)
    have hm := hR.map (MvPolynomial.map (σ := σ) (residueMap x))
    apply (hf x).not_isUnit
    simpa [E,e0] using hm

/-- Fiberwise irreducibility descends exactly over a connected prime spectrum. -/
theorem irreducible_iff_connected_of_residue_irreducible (f : MvPolynomial σ R)
    (hf : ∀ x : PrimeSpectrum R, Irreducible (MvPolynomial.map (residueMap x) f)) :
    Irreducible f ↔ ConnectedSpace (PrimeSpectrum R) :=
  ⟨fun h => connected_of_irreducible_residues f h hf,fun _ => irreducible_of_connected_residues f hf⟩

end
end OMA.S_mo_295178

namespace OMA.S_mo_295178

private theorem irreducible_of_map_to_field {K L σ : Type*} [Field K] [Field L]
    (φ : K →+* L) (f : MvPolynomial σ K) (h : Irreducible (MvPolynomial.map φ f)) :
    Irreducible f := by
  let : IsLocalHom (MvPolynomial.map (σ := σ) φ) := ⟨by
    intro g hg
    rw [MvPolynomial.isUnit_iff] at hg ⊢
    simp only [MvPolynomial.coeff_map,isUnit_iff_ne_zero,isNilpotent_iff_eq_zero,
      map_eq_zero] at hg
    simp only [isUnit_iff_ne_zero,isNilpotent_iff_eq_zero]
    exact ⟨fun h0 => hg.1 (by rw [h0,map_zero]),hg.2⟩⟩
  exact h.of_map

private theorem irreducible_genericResultant_field (K : Type*) [Field K] (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) : Irreducible (genericResultant K r s) := by
  apply irreducible_of_map_to_field (algebraMap K (AlgebraicClosure K))
  rw [map_genericResultant]
  exact Split.irreducible_closed (AlgebraicClosure K) r s hr hs

end OMA.S_mo_295178
open OMA.S_mo_295178

theorem OMA.solution : type_of% @OMA.S_mo_295178.main := by
  intro R _ r s hr hs
  apply irreducible_iff_connected_of_residue_irreducible
  intro x
  rw [map_genericResultant]
  exact irreducible_genericResultant_field _ r s hr hs

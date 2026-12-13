import OMAStatements.S_mo_349926

-- Agent: codex
-- Model: gpt-6.2

open scoped BigOperators commutatorElement

namespace MO349926

-- A nontrivial coordinate of a central coset forces the whole factor into the kernel.
theorem center_quotient_pi {I S : Type} [Fintype I] [Group S] [IsSimpleGroup S]
    (hc : Subgroup.center S = ⊥) (N : Subgroup (I → S)) [hN : N.Normal] :
    Subgroup.center ((I → S) ⧸ N) = ⊥ := by
  classical
  refine le_antisymm ?_ bot_le
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    intro hg
    let φ := QuotientGroup.mk' N
    have hcomm (s : I → S) : s * g * s⁻¹ * g⁻¹ ∈ N := by
      apply (QuotientGroup.eq_one_iff (N := N) _).mp
      change φ (s * g * s⁻¹ * g⁻¹) = 1
      simp only [map_mul, map_inv]
      have h : φ s * φ g = φ g * φ s := Subgroup.mem_center_iff.mp hg (φ s)
      rw [h]
      simp [mul_assoc]
    have hcoord (j : I) : Pi.mulSingle j (g j) ∈ N := by
      by_cases hj : g j = 1
      · simp [hj]
      let f : S →* (I → S) := MonoidHom.mulSingle (fun _ : I => S) j
      obtain ⟨t, ht⟩ : ∃ t : S, t * g j ≠ g j * t := by
        by_contra! h
        have hm : g j ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr h
        exact hj (by simpa [hc] using hm)
      let u := t * g j * t⁻¹ * (g j)⁻¹
      have hu : u ≠ 1 := by
        intro hh
        apply ht
        have h := congrArg (fun z : S => z * g j * t) hh
        simpa [u, mul_assoc] using h
      have hF : f u = f t * g * (f t)⁻¹ * g⁻¹ := by
        ext i
        by_cases hi : i = j
        · subst i
          simp [u, f]
        · simp [f, hi]
      have hmem : u ∈ N.comap f := by
        change f u ∈ N
        rw [hF]
        exact hcomm (f t)
      have htop : N.comap f = ⊤ := by
        rcases (hN.comap f).eq_bot_or_eq_top with h | h
        · exact (hu (by simpa [h] using hmem)).elim
        · exact h
      change g j ∈ N.comap f
      simp [htop]
    have hmem : g ∈ N := by
      rw [← Finset.noncommProd_mulSingle g]
      exact Subgroup.noncommProd_mem _ _ fun j _ => hcoord j
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff (N := N) g).mpr hmem)

abbrev A5 := alternatingGroup (Fin 5)

abbrev Index (n : ℕ) := Option ((Fin n → A5) × (Fin n → A5))

theorem matching_coords (n : ℕ) (a b : Fin n → Index n → A5) :
    ∃ j k : Index n, j ≠ k ∧
      (∀ i, a i j = a i k) ∧ ∀ i, b i j = b i k := by
  classical
  let profile : Index n → ((Fin n → A5) × (Fin n → A5)) :=
    fun j => (fun i => a i j, fun i => b i j)
  have hn : ¬ Function.Injective profile := by
    intro h
    have hc := Fintype.card_le_of_injective profile h
    change Fintype.card (Option ((Fin n → A5) × (Fin n → A5))) ≤ _ at hc
    rw [Fintype.card_option] at hc
    omega
  obtain ⟨j, k, heq, hne⟩ := Function.not_injective_iff.mp hn
  exact ⟨j, k, hne, fun i => congrArg (fun u => u.1 i) heq,
    fun i => congrArg (fun u => u.2 i) heq⟩


section Regular

variable (Q : Type) [Fintype Q]

-- This modulus makes multiplication by the group order equal to negation.
abbrev Coeff := ZMod (Fintype.card Q + 1)

def aug : AddSubgroup (Q → Coeff Q) where
  carrier := {v | ∑ x, v x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (∑ x : Q, (a x + b x)) = 0
    rw [Finset.sum_add_distrib, show (∑ x, a x) = 0 from ha,
      show (∑ x, b x) = 0 from hb, add_zero]
  neg_mem' := by
    intro a ha
    change (∑ x, -a x) = 0
    rw [Finset.sum_neg_distrib, show (∑ x, a x) = 0 from ha, neg_zero]

abbrev V := aug Q

theorem sum_zero (v : V Q) : ∑ x, (v : Q → Coeff Q) x = 0 := v.property

theorem card_smul (v : V Q) : Fintype.card Q • v = -v := by
  apply Subtype.ext
  funext x
  change Fintype.card Q • v.val x = -v.val x
  have hc : (Fintype.card Q : Coeff Q) = -1 := by
    have h := ZMod.natCast_self' (Fintype.card Q)
    exact eq_neg_of_add_eq_zero_left h
  rw [nsmul_eq_mul, hc, neg_one_mul]

variable [Group Q]

def translate (g : Q) (v : V Q) : V Q :=
  ⟨fun x => v.val (g⁻¹ * x), by
    change (∑ x, v.val (g⁻¹ * x)) = 0
    exact (Equiv.sum_comp (Equiv.mulLeft g⁻¹) v.val).trans (sum_zero Q v)⟩

def translation (g : Q) : V Q ≃+ V Q where
  toFun := translate Q g
  invFun := translate Q g⁻¹
  left_inv v := by
    apply Subtype.ext
    funext x
    change v.val (g⁻¹ * ((g⁻¹)⁻¹ * x)) = v.val x
    simp [← mul_assoc]
  right_inv v := by
    apply Subtype.ext
    funext x
    change v.val ((g⁻¹)⁻¹ * (g⁻¹ * x)) = v.val x
    simp [← mul_assoc]
  map_add' _ _ := rfl

def action : Q →* MulAut (Multiplicative (V Q)) where
  toFun g := (translation Q g).toMultiplicative
  map_one' := by
    ext v x
    change (Multiplicative.toAdd v).val ((1 : Q)⁻¹ * x) = (Multiplicative.toAdd v).val x
    simp
  map_mul' g h := by
    ext v x
    change (Multiplicative.toAdd v).val ((g * h)⁻¹ * x) =
      (Multiplicative.toAdd v).val (h⁻¹ * (g⁻¹ * x))
    simp [mul_assoc]

abbrev Product := SemidirectProduct (Multiplicative (V Q)) Q (action Q)

theorem sum_translate (v : V Q) : (∑ g : Q, translate Q g v) = 0 := by
  classical
  apply Subtype.ext
  funext x
  have hs : (∑ g : Q, v.val (g⁻¹ * x)) = 0 :=
    (((Equiv.inv Q).trans (Equiv.mulRight x)).sum_comp v.val).trans (sum_zero Q v)
  change ((aug Q).subtype (∑ g : Q, translate Q g v)) x = 0
  rw [map_sum, Finset.sum_apply]
  exact hs

-- Sum the differences over the whole group to recover the negative of the vector.
theorem mem_of_differences (K : AddSubgroup (V Q)) (v : V Q)
    (hv : ∀ h : Q, v - translate Q h v ∈ K) : v ∈ K := by
  classical
  have hs := K.sum_mem (t := Finset.univ) (fun h _ => hv h)
  rw [Finset.sum_sub_distrib, sum_translate Q, sub_zero, Finset.sum_const,
    Finset.card_univ, card_smul Q] at hs
  exact K.neg_mem_iff.mp hs

end Regular


section Quotient

variable (Q : Type) [Group Q] [Fintype Q]

abbrev left (v : V Q) : Product Q := SemidirectProduct.inl (Multiplicative.ofAdd v)

abbrev right (h : Q) : Product Q := SemidirectProduct.inr h

theorem left_sub_translate (v : V Q) (h : Q) :
    left Q (v - translate Q h v) = ⁅left Q v, right Q h⁆ := by
  rw [sub_eq_add_neg]
  let l : Multiplicative (V Q) →* Product Q := SemidirectProduct.inl
  change l (Multiplicative.ofAdd v * ((action Q h) (Multiplicative.ofAdd v))⁻¹) = _
  rw [map_mul, map_inv, SemidirectProduct.inl_aut, commutatorElement_def]
  change left Q v * (right Q h * left Q v * right Q h⁻¹)⁻¹ = _
  have hr : right Q h⁻¹ = (right Q h)⁻¹ := map_inv (SemidirectProduct.inr : Q →* Product Q) h
  rw [hr]
  group

theorem left_mem (N : Subgroup (Product Q)) (v : V Q)
    (h : ∀ g : Q, ⁅left Q v, right Q g⁆ ∈ N) : left Q v ∈ N := by
  let K := (N.comap (SemidirectProduct.inl : Multiplicative (V Q) →* Product Q)).toAddSubgroup'
  apply mem_of_differences Q K v
  intro g
  change left Q (v - translate Q g v) ∈ N
  rw [left_sub_translate]
  exact h g

theorem left_mem_commutator (v : V Q) : left Q v ∈ commutator (Product Q) := by
  unfold commutator
  exact left_mem Q _ v fun _ =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem center_quotient_product
    (hQ : ∀ (K : Subgroup Q) [K.Normal], Subgroup.center (Q ⧸ K) = ⊥)
    (N : Subgroup (Product Q)) [hN : N.Normal] :
    Subgroup.center (Product Q ⧸ N) = ⊥ := by
  classical
  refine le_antisymm ?_ bot_le
  intro z hz
  let p : Product Q →* Q := SemidirectProduct.rightHom
  have hp : Function.Surjective p := SemidirectProduct.rightHom_surjective
  let M := N.map p
  let : M.Normal := hN.map p hp
  let ψ : Product Q ⧸ N →* Q ⧸ M :=
    QuotientGroup.map N M p (Subgroup.le_comap_map p N)
  have hψ : Function.Surjective ψ :=
    QuotientGroup.map_surjective_of_surjective N M p
      ((QuotientGroup.mk'_surjective M).comp hp) (Subgroup.le_comap_map p N)
  have hproj : ψ z = 1 := by
    have hcen : ψ z ∈ Subgroup.center (Q ⧸ M) := by
      apply Subgroup.mem_center_iff.mpr
      intro x
      obtain ⟨y, rfl⟩ := hψ x
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz y]
    simpa [hQ M] using hcen
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
  have hpg : p g ∈ M := (QuotientGroup.eq_one_iff (N := M) _).mp hproj
  obtain ⟨k, hk, hkg⟩ := hpg
  let x := g * k⁻¹
  have hx : x.right = 1 := by
    change p (g * k⁻¹) = 1
    simp [← hkg]
  let v : V Q := Multiplicative.toAdd x.left
  have hv : left Q v = x := by
    ext
    · rfl
    · exact hx.symm
  let π := QuotientGroup.mk' N
  have heq : π (left Q v) = π g := by
    rw [hv]
    have hk' : π k = 1 := (QuotientGroup.eq_one_iff (N := N) k).mpr hk
    simp [π] at hk' ⊢
    simp [x, hk']
  have hvN : left Q v ∈ N := by
    apply left_mem Q N v
    intro h
    apply (QuotientGroup.eq_one_iff (N := N) _).mp
    change π ⁅left Q v, right Q h⁆ = 1
    rw [map_commutatorElement, heq, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hz (π (right Q h))).symm
  exact Subgroup.mem_bot.mpr (heq.symm.trans ((QuotientGroup.eq_one_iff (N := N) _).mpr hvN))

end Quotient


section Width

variable (Q : Type) [Group Q] [Fintype Q]

noncomputable def spike : V Q := by
  classical
  refine ⟨fun x => (if x = 1 then (Fintype.card Q : Coeff Q) else 0) - 1, ?_⟩
  change (∑ x : Q, ((if x = 1 then (Fintype.card Q : Coeff Q) else 0) - 1)) = 0
  simp [Finset.sum_sub_distrib]

variable (H : Subgroup Q) [Fintype H]

-- Summing over a subgroup is invariant under its action by translation.
def orbit (v : V Q) : Coeff Q := ∑ x : H, v.val x

theorem orbit_translate (h : H) (v : V Q) :
    orbit Q H (translate Q h v) = orbit Q H v := by
  exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun x : H => v.val x)

theorem orbit_spike :
    orbit Q H (spike Q) = (Fintype.card Q : Coeff Q) - (Fintype.card H : Coeff Q) := by
  classical
  have heq (x : H) : (x : Q) = 1 ↔ x = 1 := by simp
  change (∑ x : H, ((if (x : Q) = 1 then (Fintype.card Q : Coeff Q) else 0) - 1)) = _
  simp [heq, Finset.sum_sub_distrib]

theorem orbit_spike_ne_zero (hcard : Fintype.card H < Fintype.card Q) :
    orbit Q H (spike Q) ≠ 0 := by
  rw [orbit_spike, sub_ne_zero]
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (Nat.lt_succ_self _),
    ZMod.val_natCast_of_lt (hcard.trans (Nat.lt_succ_self _))] at hval
  exact (Nat.ne_of_lt hcard) hval.symm

abbrev preimage : Subgroup (Product Q) := H.comap SemidirectProduct.rightHom

def orbitHom : preimage Q H →* Multiplicative (Coeff Q) where
  toFun g := Multiplicative.ofAdd (orbit Q H (Multiplicative.toAdd g.val.left))
  map_one' := by
    change Multiplicative.ofAdd (∑ x : H, (0 : Coeff Q)) = Multiplicative.ofAdd 0
    simp
  map_mul' g k := by
    let h : H := ⟨g.val.right, g.property⟩
    let u := Multiplicative.toAdd g.val.left
    let v := Multiplicative.toAdd k.val.left
    change Multiplicative.ofAdd (orbit Q H (u + translate Q h v)) =
      Multiplicative.ofAdd (orbit Q H u + orbit Q H v)
    congr 1
    have hs : orbit Q H (u + translate Q h v) =
        orbit Q H u + orbit Q H (translate Q h v) := by
      exact Finset.sum_add_distrib
    rw [hs, orbit_translate]

theorem spike_ne_product (hcard : Fintype.card H < Fintype.card Q) (n : ℕ)
    (a b : Fin n → Product Q)
    (ha : ∀ i, a i ∈ preimage Q H) (hb : ∀ i, b i ∈ preimage Q H) :
    left Q (spike Q) ≠ (List.ofFn fun i => ⁅a i, b i⁆).prod := by
  intro heq
  let a' (i : Fin n) : preimage Q H := ⟨a i, ha i⟩
  let b' (i : Fin n) : preimage Q H := ⟨b i, hb i⟩
  let g : preimage Q H := ⟨left Q (spike Q), by
    change (1 : Q) ∈ H
    exact H.one_mem⟩
  let f := orbitHom Q H
  have hg : g = (List.ofFn fun i => ⁅a' i, b' i⁆).prod := by
    apply Subtype.ext
    change left Q (spike Q) = (preimage Q H).subtype (List.ofFn fun i => ⁅a' i, b' i⁆).prod
    rw [map_list_prod, List.map_ofFn]
    exact heq
  have h1 : f g = 1 := by
    rw [hg, map_list_prod, List.map_ofFn]
    have hmap : (⇑f ∘ fun i => ⁅a' i, b' i⁆) = fun _ => 1 := by
      funext i
      simp only [Function.comp_apply, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    rw [hmap]
    simp
  exact orbit_spike_ne_zero Q H hcard (congrArg Multiplicative.toAdd h1)

end Width

theorem construction (n : ℕ) : ∃ (G : Type) (_ : Group G) (_ : Finite G),
    (∀ (N : Subgroup G) [N.Normal], Subgroup.center (G ⧸ N) = ⊥) ∧
    ∃ g ∈ commutator G, ¬ ∃ (a b : Fin n → G),
      g = (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod := by
  classical
  let I := Index n
  let Q := I → A5
  let G := Product Q
  let : Finite G := Finite.of_equiv (Multiplicative (V Q) × Q)
    (SemidirectProduct.equivProd (φ := action Q)).symm
  refine ⟨G, inferInstance, inferInstance, ?_, left Q (spike Q), left_mem_commutator Q _, ?_⟩
  · apply center_quotient_product
    intro K hK
    exact center_quotient_pi (alternatingGroup.center_eq_bot (α := Fin 5) (by simp)) K
  · rintro ⟨a, b, hab⟩
    -- The chosen commutator factors agree at two coordinates, so their projections
    -- lie in a proper subgroup whose orbit sum detects the witness.
    obtain ⟨j, k, hjk, ha, hb⟩ := matching_coords n (fun i => (a i).right) (fun i => (b i).right)
    let ev (i : I) : Q →* A5 := Pi.evalMonoidHom (fun _ : I => A5) i
    let H := (ev j).eqLocus (ev k)
    let := Fintype.ofFinite H
    obtain ⟨t, ht⟩ : ∃ t : A5, t ≠ 1 := exists_ne 1
    have hm : Pi.mulSingle j t ∉ H := by
      change (Pi.mulSingle j t : Q) j ≠ (Pi.mulSingle j t : Q) k
      simpa [Ne.symm hjk] using ht
    have hc : Fintype.card H < Fintype.card Q := by
      apply Fintype.card_lt_of_injective_of_notMem (fun x : H => (x : Q))
        Subtype.coe_injective (b := Pi.mulSingle j t)
      rintro ⟨x, hx⟩
      exact hm (hx ▸ x.property)
    exact spike_ne_product Q H hc n a b ha hb hab

end MO349926

theorem OMA.solution : type_of% @OMA.S_mo_349926.main :=
  MO349926.construction

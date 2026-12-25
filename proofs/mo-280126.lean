import OMAStatements.S_mo_280126

namespace OMA_mo_280126

open OMA.S_mo_280126
open scoped BigOperators

noncomputable section

variable {G : Type} [Group G] [Finite G]
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private def fixedDim (ρ : Representation ℂ G V) (K : Subgroup G) : ℕ :=
  Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype))

omit [Finite G] in
private theorem fixedDim_prod (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (K : Subgroup G) : fixedDim (ρ.prod σ) K = fixedDim ρ K + fixedDim σ K := by
  let e : Representation.invariants ((ρ.prod σ).comp K.subtype) ≃ₗ[ℂ]
      Representation.invariants (ρ.comp K.subtype) × Representation.invariants (σ.comp K.subtype) :=
    { toFun := fun x => (⟨x.1.1, fun g => congrArg Prod.fst (x.2 g)⟩,
                          ⟨x.1.2, fun g => congrArg Prod.snd (x.2 g)⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), fun g => Prod.ext (x.1.2 g) (x.2.2 g)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans Module.finrank_prod

private def fixedEquiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : V ≃ₗ[ℂ] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) (K : Subgroup G) :
    Representation.invariants (ρ.comp K.subtype) ≃ₗ[ℂ] Representation.invariants (σ.comp K.subtype) where
  toFun x := ⟨e x.1, fun g => (he g x.1).symm.trans (congrArg e (x.2 g))⟩
  invFun x := ⟨e.symm x.1, fun g => e.injective (by
    change e (ρ (g : G) (e.symm x.1)) = e (e.symm x.1)
    rw [he, e.apply_symm_apply]
    exact x.2 g)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' r x := Subtype.ext (e.map_smul r x.1)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem chi_congr (H : Subgroup G) {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (e : V ≃ₗ[ℂ] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) :
    chiRep ρ H = chiRep σ H := by
  classical
  unfold chiRep
  congr 1
  apply Finset.sum_congr rfl
  intro K _
  rw [(fixedEquiv e he K).finrank_eq]

private theorem chi_prod (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (H : Subgroup G) : chiRep (ρ.prod σ) H = chiRep ρ H + chiRep σ H := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let S := Finset.univ.filter (fun K : Subgroup G => H ≤ K)
  change -(∑ K ∈ S, mob K ⊤ * (fixedDim (ρ.prod σ) K : ℤ)) =
    -(∑ K ∈ S, mob K ⊤ * (fixedDim ρ K : ℤ)) + -(∑ K ∈ S, mob K ⊤ * (fixedDim σ K : ℤ))
  simp only [fixedDim_prod, Nat.cast_add, mul_add, Finset.sum_add_distrib, neg_add_rev]
  ac_rfl

private theorem chi_compl (H : Subgroup G) (ρ : Representation ℂ G V)
    (A B : Subrepresentation ρ) (hc : IsCompl A B) :
    chiRep ρ H = chiRep A.toRepresentation H + chiRep B.toRepresentation H := by
  have hc' : IsCompl A.toSubmodule B.toSubmodule := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hc.inf_eq_bot
    · exact congrArg Subrepresentation.toSubmodule hc.sup_eq_top
  rw [← chi_prod]
  symm
  apply chi_congr H (Submodule.prodEquivOfIsCompl _ _ hc')
  intro g x
  rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', map_add]
  rfl

/-- Maschke decomposition preserves a common weak sign for the Möbius sum. -/
private theorem chi_nonneg_of_irreducible (H : Subgroup G) (ε : ℤ)
    (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), ρ.IsIrreducible → 0 ≤ ε * chiRep ρ H)
    (ρ : Representation ℂ G V) : 0 ≤ ε * chiRep ρ H := by
  suffices ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n → 0 ≤ ε * chiRep ρ H by
    exact this _ V ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hn
    by_cases hz : n = 0
    · have hV : Subsingleton V := (Module.finrank_zero_iff).mp (hn.trans hz)
      have hχ : chiRep ρ H = 0 := by
        classical
        unfold chiRep
        simp [Module.finrank_eq_zero_of_subsingleton]
      simp [hχ]
    by_cases hi : ρ.IsIrreducible
    · exact h V ρ hi
    have hex : ∃ A : Subrepresentation ρ, A ≠ ⊥ ∧ A ≠ ⊤ := by
      by_contra hn'
      push Not at hn'
      apply hi
      change IsSimpleOrder (Subrepresentation ρ)
      rw [isSimpleOrder_iff_isAtom_top]
      change (⊤ : Subrepresentation ρ) ≠ ⊥ ∧ ∀ A < (⊤ : Subrepresentation ρ), A = ⊥
      refine ⟨?_, fun A hA => ?_⟩
      · intro he
        have hV : (⊤ : Submodule ℂ V) = ⊥ := congrArg Subrepresentation.toSubmodule he
        apply hz
        rw [← hn, ← finrank_top ℂ V, hV, finrank_bot]
      · by_contra hb
        exact hA.ne (hn' A hb)
    obtain ⟨A, hAb, hAt⟩ := hex
    have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
    have : Representation.IsSemisimpleRepresentation ρ := inferInstance
    obtain ⟨B, hc⟩ := exists_isCompl A
    have hBt : B ≠ ⊤ := by
      intro he
      apply hAb
      simpa [he] using hc.inf_eq_bot
    have dim_lt (D : Subrepresentation ρ) (hd : D ≠ ⊤) :
        Module.finrank ℂ D.toSubmodule < n := by
      rw [← hn, ← finrank_top ℂ V]
      apply Submodule.finrank_lt_finrank_of_lt
      exact lt_of_le_of_ne le_top (fun ht => hd (Subrepresentation.toSubmodule_injective ht))
    rw [chi_compl H ρ A B hc, mul_add]
    exact add_nonneg (ih _ (dim_lt A hAt) _ A.toRepresentation rfl)
      (ih _ (dim_lt B hBt) _ B.toRepresentation rfl)

end

private abbrev Point := Fin 8
private abbrev Perm8 := Equiv.Perm Point
private abbrev Key := Fin 512

private def point (p : ℕ) (x : Point) : Point :=
  ⟨p / 8 ^ x.val % 8, Nat.mod_lt _ (by decide)⟩

private def code (p : Point → Point) : ℕ :=
  Fin.foldr 8 (fun x r => (p x).val + 8*r) 0

private theorem point_code (p : Point → Point) (x : Point) : point (code p) x = p x := by
  apply Fin.ext
  have hb (i : Point) := (p i).isLt
  fin_cases x <;>
    simp [point, code, Fin.foldr_succ, Fin.foldr_zero] <;> omega

private theorem code_inj : Function.Injective code := by
  intro p q h
  funext x
  rw [← point_code p x, h, point_code]

private def mulCode (a b : ℕ) : ℕ := code (fun x => point a (point b x))
private def key (a : ℕ) : Key := ⟨a % 512, Nat.mod_lt _ (by decide)⟩

private theorem mulCode_eq (p q : Perm8) :
    mulCode (code p) (code q) = code (⇑(p * q) : Point → Point) := by
  unfold mulCode
  congr 1
  funext x
  rw [point_code, point_code]
  rfl

private noncomputable def perm (p : ℕ) : Perm8 :=
  if h : Function.Bijective (point p) then Equiv.ofBijective (point p) h else 1

private abbrev Index := Fin 36

private def identityCode : ℕ := 16434824

/-- The permutations are encoded by their eight images in base eight and indexed by
their first three images. A zero entry denotes a missing permutation. -/
private def permutationTable : ℕ :=
  0x4439f5aca1f43285f3621bf21547f189d3f00000008c15ee000000213dec1a23ebc5c1ea6b09e950e7e800000008bbe6cd03e50000005711e33857e2a1e5e166ade000000042c3de2a61dd0755dc000000948ddad02bd9b919d8000000a607d6119dd57463d4c0d9d30000009ab1d12f4bd00000007151ce8327cd598bcca84dcb0ee9ca000000d635c800000035a9c678c5c5ca97c4856bc3b333c24e5dc10000000000000000008585bd0d1bbc5053bba0c7ba7621b92ab9b80000000000000000000000000000000000000000000000004199af000000000000e427ac88f1ab2e0faa13b5a97d43a8a531a7000000681fa500000023aba315f3a25e87a1ecd5a034459f0000001ca99dab839c000000f2919a815f99467b98708b97000000e233953dd19406cf93000000ac79919797900a578f0000004fc18d62f58cf5098b9c3b8a000000b1af888ea38700000031778554bf84be158367d982e9cb810000000000004c897e000000c1a37c39417b063d7a88677973157880b577000000000000650f740b9973ec437251f1713e2770000000000000000000000000000000000000000000000000298d67e11766000000000000c475637ce1620f2f615bb36011635f87a15e0000005c1d5c00000023795afa0559c8cf58ce1157303f5600000018f7549f035300000063cd51e5e95078294f1dc54e000000eb314c426f4bd3874a0000008d7d484747476a73460000002fe544f0ad43999f42dd3941000000000000a9913e2c2d3d00000014e53b7a833a433b39c5573805ab37000000e88735000000a1733337b1327c55314e9f30c8332f60af2e000000000000478d2b1f172aed612939f52800000000000000000000000000000000000000000000000058d11f3d0b1ec3951d000000000000a46f1a0afd19f7231822e7170fd316677115000000f81b13000000d58f11bcbd10af050f54770e193f0d000000dea10be1dd0a0000006beb08751d07e6b5065de3050000002b5f03ccfb02bba7010000000000002254fe0b42fd46e0fc000000d418fab10cf998aaf85602f70000009d10f5287af400000010def2e2a8f1a7c4f03320ef0578ee000000dc84ec00000083e2ea584ee9ea1ce81a94e7bc22e640fce5000000000000e70ae2cbd0e1356ee0000000000000000000000000000000000000000000000000845cd7f4c0d63b88d5a31ed40000000000001e6ad1d2f2d0c14acf8a8ecef064cd17accc000000ba70ca0000005f58c8a8e8c7539ac6c62ec5f952c40000003eccc29774c1000000000000644abed0b0bd3706bc829cbb00000019d8b9ae62b8b016b700000021ceb51eb2b4e650b30000008f8ab174f8b00cccaff182ae0000007b90ac3c68ab000000c276a9873ea86352a72ef0a607e6a5000000b88ea3000000f43ca1dd9aa0c6889f161e9e98729de0ea9c000000000000bf409933dc9800000000000000000000000000000000000000000000000095e08fa3b88e7e0c8dcc5e8c137a8b000000000000fac6883a3a879cd686ef1885a5fc84d7c28300000072ee8100000000000012a67e61687db8347cca0a7b8f507a00000055cc786ac0770000000e747543d674942e73bd8872000000f13a7099066f5e306e00000009ee6ce3446b707c6a000000cfa8684c6a67778466f9a0650000001d5c63c2be62000000ab7660a22c5fe8585e530e5dd5705c0000001bca5a0000009ee45817385781fa56dc4655ee8c54b3e0530000000000007a5e50000000000000000000000000000000000000000000000000d1d447ad4e468bbc457f2a445af843f6664200000000000000000095323e5a163d68dc3ca7283b31ea3acec4390000002d583700000073a235f594345cca3386f632aa3e3100000066642f2bc62e0000004f722cd11e2bf8b82a9dac29000000d4a62745de263f3425000000eae223af9c22797a210000008b1a1fb0f41ee54c1d3aae1c000000de521a57e819000000b9c2177e98168cee15c7ba14367c13000000f3561100000052bc0fee2a0ec9f80dbd660c9bd40b774e0a000000000000000000000000000000000000000000000000000000000000

private structure GroupData where
  generators : List ℕ
  ranks : ℕ
  moebius : ℤ
  orbitCount : ℕ
  orbitLabels : List ℕ
  orbitWitnesses : List ℕ
  isEven : Bool

/-- Each subgroup is given by generators, distances to the identity along left
multiplications by generators, its Möbius value, and orbit and parity data.
The distances are stored as hexadecimal digits, with 15 denoting a missing element. -/
private def subgroupTable : List GroupData := [
  ⟨[9925825],
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    -4, 4, [0, 0, 1, 1, 2, 3, 3, 2], [136, 193, 136, 193, 136, 136, 193, 193], true⟩,
  ⟨[9925825, 859068],
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0, 2, [0, 0, 1, 1, 0, 1, 1, 0], [136, 193, 136, 193, 444, 359, 444, 359], true⟩,
  ⟨[9925825, 1742055],
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffff1ffff2fffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    2, 3, [0, 0, 1, 1, 0, 2, 2, 0], [136, 193, 188, 231, 188, 231, 188, 231], false⟩,
  ⟨[9925825, 4471285],
    0xffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0, 2, [0, 0, 1, 1, 1, 0, 0, 1], [136, 193, 136, 193, 302, 501, 302, 501], true⟩,
  ⟨[9925825, 9272648],
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    2, 3, [0, 0, 1, 1, 2, 1, 1, 2], [328, 193, 136, 193, 385, 328, 385, 328], false⟩,
  ⟨[9925825, 11788371],
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffff,
    0, 2, [0, 0, 0, 0, 1, 1, 1, 1], [136, 193, 26, 83, 136, 26, 83, 193], true⟩,
  ⟨[9925825, 517797],
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2fffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffff1fffffffff1fffffffffffffffff2ffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    1, 2, [0, 0, 1, 1, 0, 0, 0, 0], [136, 193, 165, 254, 236, 165, 254, 183], true⟩,
  ⟨[9925825, 1521751],
    0xffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffff,
    1, 2, [0, 0, 0, 0, 0, 1, 1, 0], [136, 193, 314, 483, 28, 28, 87, 87], true⟩,
  ⟨[9925825, 5135809],
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    1, 2, [0, 0, 1, 1, 1, 1, 1, 1], [264, 449, 136, 193, 264, 321, 392, 449], true⟩,
  ⟨[9925825, 8518230],
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2fffffffffffffffffffffffffffff,
    1, 2, [0, 0, 0, 0, 1, 0, 0, 1], [136, 193, 370, 427, 29, 29, 86, 86], true⟩,
  ⟨[9925825, 371511],
    0xfffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffff,
    1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [136, 193, 26, 83, 492, 421, 382, 311], true⟩,
  ⟨[9925825, 572390],
    0xfffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffff2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffff,
    1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [136, 193, 26, 83, 372, 317, 486, 431], true⟩,
  ⟨[9925825, 859068, 1742055],
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2fffffffffffffffffffffffff1ffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffff1ffff2fffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0, 2, [0, 0, 1, 1, 0, 1, 1, 0], [328, 193, 188, 231, 444, 359, 444, 231], false⟩,
  ⟨[9925825, 859068, 4471285],
    0xffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffff,
    1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [136, 193, 26, 83, 444, 501, 302, 359], true⟩,
  ⟨[9925825, 6172782],
    0xffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0, 1, [0, 0, 0, 0, 0, 0, 0, 0], [136, 193, 282, 467, 444, 53, 110, 359], false⟩,
  ⟨[9925825, 1139551],
    0xffffffffff4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffff,
    1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [136, 193, 34, 123, 404, 501, 302, 351], true⟩,
  ⟨[9925825, 1924195],
    0xffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [136, 193, 58, 99, 412, 501, 302, 343], true⟩,
  ⟨[9925825, 10278534],
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffff2fff3ffff4fffffffffffffffffffffffff2fffffffffff1ffff3ffff4fffffffffffff1fff2ffffffffffffffffffffffffffff0f3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    -1, 2, [0, 0, 1, 1, 0, 0, 0, 0], [240, 193, 165, 231, 188, 165, 254, 231], false⟩,
  ⟨[9925825, 5961795],
    0xffffffffffffffffffffffffffff3fffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2fffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffff1ffff4fffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffff3ffffffffffffffffffffffffffffffffffffff4fffffffffffffffff2ffffffffff,
    -1, 2, [0, 0, 0, 0, 0, 1, 1, 0], [280, 193, 10, 483, 188, 231, 87, 87], false⟩,
  ⟨[9925825, 5535502],
    0xffffffffff4fffffffffffffffffffffffffffffffffffffff1fffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4fffffffffffffffffffffffffffffff2fffffff2ffffffffffffffffffff3fffffff2fffffffffffffffffffffffffffffffffffffff1ffffffffffffffff3fffffff3fffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0, 2, [0, 0, 1, 1, 1, 0, 0, 1], [176, 233, 176, 233, 270, 501, 270, 501], true⟩,
  ⟨[9925825, 6248648],
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffff4ffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff4ffffff2ffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffff2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    -1, 2, [0, 0, 1, 1, 1, 1, 1, 1], [200, 449, 129, 200, 264, 328, 392, 449], false⟩,
  ⟨[9925825, 8844850],
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffff6ffffffffffffff4fffffffffffffffffffffffffffffffffffffffff5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffff1fffffffffffffffffffffffffffffffffff3ffffffffffffffffffff0ffffffffffffffffffffffffffff2ffffffffffffffffffff5fffffffffffffffffffffffffffffffffff1ffffffffffffffffffff4fffffffffffffffffffffffffffff,
    -1, 2, [0, 0, 0, 0, 1, 0, 0, 1], [328, 193, 50, 427, 107, 157, 86, 86], false⟩,
  ⟨[9925825, 10212363],
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffff1ffffffff1fffffffffffffffffffffffffffffffffffffff3ffffffffffffffff0ffff2ffffffffffffffffffffffffffffffffffffffffff3ffff4ffffffffffffffff3fffffffffffffffffffffffffffffffffffffff4ffffffff2fffff2fffffffffff,
    0, 2, [0, 0, 0, 0, 1, 1, 1, 1], [88, 193, 202, 11, 153, 11, 88, 193], true⟩,
  ⟨[9925825, 1438626],
    0xfffffffffffffffffff2fff4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff3fffffffffffffffffffffffffffffffffff4ff2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5fff1ffffffffffffffffffffffffffffffffffffffffffffffffff4fffff0fffffffffffffffffffffffffffffffffffffffffffffffffff24fffffffffffffffffffffffffffffffffffffffffffffffffff1ffff5ffffffffffffffffffffffffff,
    -1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [488, 305, 418, 379, 492, 421, 382, 311], false⟩,
  ⟨[9925825, 677775],
    0xfffffffffffffffffffffffff4fffffff7ffffffffffffffffffffffffffffffffffffffffffffff4fffffffffffffffffffffffffffffff1ffffffffffffffffffffffffff5fffffffffffffffffffffffffffffffffffffffffffffff2ffffff3fffffffffffffffffffffffffffffffffffffff6fffffffffffffffffffffffffff2fffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffffffff3fffffffffffffffffffffff0ffffffffffffffffffff6fffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff5fffffffffffffff8ffffffffffffffffffffffffff,
    -1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [160, 193, 26, 115, 324, 317, 486, 399], false⟩,
  ⟨[9925825, 838831],
    0xffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff6ffff2ffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffff4ffffffffffffffffffffffffffffffffffffffff8ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffff1ffffffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffffffff4ffffffffffffffffff5fffffffffffffffffffff5ffffffffffffffffffffffffffffffff6fffffffffffffffffffffffff,
    -1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [80, 25, 58, 99, 244, 501, 302, 175], false⟩,
  ⟨[9925825, 1742055, 4471285],
    0xffffffffff1fffffffffffffffffffffffffffffffff3ffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4fffffffffffffffffffffffff4ffffffffffffffffffffffffffffff3fffffffffffffffffffffffff2fffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffff1ffff2fffffffffffffffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3ffffffffffffffffffffffffff3fffffffffffffffffffffffffffff2ffffffffffffffffffffffffff4ffffffffffffffffffffffffff,
    -1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [328, 193, 282, 83, 444, 501, 110, 231], false⟩,
  ⟨[9925825, 995169],
    0xffffffffff4ffffffffffffffffffffffffffffffffffffffff2fffffffffffffffffff2fffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffffffffff3f3ffffffffffffffffffffffffffffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffff1ffffffffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffffff1fffffffffffff4ffffffffffffffffffffffffffffffffffffffffff0ffffffffffff2fffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffffffffff3fff3ffffffffffffffffffffffffffffff,
    -1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [440, 353, 234, 123, 404, 501, 302, 351], false⟩,
  ⟨[9925825, 446355],
    0xfffffffffffffffffff3fffffffffffffffff3ffffffffffffffffffffffff6fffffffffffffffffffffffffff4fffffffffffffffff2ffffffffff5fffffffff5fffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffff4fffffffff4fffffffffffffffffffffffffffffffffff4ffffffffff5fffffffff6fffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffff1fffffffff5fffffffffffffffff5ffffffffffffffffffffffffffff0ffffffffffffffff1fffffffffffffffff3fffffffffffffffff6ffffffffffffffffffff2fffffffffffffffff2fffffffffffffffff7ffffffffffffffffffffffffff,
    0, 1, [0, 0, 0, 0, 0, 0, 0, 0], [264, 449, 346, 403, 492, 165, 254, 311], true⟩,
  ⟨[9925825, 371511, 572390],
    0xffffffffff4ffffffff2fffff3fffffffffffffffffffffffffffffffffffffffff3ffffffffffff1fffffffff3ffffffffffffffffffffffffffffffffffffff2fffffffff2ffffffffffff3fffffffffffffffffffffffffffffffffffffffff2fffff1ffffffff4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffff3ffffffff1fffffffffffffffffffffffffffffffffffffff3ffffffffffffffff0ffff3ffffffffffffffffffffffffffffffffffffffffff2ffff3ffffffffffffffff2fffffffffffffffffffffffffffffffffffffff2ffffffff3fffff3fffffffffff,
    0, 1, [0, 0, 0, 0, 0, 0, 0, 0], [88, 193, 202, 11, 444, 317, 486, 311], true⟩,
  ⟨[9925825, 977354],
    0xffffffffff6ffffffffffffffffffffffffffff4fffffffffffff2ffffffffffffffff2fffffffffffff6ffffffffffffffffffffff5fffffffffffffffffffffffffffffffff5fffffffffffffffff34ffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff3fffffffffffff3ffff4fffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffff1fffffffff5fffffffffffffffff5ffffffffffffffffffffffffffff0ffffffffffff3ffffffffffffffffffffffffffffffffffff4fffffffffffffffff2fffffffffffffffffffffffffffffffff4ffff5fffffffffffff1fffffffffffffff,
    0, 1, [0, 0, 0, 0, 0, 0, 0, 0], [352, 441, 458, 259, 404, 165, 254, 351], true⟩,
  ⟨[9925825, 1291689],
    0xfffffffffffffffffffffffff3ff5f3fffffffffffffffffffffffffffffffffffffffffffffffff3fff5f3ffffffffffffffffffffffffffffffffffffffffffffffffffff4f4f4ffffffffffffffffffffffffffffffffffffffffffffffffff2ff4f2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff13ffff1fffffffffffffffffffffffffffffffffffffffffffffffffff42fff0ffffffffffffffffffffffffffffffffffffffffffffffff55ff5fffffffffffffffffffffffffffffffffffffffffffffffffffff66f6ffffffffffffffffffffffffff,
    0, 1, [0, 0, 0, 0, 0, 0, 0, 0], [368, 425, 314, 483, 28, 317, 486, 87], true⟩,
  ⟨[9925825, 859068, 1139551],
    0xffffffffff4fffffffffffffffffffffffffffffffffffffff4fffffff4ffffffff2fffffffffffffffffffffffffffffff4fffffff2ffffffffffffffffffffffffffffffffffffffffffff1fffffff1fffffff3ffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffff3fffffff3ffffffffffffffffffff2fffffff3fffffffffffffffffffffffffffffffffffffff1ffffffffffffffff2fffffff3fffffffffffffffffffffffffffffff0ffffffffffff2fffffffffffffffffffffff3fffffffffffffff4ffffffffffffffffffffffff4fffffffffffffffffffffff3fffffff4ffffffffffffffffffffffffff,
    0, 1, [0, 0, 0, 0, 0, 0, 0, 0], [176, 233, 58, 99, 444, 501, 270, 351], true⟩,
  ⟨[9925825, 947317],
    0xffffffffff5fffffffffffffffff5fffffffffffffffffffffffffffffffff5ffffff2fffffffffffffffffffffffffffff2fffffffffffffffffff4ffffffffffffffffffffffffffffffffffff3fffffffffff3fffffffffffffffffffff5ffffff6fffffffffff6fffffffffffffffffffffffffffffffffffff6ffffffffffffffffff3fffffffffffffffffffffffffffff1fffffffffffffffffffff1ffffffffffffffffff4fffffffffffffffff2fffffffffffffffffff0ffffffffffffffffff3fffffffffffffffff3fffffffffff5ffffffffffffffffffffffffffff4fffffffffff4fffffffffffffffff4ffffffffffffffffffffffffffff,
    0, 1, [0, 0, 0, 0, 0, 0, 0, 0], [264, 449, 58, 99, 28, 117, 46, 87], true⟩,
  ⟨[9925825, 720153],
    0xffffffffff8f5ff8fff668fff9ffaf5ffffffb7af6f4fff4fa9ffcffff7bff8ffffaf6afffffffff9fff8f7fff5fffbabff8fff7ffa4cfffffff47f91f9ff7fff4ffff9afffaf9f7ffffffffbfff5ffa5afffbff9ffcff6ffaf28fffffff839fff8ffbf65fff75fff9fff67fffffffff5f7fff5fffffafb6b8fffff8faafbffff8a2ffffff8ff59ffff8ff98f7fffbfbffffffff7f6ffff98ffaf9ff78ffff1fff8fbfcf7fffff9af7ff6ff83b9ffffff6f6ff8fffffffffff86fff09ff99ffffff46ff2af78ffff9ffff9faffaf93fff65ffffac9ff8ffffffffffff7f9f8fff9ff4afffffaaf9f98faffff3ffff53fff8bf9fff47fffafaf6f7fffffffffff,
    -1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [464, 281, 458, 403, 444, 165, 486, 311], true⟩,
  ⟨[14038472, 5787369],
    0xffffffffff875775f3f9883af89f9998f977f867f8787f77f59885f5f61776afff797a66ffffffff9ff7676aaf8fba898f78f8877f899f568f8877f45f56689ff6fa99459ff68657ffffffff99ff988999f7fa7887f87f98a7f776f384f7559ff76f76978f5f983458ff5748ffffffff788ff878988f6f68598f66f2473f649ff977f5585f65f68877f8f829999ff797ffffffff9978ff8794a7f7f13368f8aff9868f864f966f4994f94f79888f9f786898ff86ffffffff68996ff072287fbff88887f76f8777f665f896f787afaaf6a769faf599988ff8ffffffff654887fff898987f7f78786f86f9795f887f999f8789f98f986a9f7f768878ffffffffff,
    1, 1, [0, 0, 0, 0, 0, 0, 0, 0], [440, 281, 378, 403, 476, 165, 238, 311], false⟩]

private structure JoinData where
  target : ℕ
  words : List ℕ

/-- The joins of the base subgroup with individual elements. Each word records
successive left multiplications, with generator indices starting at one and read
from the least significant hexadecimal digit. -/
private def singletonTable : List JoinData := [
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨18, [1, 18]⟩,
  ⟨22, [1, 2]⟩,
  ⟨35, [37529980117281, 139809]⟩,
  ⟨34, [1, 572596754]⟩,
  ⟨35, [142289801762, 571613714]⟩,
  ⟨30, [1, 34]⟩,
  ⟨0, []⟩,
  ⟨22, [1, 290]⟩,
  ⟨0, []⟩,
  ⟨35, [572596770, 4626]⟩,
  ⟨35, [304226593, 19933499105570]⟩,
  ⟨34, [1, 19933499040289]⟩,
  ⟨34, [1, 139810]⟩,
  ⟨35, [317901150229010, 8738]⟩,
  ⟨0, []⟩,
  ⟨25, [1, 4642]⟩,
  ⟨5, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨7, [1, 18]⟩,
  ⟨9, [1, 18]⟩,
  ⟨27, [1, 74273]⟩,
  ⟨23, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 530]⟩,
  ⟨15, [1, 289]⟩,
  ⟨35, [582818776293665, 139554]⟩,
  ⟨0, []⟩,
  ⟨35, [555884833, 36430215782945]⟩,
  ⟨35, [2236946, 142306517538]⟩,
  ⟨34, [1, 2171169]⟩,
  ⟨0, []⟩,
  ⟨35, [1246112129313, 2341328785954]⟩,
  ⟨24, [1, 135698]⟩,
  ⟨35, [4866576914, 19937809797650]⟩,
  ⟨28, [1, 8737]⟩,
  ⟨0, []⟩,
  ⟨33, [1, 18]⟩,
  ⟨34, [1, 34742802]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 1241818145058]⟩,
  ⟨21, [1, 2]⟩,
  ⟨34, [1, 142306517537]⟩,
  ⟨34, [1, 2345356304930]⟩,
  ⟨14, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨35, [1245844738593, 8893108770]⟩,
  ⟨0, []⟩,
  ⟨35, [1246112125473, 4850852370]⟩,
  ⟨16, [1, 18]⟩,
  ⟨34, [1, 4626]⟩,
  ⟨35, [1245844677153, 572658194]⟩,
  ⟨35, [4642, 8894157330]⟩,
  ⟨28, [1, 8481]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨22, [1, 18]⟩,
  ⟨18, [1, 2]⟩,
  ⟨30, [1, 8737]⟩,
  ⟨35, [8894095906, 9161544225]⟩,
  ⟨34, [1, 77612589346]⟩,
  ⟨35, [2341313061153, 2171410]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨25, [1, 135698]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨5, [1, 2]⟩,
  ⟨23, [1, 33]⟩,
  ⟨27, [1, 2171169]⟩,
  ⟨9, [1, 2]⟩,
  ⟨7, [1, 2]⟩,
  ⟨22, [1, 530]⟩,
  ⟨0, []⟩,
  ⟨35, [317901165957650, 34]⟩,
  ⟨0, []⟩,
  ⟨35, [572658210, 34742561]⟩,
  ⟨34, [1, 34742561]⟩,
  ⟨34, [1, 146584773138]⟩,
  ⟨35, [8893108769, 37529727406610]⟩,
  ⟨35, [142305534482, 9145753890]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 34]⟩,
  ⟨16, [1, 2]⟩,
  ⟨0, []⟩,
  ⟨28, [1, 4641]⟩,
  ⟨35, [135698, 4866576930]⟩,
  ⟨35, [1245844677153, 8893112865]⟩,
  ⟨34, [1, 146584772897]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 2341313061153]⟩,
  ⟨21, [1, 18]⟩,
  ⟨35, [146584707617, 4867625490]⟩,
  ⟨0, []⟩,
  ⟨14, [1, 2]⟩,
  ⟨34, [1, 5102979796570657]⟩,
  ⟨35, [146584769042, 19933499105570]⟩,
  ⟨0, []⟩,
  ⟨35, [2171426, 36430215782930]⟩,
  ⟨24, [1, 4642]⟩,
  ⟨34, [1, 304161058]⟩,
  ⟨33, [1, 2]⟩,
  ⟨0, []⟩,
  ⟨28, [1, 34]⟩,
  ⟨34, [1, 290]⟩,
  ⟨0, []⟩,
  ⟨35, [77882008097, 18948626]⟩,
  ⟨15, [1, 33]⟩,
  ⟨34, [1, 74273]⟩,
  ⟨35, [4850786594, 2345608028449]⟩,
  ⟨35, [4866576929, 37461276365345]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨20, [1, 18]⟩,
  ⟨0, []⟩,
  ⟨22, [1, 545]⟩,
  ⟨34, [1, 4866580770]⟩,
  ⟨35, [9145754146, 2345607963169]⟩,
  ⟨17, [1, 2]⟩,
  ⟨34, [1, 5102975754310177]⟩,
  ⟨0, [1]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨35, [142306517522, 36426190295585]⟩,
  ⟨31, [1, 545]⟩,
  ⟨31, [1, 33]⟩,
  ⟨23, [1, 1184274]⟩,
  ⟨35, [19869074596129, 555885074]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨35, [19933499105569, 290]⟩,
  ⟨22, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨33, [1, 545]⟩,
  ⟨21, [1, 289]⟩,
  ⟨34, [1, 555819297]⟩,
  ⟨35, [8737, 19937542410770]⟩,
  ⟨24, [1, 289]⟩,
  ⟨35, [1246112125473, 146600497698]⟩,
  ⟨0, []⟩,
  ⟨35, [4866576929, 9145819425]⟩,
  ⟨0, []⟩,
  ⟨6, [1, 2]⟩,
  ⟨34, [1, 37461260575010]⟩,
  ⟨34, [1, 1184274]⟩,
  ⟨19, [1, 289]⟩,
  ⟨17, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 146601484578]⟩,
  ⟨35, [35725602, 2276636889634]⟩,
  ⟨0, []⟩,
  ⟨33, [1, 33]⟩,
  ⟨25, [1, 2]⟩,
  ⟨19, [1, 530]⟩,
  ⟨34, [1, 8894161185]⟩,
  ⟨0, []⟩,
  ⟨27, [1, 1184274]⟩,
  ⟨35, [8737, 555884834]⟩,
  ⟨35, [582819027951905, 77865230881]⟩,
  ⟨0, []⟩,
  ⟨6, [1, 34]⟩,
  ⟨35, [142306517282, 74274]⟩,
  ⟨34, [1, 317905193476385]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 2276636828178]⟩,
  ⟨2, [1, 33]⟩,
  ⟨34, [1, 571609633]⟩,
  ⟨35, [582818776293665, 9145754145]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, [1]⟩,
  ⟨35, [9145754146, 2341329834514]⟩,
  ⟨0, []⟩,
  ⟨35, [9162531106, 8894161185]⟩,
  ⟨23, [1, 546]⟩,
  ⟨31, [1, 289]⟩,
  ⟨31, [1, 546]⟩,
  ⟨20, [1, 2]⟩,
  ⟨0, []⟩,
  ⟨22, [1, 34]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 2276904280610]⟩,
  ⟨17, [1, 18]⟩,
  ⟨35, [142306517522, 146584707618]⟩,
  ⟨34, [1, 8894095890]⟩,
  ⟨22, [1, 289]⟩,
  ⟨35, [2276904276513, 530]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨35, [18948385, 2345607963154]⟩,
  ⟨34, [1, 1188385]⟩,
  ⟨21, [1, 33]⟩,
  ⟨33, [1, 546]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨34, [1, 146333049377]⟩,
  ⟨35, [1245843694098, 34738706]⟩,
  ⟨34, [1, 77881024802]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨35, [77882008097, 1241818145057]⟩,
  ⟨34, [1, 4850852129]⟩,
  ⟨2, [1, 2]⟩,
  ⟨34, [1, 1245843690017]⟩,
  ⟨19, [1, 290]⟩,
  ⟨27, [1, 546]⟩,
  ⟨0, []⟩,
  ⟨6, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨35, [77881025057, 142306517281]⟩,
  ⟨35, [18948385, 9145754145]⟩,
  ⟨17, [1, 33]⟩,
  ⟨19, [1, 33]⟩,
  ⟨34, [1, 9161544226]⟩,
  ⟨0, []⟩,
  ⟨25, [1, 18]⟩,
  ⟨33, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨35, [303178258, 2345355321634]⟩,
  ⟨35, [142305534482, 2345355321889]⟩,
  ⟨24, [1, 33]⟩,
  ⟨35, [555884833, 572596514]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 546]⟩,
  ⟨34, [1, 2345623757330]⟩,
  ⟨6, [1, 18]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨20, [1, 33]⟩,
  ⟨35, [8894095906, 9145754130]⟩,
  ⟨30, [1, 18]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 2276904276513]⟩,
  ⟨19, [1, 545]⟩,
  ⟨27, [1, 289]⟩,
  ⟨8, [1, 18]⟩,
  ⟨0, []⟩,
  ⟨35, [19937542349089, 36426190234145]⟩,
  ⟨25, [1, 18948385]⟩,
  ⟨0, []⟩,
  ⟨35, [146332066322, 4867563810]⟩,
  ⟨19, [1, 2]⟩,
  ⟨34, [1, 77865292322]⟩,
  ⟨34, [1, 142306578978]⟩,
  ⟨30, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨28, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨24, [1, 8737]⟩,
  ⟨35, [9145753889, 37529980051745]⟩,
  ⟨35, [35725602, 4866581010]⟩,
  ⟨18, [1, 33]⟩,
  ⟨34, [1, 2]⟩,
  ⟨14, [1, 546]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨34, [1, 1246096335393]⟩,
  ⟨35, [1246096396833, 37461008917025]⟩,
  ⟨34, [1, 4641]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨35, [36430468423969, 2276888551714]⟩,
  ⟨34, [1, 142289801761]⟩,
  ⟨34, [1, 303174162]⟩,
  ⟨35, [9145753889, 35787298]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨3, [1, 33]⟩,
  ⟨35, [304226593, 146600501778]⟩,
  ⟨35, [19933499105569, 9161544225]⟩,
  ⟨23, [1, 74273]⟩,
  ⟨34, [1, 18948626]⟩,
  ⟨34, [1, 146332062242]⟩,
  ⟨0, []⟩,
  ⟨35, [317901165957650, 571609634]⟩,
  ⟨0, []⟩,
  ⟨10, [1, 2]⟩,
  ⟨31, [1, 290]⟩,
  ⟨35, [1245843694098, 77612589586]⟩,
  ⟨7, [1, 33]⟩,
  ⟨35, [135698, 19933514830370]⟩,
  ⟨0, []⟩,
  ⟨11, [1, 18]⟩,
  ⟨35, [77881020962, 9162531105]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨8, [1, 289]⟩,
  ⟨34, [1, 289]⟩,
  ⟨34, [1, 77613572641]⟩,
  ⟨24, [1, 18]⟩,
  ⟨0, []⟩,
  ⟨35, [9162531346, 19937794007570]⟩,
  ⟨35, [9162531106, 2341329773074]⟩,
  ⟨4, [1, 2]⟩,
  ⟨0, []⟩,
  ⟨35, [146332066322, 545]⟩,
  ⟨34, [1, 2276636893473]⟩,
  ⟨34, [1, 545]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 9145753890]⟩,
  ⟨35, [37529980117281, 77881020961]⟩,
  ⟨35, [37461260575009, 8894157345]⟩,
  ⟨34, [1, 555880994]⟩,
  ⟨0, []⟩,
  ⟨35, [77881025057, 8481]⟩,
  ⟨34, [1, 317901165961505]⟩,
  ⟨0, []⟩,
  ⟨35, [4866576914, 4867564065]⟩,
  ⟨16, [1, 289]⟩,
  ⟨35, [146584769042, 2341329772834]⟩,
  ⟨35, [2341313057313, 2276636893474]⟩,
  ⟨28, [1, 18]⟩,
  ⟨0, []⟩,
  ⟨35, [1245844738593, 146601484578]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 2341313057298]⟩,
  ⟨15, [1, 2]⟩,
  ⟨30, [1, 4641]⟩,
  ⟨27, [1, 2]⟩,
  ⟨35, [4850786594, 2345623753234]⟩,
  ⟨33, [1, 530]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨25, [1, 289]⟩,
  ⟨1, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨31, [1, 18]⟩,
  ⟨35, [2345356304673, 4867563810]⟩,
  ⟨9, [1, 33]⟩,
  ⟨35, [1246096396833, 1246113112354]⟩,
  ⟨11, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨35, [572658210, 8894157330]⟩,
  ⟨34, [1, 2345608024610]⟩,
  ⟨34, [1, 9145815585]⟩,
  ⟨35, [9145819426, 19937809797665]⟩,
  ⟨23, [1, 18]⟩,
  ⟨35, [9145815586, 9161544210]⟩,
  ⟨0, []⟩,
  ⟨10, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨4, [1, 33]⟩,
  ⟨34, [1, 19937541362209]⟩,
  ⟨35, [1241818145058, 74017]⟩,
  ⟨35, [2341313061153, 142289805601]⟩,
  ⟨34, [1, 4850852370]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 74017]⟩,
  ⟨8, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 146333049121]⟩,
  ⟨34, [1, 33]⟩,
  ⟨35, [19869074596129, 1246096335394]⟩,
  ⟨35, [19937542349089, 2345356366354]⟩,
  ⟨0, []⟩,
  ⟨24, [1, 2]⟩,
  ⟨35, [36430468423969, 37461277352225]⟩,
  ⟨35, [1246112129313, 2276888486434]⟩,
  ⟨0, []⟩,
  ⟨28, [1, 2]⟩,
  ⟨15, [1, 18]⟩,
  ⟨34, [1, 142306517282]⟩,
  ⟨0, []⟩,
  ⟨35, [146584707617, 2341313057314]⟩,
  ⟨34, [1, 77865292306]⟩,
  ⟨35, [2345356304673, 571609634]⟩,
  ⟨35, [582819027951905, 4641]⟩,
  ⟨0, []⟩,
  ⟨16, [1, 33]⟩,
  ⟨35, [2171426, 304222754]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 146584769057]⟩,
  ⟨34, [1, 1241817162017]⟩,
  ⟨34, [1, 37461007933730]⟩,
  ⟨23, [1, 2]⟩,
  ⟨35, [77881020962, 2341313061409]⟩,
  ⟨0, []⟩,
  ⟨10, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨35, [9145815586, 4850786850]⟩,
  ⟨35, [37461260575009, 8893112850]⟩,
  ⟨31, [1, 2]⟩,
  ⟨35, [9161548066, 146332066338]⟩,
  ⟨9, [1, 289]⟩,
  ⟨35, [317901150229010, 4866576930]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨11, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨27, [1, 18]⟩,
  ⟨30, [1, 8481]⟩,
  ⟨33, [1, 290]⟩,
  ⟨35, [2236946, 37461008978465]⟩,
  ⟨1, [1, 2]⟩,
  ⟨25, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨8, [1, 2]⟩,
  ⟨25, [1, 8737]⟩,
  ⟨35, [9162531346, 37525685146145]⟩,
  ⟨34, [1, 2276888547858]⟩,
  ⟨19, [1, 18]⟩,
  ⟨35, [1241818145058, 8893112850]⟩,
  ⟨0, []⟩,
  ⟨20, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨30, [1, 2]⟩,
  ⟨35, [142289801762, 4850852130]⟩,
  ⟨27, [1, 33]⟩,
  ⟨19, [1, 34]⟩,
  ⟨34, [1, 77881025042]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 18]⟩,
  ⟨18, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨14, [1, 8737]⟩,
  ⟨34, [1, 8481]⟩,
  ⟨35, [9161548066, 2345623753249]⟩,
  ⟨34, [1, 146333110817]⟩,
  ⟨0, []⟩,
  ⟨30, [1, 289]⟩,
  ⟨34, [1, 146584707362]⟩,
  ⟨28, [1, 33]⟩,
  ⟨0, []⟩,
  ⟨35, [303178258, 8894095650]⟩,
  ⟨35, [303178273, 2341313061154]⟩,
  ⟨24, [1, 18948385]⟩,
  ⟨0, []⟩,
  ⟨35, [142306517282, 572596514]⟩,
  ⟨31, [1, 530]⟩,
  ⟨35, [4642, 2341313061154]⟩,
  ⟨7, [1, 289]⟩,
  ⟨0, []⟩,
  ⟨35, [9145819426, 555819554]⟩,
  ⟨11, [1, 2]⟩,
  ⟨0, []⟩,
  ⟨23, [1, 2171169]⟩,
  ⟨35, [2276904276513, 1241801433377]⟩,
  ⟨34, [1, 1241818206738]⟩,
  ⟨34, [1, 139554]⟩,
  ⟨10, [1, 18]⟩,
  ⟨0, []⟩,
  ⟨35, [572596770, 77613634066]⟩,
  ⟨0, []⟩,
  ⟨34, [1, 77881024801]⟩,
  ⟨35, [2341313057313, 1246112125474]⟩,
  ⟨35, [303178273, 572596769]⟩,
  ⟨34, [1, 8738]⟩,
  ⟨35, [8893108769, 2276904280609]⟩,
  ⟨3, [1, 2]⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩,
  ⟨0, []⟩]

/-- The joins of incomparable pairs of subgroups, with words in the concatenated
generator lists. Comparable pairs have the larger subgroup as their join. -/
private def joinTable : List (List JoinData) := [
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨12, [1, 2, 4]⟩, ⟨13, [1, 2, 4]⟩, ⟨12, [1, 2, 66]⟩,
   ⟨13, [1, 2, 36]⟩, ⟨34, [1, 4342820]⟩, ⟨34, [1, 37896770]⟩, ⟨34, [1, 9698550081]⟩, ⟨34, [1, 606348324]⟩,
   ⟨29, [1, 4, 578]⟩, ⟨29, [1, 16916, 4]⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨32, [1, 2, 4]⟩, ⟨32, [1, 2, 16916]⟩, ⟨35, [292615766593, 608310308]⟩, ⟨35, [86505693508, 1108616258]⟩, ⟨32, [1, 2, 577]⟩,
   ⟨35, [321, 1143218498]⟩, ⟨35, [578, 9701507604]⟩, ⟨29, [1, 5153, 532]⟩, ⟨35, [8927846722, 283805753665]⟩, ⟨35, [69288513, 86457336340]⟩,
   ⟨35, [606347586, 9236]⟩, ⟨0, []⟩, ⟨35, [4330532, 17441]⟩, ⟨34, [1, 267300]⟩, ⟨0, []⟩,
   ⟨34, [1, 271380]⟩, ⟨34, [1, 1327682]⟩, ⟨0, []⟩, ⟨34, [1, 2368577]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨26, [1, 2, 4]⟩, ⟨12, [1, 66, 2]⟩,
   ⟨26, [1, 2, 578]⟩, ⟨17, [1, 1057]⟩, ⟨18, [1, 1057]⟩, ⟨35, [2604243052987163681, 284579468324]⟩, ⟨35, [5669224798360612, 1162468367016257]⟩,
   ⟨35, [5406594084, 37896513]⟩, ⟨35, [155224982082, 71439393]⟩, ⟨0, []⟩, ⟨26, [1, 2, 5]⟩, ⟨26, [1, 2, 577]⟩,
   ⟨35, [2285528760898, 69473313]⟩, ⟨35, [86505505345, 148516]⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨35, [606159380, 1089]⟩,
   ⟨35, [321, 337723970]⟩, ⟨35, [9249, 37896724]⟩, ⟨35, [34874404, 578]⟩, ⟨35, [2376257, 9733162049]⟩, ⟨35, [82452, 354128981213716]⟩,
   ⟨35, [34873666, 9360422768746817]⟩, ⟨0, []⟩, ⟨35, [1319233, 5438194754]⟩, ⟨35, [279105, 2179649]⟩, ⟨35, [5390914, 151874]⟩,
   ⟨35, [37897249, 339887137]⟩, ⟨35, [1108623938, 82498]⟩, ⟨35, [1380263234, 5441]⟩, ⟨35, [267300, 1145193028]⟩, ⟨35, [17441, 71582020]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨26, [1, 578, 2]⟩,
   ⟨13, [1, 36, 2]⟩, ⟨30, [1, 580]⟩, ⟨33, [1, 322]⟩, ⟨33, [1, 577]⟩, ⟨30, [1, 322]⟩,
   ⟨29, [1, 4, 9249]⟩, ⟨29, [1, 9249, 4]⟩, ⟨26, [1, 5, 2]⟩, ⟨0, []⟩, ⟨26, [1, 1057, 2]⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨35, [17786225697, 1143219268]⟩, ⟨35, [578, 155762041156]⟩, ⟨0, []⟩,
   ⟨35, [321, 293169402945]⟩, ⟨35, [4484552204609, 71752832259108]⟩, ⟨29, [1, 66, 577]⟩, ⟨35, [2285480580129, 292615766596]⟩, ⟨35, [4342337, 71752835273748]⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 1315876]⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨34, [1, 69485121]⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨26, [1, 16961, 9249]⟩, ⟨35, [292664132161, 4553223324225]⟩, ⟨35, [337912868, 1384091096100]⟩, ⟨20, [1, 1057]⟩, ⟨21, [1, 1057]⟩,
   ⟨35, [1111638593, 68428833]⟩, ⟨35, [1108615490, 148036]⟩, ⟨0, []⟩, ⟨26, [1, 36, 5]⟩, ⟨26, [1, 1090, 1057]⟩,
   ⟨35, [69477409, 4342082]⟩, ⟨35, [283805565460, 2376212]⟩, ⟨35, [18291507780, 37884964]⟩, ⟨35, [18291507780, 69288514]⟩, ⟨35, [1143226946, 1089]⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨35, [1143226946, 148513]⟩, ⟨35, [69485604, 1145193026]⟩, ⟨35, [71748540252481, 86505690148]⟩,
   ⟨35, [72654003642689, 634698490716481]⟩, ⟨0, []⟩, ⟨35, [1145181252, 87011116065]⟩, ⟨35, [4461601, 4330529]⟩, ⟨35, [72503890, 9298]⟩,
   ⟨35, [1143226946, 271393]⟩, ⟨35, [18323087682, 147988]⟩, ⟨35, [86320417, 5441]⟩, ⟨35, [267330, 9252]⟩, ⟨35, [5438194756, 71582020]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨28, [1, 1090]⟩, ⟨31, [1, 577]⟩, ⟨28, [1, 532]⟩, ⟨31, [1, 1057]⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨26, [1, 5, 66]⟩, ⟨0, []⟩, ⟨26, [1, 577, 580]⟩,
   ⟨32, [1, 9236, 4]⟩, ⟨32, [1, 580, 16961]⟩, ⟨35, [136225, 1319234]⟩, ⟨35, [18323088452, 136228]⟩, ⟨32, [1, 16961, 532]⟩,
   ⟨35, [321, 2179604]⟩, ⟨35, [4484283769889, 21107745]⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨35, [155176801313, 2179393]⟩, ⟨0, []⟩, ⟨35, [271396, 5186]⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨34, [1, 4342081]⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 69484866]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 578]⟩, ⟨28, [1, 1042]⟩, ⟨30, [1, 577]⟩,
   ⟨28, [1, 578]⟩, ⟨34, [1, 5154]⟩, ⟨35, [353280205858, 1092887570]⟩, ⟨34, [1, 2368066]⟩, ⟨35, [2368577, 9731981889]⟩,
   ⟨30, [1, 578]⟩, ⟨34, [1, 8769]⟩, ⟨0, []⟩, ⟨35, [69354020, 37884961]⟩, ⟨34, [1, 4330514]⟩,
   ⟨35, [321, 574755874]⟩, ⟨35, [21119554, 148033]⟩, ⟨34, [1, 2179649]⟩, ⟨35, [37896770, 574755858]⟩, ⟨35, [8514, 37889042]⟩,
   ⟨35, [69354049, 21111842]⟩, ⟨35, [72500545, 86327892]⟩, ⟨35, [71439393, 82212]⟩, ⟨0, []⟩, ⟨34, [1, 5410]⟩,
   ⟨0, []⟩, ⟨34, [1, 17442]⟩, ⟨34, [1, 75077]⟩, ⟨34, [1, 8772]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨33, [1, 1042]⟩, ⟨31, [1, 577]⟩,
   ⟨34, [1, 1094787394]⟩, ⟨31, [1, 1060]⟩, ⟨35, [78469407762, 37823524]⟩, ⟨34, [1, 5317665]⟩, ⟨35, [1142047009, 271393]⟩,
   ⟨34, [1, 605176129]⟩, ⟨33, [1, 1060]⟩, ⟨35, [69472834, 19145746]⟩, ⟨0, []⟩, ⟨34, [1, 16962]⟩,
   ⟨35, [321, 16962]⟩, ⟨35, [279778050337, 17486189588]⟩, ⟨34, [1, 74050]⟩, ⟨35, [69472788, 2368530]⟩, ⟨35, [21054018, 37884961]⟩,
   ⟨35, [5406531906, 266817]⟩, ⟨35, [344657, 1414800658]⟩, ⟨35, [147745, 1196609]⟩, ⟨34, [1, 17441]⟩, ⟨34, [1, 337218]⟩,
   ⟨34, [1, 4676]⟩, ⟨0, []⟩, ⟨34, [1, 148769]⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 1196324]⟩,
   ⟨28, [1, 292]⟩, ⟨34, [1, 4269121]⟩, ⟨35, [1346, 306336337]⟩, ⟨34, [1, 147749]⟩, ⟨35, [1111769665, 1111565378]⟩,
   ⟨34, [1, 1319234]⟩, ⟨33, [1, 578]⟩, ⟨35, [1111564610, 1092887617]⟩, ⟨35, [1111564610, 82498]⟩, ⟨34, [1, 2364449]⟩,
   ⟨0, []⟩, ⟨35, [68424722, 557978642]⟩, ⟨34, [1, 66]⟩, ⟨35, [1092883010, 78402109729]⟩, ⟨35, [17737786386, 19141186]⟩,
   ⟨35, [69477394, 1315393]⟩, ⟨35, [345362, 68310034]⟩, ⟨35, [1092698690, 34869780]⟩, ⟨0, []⟩, ⟨34, [1, 20802]⟩,
   ⟨34, [1, 5156]⟩, ⟨34, [1, 532]⟩, ⟨34, [1, 2441505]⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨34, [1, 303309121]⟩, ⟨31, [1, 1042]⟩, ⟨35, [1316, 4346450]⟩, ⟨34, [1, 1196626]⟩, ⟨35, [4342052, 74788]⟩,
   ⟨30, [1, 1042]⟩, ⟨34, [1, 17444]⟩, ⟨35, [69476673, 557916481]⟩, ⟨35, [68305188, 18291433793]⟩, ⟨34, [1, 292]⟩,
   ⟨35, [321, 1111565348]⟩, ⟨0, []⟩, ⟨34, [1, 279108]⟩, ⟨35, [4330561, 271428]⟩, ⟨35, [9249, 4852945938]⟩,
   ⟨35, [271380, 4330529]⟩, ⟨35, [4346964, 38081089]⟩, ⟨35, [74050, 4342820]⟩, ⟨34, [1, 147988]⟩, ⟨34, [1, 270661]⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 1196369]⟩, ⟨34, [1, 1057]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨29, [1, 2, 4]⟩, ⟨35, [625103442, 332357]⟩, ⟨29, [1, 2, 1060]⟩, ⟨35, [605176386, 4342820]⟩,
   ⟨34, [1, 2179604]⟩, ⟨34, [1, 4269121]⟩, ⟨35, [34750994, 69288466]⟩, ⟨35, [17786225217, 136228]⟩, ⟨34, [1, 4342804]⟩,
   ⟨35, [321, 606356513]⟩, ⟨35, [68428097, 21107730]⟩, ⟨29, [1, 2, 1057]⟩, ⟨0, []⟩, ⟨35, [21119508, 37896481]⟩,
   ⟨35, [77646271506, 34873665]⟩, ⟨35, [1380073764, 16980]⟩, ⟨35, [148516, 82498]⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨34, [1, 2179361]⟩, ⟨34, [1, 4268353]⟩, ⟨34, [1, 283684]⟩, ⟨34, [1, 577]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨35, [1411720274, 21541]⟩, ⟨29, [1, 1061, 2]⟩, ⟨35, [69477409, 1060]⟩,
   ⟨34, [1, 2233362]⟩, ⟨34, [1, 82209]⟩, ⟨35, [74785, 1315394]⟩, ⟨35, [69472833, 35922452]⟩, ⟨34, [1, 5138]⟩,
   ⟨35, [321, 2180129]⟩, ⟨35, [1092698690, 68305441]⟩, ⟨29, [1, 532, 2]⟩, ⟨35, [37896769, 37896481]⟩, ⟨0, []⟩,
   ⟨35, [36, 2244929]⟩, ⟨35, [18559942945, 283201]⟩, ⟨35, [140321, 1327649]⟩, ⟨34, [1, 136257]⟩, ⟨0, []⟩,
   ⟨34, [1, 37897249]⟩, ⟨0, []⟩, ⟨34, [1, 1106]⟩, ⟨34, [1, 82977]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨26, [1, 3, 6]⟩, ⟨26, [1, 3, 849]⟩,
   ⟨35, [1394947363, 5409]⟩, ⟨35, [892678738, 593]⟩, ⟨35, [14266028625, 37037349]⟩, ⟨35, [90817504561, 1394943265]⟩, ⟨35, [892674897, 1361]⟩,
   ⟨35, [337, 22172243]⟩, ⟨35, [594, 3482917]⟩, ⟨35, [51721525, 851]⟩, ⟨35, [3494737, 3233074]⟩, ⟨35, [86805, 2314579]⟩,
   ⟨35, [51720531, 9493]⟩, ⟨0, []⟩, ⟨35, [1388881, 21793]⟩, ⟨35, [349009, 21073]⟩, ⟨35, [6509395, 12899]⟩,
   ⟨35, [3478866, 333089]⟩, ⟨35, [51728722, 5413]⟩, ⟨35, [1663448611, 5665]⟩, ⟨35, [333109, 597]⟩, ⟨35, [21809, 1397074]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨26, [1, 1329, 3]⟩,
   ⟨32, [1, 2, 5]⟩, ⟨32, [1, 2, 12882]⟩, ⟨35, [144675, 5387553]⟩, ⟨35, [851, 2437713]⟩, ⟨32, [1, 2, 593]⟩,
   ⟨35, [337, 2433873]⟩, ⟨35, [594, 336722]⟩, ⟨29, [1, 83, 849]⟩, ⟨35, [559108946, 22033945425]⟩, ⟨35, [5460817, 1397969746]⟩,
   ⟨35, [623190354, 9493]⟩, ⟨0, []⟩, ⟨35, [5379365, 21793]⟩, ⟨34, [1, 348755]⟩, ⟨0, []⟩,
   ⟨34, [1, 337173]⟩, ⟨34, [1, 5583186]⟩, ⟨0, []⟩, ⟨34, [1, 5387553]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨35, [17752663073, 5154]⟩, ⟨35, [17752663076, 139585]⟩, ⟨35, [140324, 69485089]⟩, ⟨35, [271394, 2368036]⟩, ⟨35, [37897252, 1089]⟩,
   ⟨35, [321, 4342308]⟩, ⟨35, [35734049, 34874402]⟩, ⟨35, [558113828, 139842]⟩, ⟨35, [148004, 1143084065]⟩, ⟨35, [68424740, 2179394]⟩,
   ⟨35, [69342241, 2233364]⟩, ⟨0, []⟩, ⟨35, [21107780, 17442]⟩, ⟨35, [36, 4333889]⟩, ⟨35, [86320161, 594]⟩,
   ⟨35, [2180130, 267298]⟩, ⟨35, [148004, 136258]⟩, ⟨35, [1411727954, 5441]⟩, ⟨35, [279585, 139588]⟩, ⟨35, [82500, 38019620]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨32, [1, 1060, 2]⟩, ⟨35, [21119508, 2367809]⟩, ⟨35, [74050, 1111638593]⟩, ⟨32, [1, 16673, 2]⟩,
   ⟨35, [321, 1143219218]⟩, ⟨35, [9682633282, 37822785]⟩, ⟨34, [1, 4330529]⟩, ⟨35, [5153, 148548]⟩, ⟨35, [18956818, 1108612116]⟩,
   ⟨35, [5403583506, 267297]⟩, ⟨35, [1411654674, 9300]⟩, ⟨0, []⟩, ⟨34, [1, 1184786]⟩, ⟨34, [1, 345381]⟩,
   ⟨0, []⟩, ⟨34, [1, 322]⟩, ⟨0, []⟩, ⟨34, [1, 4464962]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨35, [9198248993, 1109672228]⟩, ⟨35, [35734049, 68293650]⟩, ⟨32, [1, 577, 1057]⟩,
   ⟨35, [321, 4268354]⟩, ⟨35, [1319956, 9701573186]⟩, ⟨34, [1, 532]⟩, ⟨35, [19153953, 4473874]⟩, ⟨35, [4342082, 17516729362]⟩,
   ⟨0, []⟩, ⟨35, [78420976673, 283666]⟩, ⟨35, [18323083841, 9281]⟩, ⟨34, [1, 21054497]⟩, ⟨34, [1, 9537]⟩,
   ⟨34, [1, 82962]⟩, ⟨34, [1, 74817]⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨35, [34874386, 71451201]⟩, ⟨35, [4676, 1089]⟩,
   ⟨35, [321, 4628]⟩, ⟨35, [1319490, 35922465]⟩, ⟨35, [16676, 1319492]⟩, ⟨35, [2376257, 17474]⟩, ⟨35, [1319460, 147746]⟩,
   ⟨35, [9234, 19022113]⟩, ⟨35, [283220, 35988801]⟩, ⟨35, [21111361, 1319954]⟩, ⟨35, [1327681, 2179604]⟩, ⟨35, [86609, 4346433]⟩,
   ⟨35, [558113825, 21238338]⟩, ⟨35, [36, 74305]⟩, ⟨35, [17697, 5441]⟩, ⟨35, [2363970, 21045825]⟩, ⟨35, [279074, 71582020]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨35, [16676, 1089]⟩,
   ⟨35, [321, 35799585]⟩, ⟨35, [2368065, 5138]⟩, ⟨35, [4676, 16962]⟩, ⟨35, [578, 35733793]⟩, ⟨35, [21111841, 2364436]⟩,
   ⟨35, [37830948, 270913]⟩, ⟨35, [1317, 72426818]⟩, ⟨35, [19022369, 18956578]⟩, ⟨35, [2368530, 82210]⟩, ⟨35, [21537, 266818]⟩,
   ⟨35, [577, 35734049]⟩, ⟨35, [606348308, 271393]⟩, ⟨35, [283684, 5441]⟩, ⟨35, [279588, 37897250]⟩, ⟨35, [4465185, 74785]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨35, [321, 545]⟩, ⟨35, [74306, 545]⟩, ⟨34, [1, 577]⟩, ⟨35, [279585, 545]⟩, ⟨35, [17737794081, 545]⟩,
   ⟨35, [9699598657, 545]⟩, ⟨35, [69477698, 545]⟩, ⟨35, [4342308, 545]⟩, ⟨34, [1, 16674]⟩, ⟨34, [1, 8532]⟩,
   ⟨34, [1, 1057]⟩, ⟨34, [1, 4676]⟩, ⟨0, []⟩, ⟨34, [1, 4334610]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨35, [289, 69354049]⟩, ⟨35, [289, 271378]⟩, ⟨35, [289, 1197121]⟩, ⟨35, [289, 19010593]⟩,
   ⟨35, [289, 1319489]⟩, ⟨35, [289, 5514322]⟩, ⟨35, [289, 9250]⟩, ⟨35, [289, 71451201]⟩, ⟨35, [289, 5317201]⟩,
   ⟨35, [289, 2237473]⟩, ⟨35, [289, 1058]⟩, ⟨35, [289, 5441]⟩, ⟨35, [289, 2376740]⟩, ⟨35, [289, 140322]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨35, [4276756, 306258241]⟩, ⟨35, [1197092, 2363922]⟩, ⟨35, [4674, 21053762]⟩,
   ⟨35, [557990177, 18949153]⟩, ⟨35, [16961, 4531492]⟩, ⟨35, [136225, 21107265]⟩, ⟨35, [38020129, 74020]⟩, ⟨35, [1384769, 69281089]⟩,
   ⟨35, [69477409, 4342802]⟩, ⟨35, [1108615490, 34873665]⟩, ⟨35, [1060, 5441]⟩, ⟨35, [34750756, 1319972]⟩, ⟨35, [148545, 9234]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨35, [557990180, 606224914]⟩, ⟨35, [271396, 574759969]⟩,
   ⟨35, [37896513, 2363970]⟩, ⟨35, [68305474, 1060]⟩, ⟨35, [2376228, 1319970]⟩, ⟨34, [1, 4628]⟩, ⟨0, []⟩,
   ⟨34, [1, 8484]⟩, ⟨34, [1, 2245138]⟩, ⟨34, [1, 283666]⟩, ⟨34, [1, 1090]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨35, [266817, 4334146]⟩,
   ⟨35, [68297281, 35922497]⟩, ⟨35, [4334625, 140580]⟩, ⟨35, [148034, 21242402]⟩, ⟨35, [1108615490, 69485121]⟩, ⟨35, [86320417, 86319441]⟩,
   ⟨35, [4464961, 271396]⟩, ⟨35, [147746, 9249]⟩, ⟨35, [20769, 5441]⟩, ⟨35, [270914, 4268609]⟩, ⟨35, [17474, 71569953]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨35, [82450, 1242340344338]⟩, ⟨35, [74770, 2441810]⟩, ⟨35, [71582276, 306455570]⟩, ⟨35, [68293652, 1184786]⟩, ⟨35, [5390914, 69476673]⟩,
   ⟨35, [580, 21045540]⟩, ⟨35, [266817, 21119508]⟩, ⟨35, [5509697, 5441]⟩, ⟨35, [34750753, 17483174420]⟩, ⟨35, [337723713, 82498]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨35, [69542930, 4538962]⟩, ⟨35, [16916, 1184324]⟩, ⟨35, [37884961, 19145748]⟩, ⟨35, [82, 5579041]⟩,
   ⟨35, [34873633, 18949140]⟩, ⟨35, [5186, 37831713]⟩, ⟨35, [5390930, 5441]⟩, ⟨35, [17786213409, 74770]⟩, ⟨35, [2376004, 68436546]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨35, [1384785, 1397298]⟩, ⟨35, [8981, 206117]⟩, ⟨35, [6443602, 9522]⟩,
   ⟨35, [2183730, 22106674]⟩, ⟨35, [595, 86610]⟩, ⟨35, [1649813074, 1589]⟩, ⟨35, [205137, 3289685]⟩, ⟨35, [21793, 5583185]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨35, [139586, 4276802]⟩, ⟨35, [348753, 74788]⟩,
   ⟨35, [16916, 147745]⟩, ⟨35, [5138, 2368546]⟩, ⟨35, [2363970, 8769]⟩, ⟨35, [271425, 82978]⟩, ⟨35, [16673, 71377428]⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 1346]⟩,
   ⟨34, [1, 9282]⟩, ⟨34, [1, 1188132]⟩, ⟨34, [1, 596]⟩, ⟨34, [1, 2171201]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨34, [1, 9042]⟩, ⟨34, [1, 152113]⟩, ⟨34, [1, 1379]⟩, ⟨34, [1, 593]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨34, [1, 1315346]⟩, ⟨34, [1, 9237]⟩, ⟨34, [1, 4330017]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 293]⟩, ⟨34, [1, 4465698]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨34, [1, 151858]⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩], 
  [⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
   ⟨0, []⟩]]
private def row (k : Key) : ℕ := (permutationTable >>> (24 * k.val)) % 16777216

private def subgroupData (i : Index) : GroupData :=
  subgroupTable[i.val]?.getD ⟨[], 0, 0, 0, [], [], false⟩

private def generators (i : Index) : List ℕ := (subgroupData i).generators

private def distance (i : Index) (k : Key) : ℕ :=
  ((subgroupData i).ranks >>> (4 * k.val)) % 16

private def marked (i : Index) (k : Key) : Bool := distance i k < 15

private def valid (i : Index) (p : ℕ) : Bool :=
  marked i (key p) && (row (key p) == p)

private def genSet (gs : List ℕ) : Set Perm8 := {p | ∃ g ∈ gs, perm g = p}

private theorem perm_code (a : ℕ) (h : Function.Bijective (point a))
    (hc : code (point a) = a) : code (⇑(perm a) : Point → Point) = a := by
  rw [perm, dif_pos h]
  exact hc

private def permCheck (a : ℕ) : Bool :=
  decide (Function.Bijective (point a)) && (code (point a) == a)

private theorem checked_perm (a : ℕ) (h : permCheck a = true) :
    code (⇑(perm a) : Point → Point) = a := by
  simp only [permCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact perm_code a h.1 h.2

private def verifyRow (i : Index) (k : Key) : Bool :=
  if marked i k then
    (row k != 0) && (key (row k) == k) &&
    (generators i).all (fun g => valid i (mulCode g (row k))) &&
    ((row k == identityCode) ||
      (generators i).any (fun g => distance i (key (mulCode g (row k))) < distance i k))
  else true

private theorem all_fin {n : ℕ} (p : Fin n → Bool)
    (h : (List.finRange n).all p = true) (k : Fin n) : p k = true :=
  List.all_eq_true.mp h k (List.mem_finRange k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rows_checked (i : Index) (k : Key) : verifyRow i k = true := by
  apply all_fin (verifyRow i) _ k
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem perms_checked (k : Key) : row k ≠ 0 → permCheck (row k) = true := by
  have h := all_fin (fun k => (row k == 0) || permCheck (row k)) (by decide +kernel) k
  simpa only [Bool.or_eq_true, beq_iff_eq, or_iff_not_imp_left] using h

private theorem ident_code : code (⇑(1 : Perm8) : Point → Point) = identityCode := by decide

private theorem id_checked (i : Index) : valid i identityCode = true := by
  fin_cases i <;> decide +kernel

private theorem verifyRow_spec (i : Index) (k : Key) (hv : marked i k = true) :
    row k ≠ 0 ∧ key (row k) = k ∧
    (∀ g ∈ generators i, valid i (mulCode g (row k)) = true) ∧
    (row k = identityCode ∨ ∃ g ∈ generators i,
      distance i (key (mulCode g (row k))) < distance i k) := by
  simpa only [verifyRow, hv, if_true, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, and_assoc] using rows_checked i k

private theorem marked_valid (i : Index) (p : ℕ) :
    valid i p = true ↔ marked i (key p) = true ∧ row (key p) = p := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq]

private def U (i : Index) : Subgroup Perm8 := Subgroup.closure (genSet (generators i))

private def groundIndex : Index := 35

private theorem gens_checked (i : Index) (a : ℕ) (ha : a ∈ generators i) :
    code (⇑(perm a) : Point → Point) = a := by
  have h : (generators i).all permCheck = true := by
    fin_cases i <;> decide +kernel
  exact checked_perm a (List.all_eq_true.mp h a ha)

private theorem stability (i : Index) {g p : ℕ} (hg : g ∈ generators i)
    (hp : valid i p = true) : valid i (mulCode g p) = true := by
  obtain ⟨hm, he⟩ := (marked_valid i p).mp hp
  simpa only [he] using (verifyRow_spec i (key p) hm).2.2.1 g hg

/-- Closure under left multiplication gives one inclusion, and descent in the recorded
distance gives the reverse inclusion. -/
private theorem mem_U (i : Index) (p : Perm8) :
    p ∈ U i ↔ valid i (code p) = true := by
  constructor
  · intro hp
    change p ∈ (U i).toSubmonoid at hp
    rw [U, Subgroup.closure_toSubmonoid_of_finite] at hp
    induction hp using Submonoid.closure_induction_left with
    | one => exact ident_code ▸ id_checked i
    | mul_left g hg q _ hq =>
      obtain ⟨a, ha, rfl⟩ := hg
      rw [← mulCode_eq, gens_checked i a ha]
      exact stability i ha hq
  · suffices ∀ n : ℕ, ∀ q : Perm8, distance i (key (code q)) = n →
      valid i (code q) = true → q ∈ U i by
      exact this _ p rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hn hq
      obtain ⟨hm, he⟩ := (marked_valid i (code q)).mp hq
      obtain hi | ⟨a, ha, hd⟩ := (verifyRow_spec i (key (code q)) hm).2.2.2
      · have : q = 1 := DFunLike.coe_injective (code_inj (he.symm.trans (hi.trans ident_code.symm)))
        exact this ▸ (U i).one_mem
      have ha' : perm a ∈ U i := Subgroup.subset_closure ⟨a, ha, rfl⟩
      have hc : code (⇑(perm a * q) : Point → Point) = mulCode a (code q) := by
        rw [← mulCode_eq, gens_checked i a ha]
      have hlt : distance i (key (code (⇑(perm a * q) : Point → Point))) < n := by
        simpa only [hc, he, hn] using hd
      have hm' : perm a * q ∈ U i := ih _ hlt _ rfl (hc ▸ stability i ha hq)
      simpa only [inv_mul_cancel_left] using (U i).mul_mem ((U i).inv_mem ha') hm'

private theorem row_member (i : Index) (k : Key) (hk : marked i k = true) :
    ∃ p ∈ U i, code (⇑p : Point → Point) = row k := by
  obtain ⟨hne, hkey, _, _⟩ := verifyRow_spec i k hk
  have he := checked_perm (row k) (perms_checked k hne)
  refine ⟨perm (row k), (mem_U _ _).mpr ?_, he⟩
  rw [he, marked_valid, hkey]
  exact ⟨hk, rfl⟩

private def included (i j : Index) : Bool := (generators i).all (valid j)

private theorem included_iff (i j : Index) : included i j = true ↔ U i ≤ U j := by
  simp only [included, List.all_eq_true, U, Subgroup.closure_le]
  change (∀ a ∈ generators i, valid j a = true) ↔ genSet (generators i) ⊆ U j
  constructor
  · rintro h _ ⟨a, ha, rfl⟩
    exact (mem_U j (perm a)).2 ((gens_checked i a ha).symm ▸ h a ha)
  · intro h a ha
    simpa only [gens_checked i a ha] using (mem_U j (perm a)).1 (h ⟨a, ha, rfl⟩)

private theorem U_le_ground (i : Index) : U i ≤ U groundIndex := by
  apply (included_iff _ _).mp
  fin_cases i <;> decide +kernel

private def wordValue (gs : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n + 1, w, x =>
    if w = 0 then x else
      wordValue gs n (w / 16) (mulCode (gs[(w % 16) - 1]?.getD identityCode) x)

private theorem nth_generator_exists {gs : List ℕ} {S : Subgroup Perm8}
    (hs : ∀ a ∈ gs, ∃ p ∈ S, code (⇑p : Point → Point) = a) (k : ℕ) :
    ∃ p ∈ S, code (⇑p : Point → Point) = gs[k]?.getD identityCode := by
  cases h : gs[k]? with
  | none => exact ⟨1, S.one_mem, ident_code⟩
  | some a => exact hs a (List.mem_of_getElem? h)

private theorem word_sound {gs : List ℕ} {S : Subgroup Perm8}
    (hs : ∀ a ∈ gs, ∃ p ∈ S, code (⇑p : Point → Point) = a)
    (fuel w : ℕ) (p : Perm8) (hp : p ∈ S) :
    ∃ q ∈ S, code (⇑q : Point → Point) = wordValue gs fuel w (code p) := by
  induction fuel generalizing w p with
  | zero => exact ⟨p, hp, rfl⟩
  | succ n ih =>
    by_cases hw : w = 0
    · exact ⟨p, hp, by simp [wordValue, hw]⟩
    · obtain ⟨g, hg, he⟩ := nth_generator_exists hs (w % 16 - 1)
      obtain ⟨q, hq, hc⟩ := ih (w / 16) (g * p) (S.mul_mem hg hp)
      exact ⟨q, hq, by simpa only [wordValue, if_neg hw, ← mulCode_eq, he] using hc⟩

private def wordsCheck (gs : List ℕ) (i : Index) (ws : List ℕ) : Bool :=
  (generators i).all (fun a => ws.any (fun w => wordValue gs 16 w identityCode == a))

private theorem words_sound {gs : List ℕ} {i : Index} {ws : List ℕ} {S : Subgroup Perm8}
    (hs : ∀ a ∈ gs, ∃ p ∈ S, code (⇑p : Point → Point) = a)
    (hw : wordsCheck gs i ws = true) : U i ≤ S := by
  rw [U, Subgroup.closure_le]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨w, _, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hw a ha)
  obtain ⟨q, hq, hq'⟩ := word_sound hs 16 w 1 S.one_mem
  have he' : perm a = q := by
    apply DFunLike.coe_injective
    apply code_inj
    rw [gens_checked i a ha, hq', ident_code]
    exact (beq_iff_eq.mp he).symm
  exact he' ▸ hq
private def baseCode : ℕ := 9925825

private theorem base_gens : generators 0 = [baseCode] := by decide +kernel

private theorem base_le (i : Index) : U 0 ≤ U i := by
  apply (included_iff _ _).mp
  fin_cases i <;> decide +kernel

private def resultIndex (d : JoinData) : Index :=
  ⟨d.target % 36, Nat.mod_lt _ (by decide)⟩

private def singleEntry (k : Key) : JoinData :=
  singletonTable[k.val]?.getD ⟨0, []⟩

private def singleCheck (k : Key) : Bool :=
  if marked groundIndex k then
    let d := singleEntry k
    marked (resultIndex d) k &&
      wordsCheck [baseCode, row k] (resultIndex d) d.words
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem single_checked (k : Key) : singleCheck k = true := by
  apply all_fin singleCheck _ k
  decide +kernel

private theorem single_cover {S : Subgroup Perm8} {p : Perm8}
    (hbase : U 0 ≤ S) (hp : p ∈ S) (hg : p ∈ U groundIndex) :
    ∃ i : Index, p ∈ U i ∧ U i ≤ S := by
  let k := key (code p)
  obtain ⟨hm, he⟩ := (marked_valid _ _).mp ((mem_U _ _).mp hg)
  let d := singleEntry k
  have hc : marked (resultIndex d) k = true ∧
      wordsCheck [baseCode, row k] (resultIndex d) d.words = true := by
    simpa only [singleCheck, k, d, hm, if_true, Bool.and_eq_true] using single_checked k
  refine ⟨resultIndex d, (mem_U _ _).2 ((marked_valid _ _).2 ⟨hc.1, he⟩), ?_⟩
  apply words_sound _ hc.2
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have hb : baseCode ∈ generators 0 := by simp [base_gens]
    exact ⟨perm baseCode, hbase (Subgroup.subset_closure ⟨baseCode, hb, rfl⟩),
      gens_checked 0 baseCode hb⟩
  · exact ⟨p, hp, he.symm⟩

private def pairEntry (i j : Index) : JoinData :=
  ((joinTable[i.val]?.getD [])[j.val]?).getD ⟨0, []⟩

private def pairCheck (i j : Index) : Bool :=
  if i.val < j.val then
    if included i j || included j i then true
    else
      let d := pairEntry i j
      included i (resultIndex d) && included j (resultIndex d) &&
        wordsCheck (generators i ++ generators j) (resultIndex d) d.words
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pairs_checked (i j : Index) : pairCheck i j = true := by
  apply all_fin (pairCheck i) _ j
  fin_cases i <;> decide +kernel

private theorem merge_ordered {S : Subgroup Perm8} {i j : Index}
    (hij : i.val < j.val) (hi : U i ≤ S) (hj : U j ≤ S) :
    ∃ k : Index, U i ≤ U k ∧ U j ≤ U k ∧ U k ≤ S := by
  by_cases hab : included i j = true
  · exact ⟨j, (included_iff _ _).1 hab, le_rfl, hj⟩
  by_cases hba : included j i = true
  · exact ⟨i, le_rfl, (included_iff _ _).1 hba, hi⟩
  let d := pairEntry i j
  have hc : included i (resultIndex d) = true ∧ included j (resultIndex d) = true ∧
      wordsCheck (generators i ++ generators j) (resultIndex d) d.words = true := by
    have hh : (included i j || included j i) = false := by simp [hab, hba]
    simpa only [pairCheck, d, hij, if_true, hh, Bool.false_eq_true, if_false,
      Bool.and_eq_true, and_assoc] using pairs_checked i j
  refine ⟨resultIndex d, (included_iff _ _).mp hc.1, (included_iff _ _).mp hc.2.1, ?_⟩
  apply words_sound _ hc.2.2
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨perm a, hi (Subgroup.subset_closure ⟨a, ha, rfl⟩), gens_checked i a ha⟩
  · exact ⟨perm a, hj (Subgroup.subset_closure ⟨a, ha, rfl⟩), gens_checked j a ha⟩

private theorem merge_cover {S : Subgroup Perm8} {i j : Index}
    (hi : U i ≤ S) (hj : U j ≤ S) :
    ∃ k : Index, U i ≤ U k ∧ U j ≤ U k ∧ U k ≤ S := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact merge_ordered h hi hj
  · obtain rfl : i = j := Fin.ext h
    exact ⟨i, le_rfl, le_rfl, hi⟩
  · obtain ⟨k, h₁, h₂, h₃⟩ := merge_ordered h hj hi
    exact ⟨k, h₂, h₁, h₃⟩

/-- The family contains a subgroup covering each individual element of an overgroup
of the base subgroup. Closure under joins lets a maximal member of the family inside
that overgroup contain all its elements. -/
private theorem classify_U (S : Subgroup Perm8) (hs : U 0 ≤ S)
    (ht : S ≤ U groundIndex) : ∃ i : Index, U i = S := by
  classical
  let J := Finset.univ.filter (fun i : Index => U i ≤ S)
  have hJ : ∀ i, i ∈ J ↔ U i ≤ S := by simp [J]
  obtain ⟨i, hi, hmax⟩ := J.exists_max_image (fun i => Nat.card (U i))
    ⟨0, (hJ 0).2 hs⟩
  refine ⟨i, le_antisymm ((hJ i).1 hi) ?_⟩
  intro p hp
  obtain ⟨j, hpj, hj⟩ := single_cover hs hp (ht hp)
  obtain ⟨k, hik, hjk, hk⟩ := merge_cover ((hJ i).1 hi) hj
  have hki : U k ≤ U i := by
    by_contra hki
    have hlt : U i < U k := lt_of_le_not_ge hik hki
    exact (Nat.not_lt_of_ge (hmax k ((hJ k).2 hk))) (Set.ncard_lt_ncard (show (U i : Set Perm8) ⊂ U k from hlt))
  exact hki (hjk hpj)

/-- The concrete eight-point permutation group generated by
`(3 8 7 6 5 4)` and `(1 2 6)(3 4 8)`, using point labels from one to eight. -/
private abbrev CounterGroup := U groundIndex

private def K (i : Index) : Subgroup CounterGroup :=
  (U i).comap (U groundIndex).subtype

private theorem K_top : K groundIndex = ⊤ := by
  ext g
  exact iff_true_intro g.property

private theorem K_le_iff (i j : Index) : K i ≤ K j ↔ U i ≤ U j := by
  constructor
  · intro h p hp
    exact h (show (⟨p, U_le_ground i hp⟩ : CounterGroup) ∈ K i from hp)
  · intro h _ hp
    exact h hp

private theorem classified (L : Subgroup CounterGroup) (hl : K 0 ≤ L) :
    ∃ i : Index, K i = L := by
  let S := L.map (U groundIndex).subtype
  have hbase : U 0 ≤ S := by
    intro p hp
    exact ⟨⟨p, U_le_ground 0 hp⟩, hl hp, rfl⟩
  have hground : S ≤ U groundIndex := by
    rintro _ ⟨g, _, rfl⟩
    exact g.property
  obtain ⟨i, hi⟩ := classify_U S hbase hground
  refine ⟨i, ?_⟩
  simp only [K, hi, S]
  exact Subgroup.comap_map_eq_self_of_injective (U groundIndex).subtype_injective L

private theorem K_base (i : Index) : K 0 ≤ K i := (K_le_iff _ _).2 (base_le i)

private def orderCheck (i j : Index) : Bool :=
  !included i j || decide (i.val < j.val ∨ i = j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem order_checked (i j : Index) : orderCheck i j = true := by
  apply all_fin (orderCheck i) _ j
  fin_cases i <;> decide +kernel

private theorem K_index_le {i j : Index} (h : K i ≤ K j) : i.val ≤ j.val := by
  have hi := (included_iff i j).2 ((K_le_iff i j).1 h)
  have hj : i.val < j.val ∨ i = j := by
    simpa only [orderCheck, hi, Bool.not_true, Bool.false_or, decide_eq_true_eq] using order_checked i j
  exact hj.elim Nat.le_of_lt (fun h => h ▸ le_rfl)

private theorem K_injective : Function.Injective K := by
  intro i j h
  exact Fin.ext (le_antisymm (K_index_le h.le) (K_index_le h.ge))

private def orbitSize (i : Index) : ℕ := max 1 (subgroupData i).orbitCount

private def orbitLabel (i : Index) (x : Point) : Fin (orbitSize i) :=
  ⟨((subgroupData i).orbitLabels[x.val]?.getD 0) % orbitSize i,
    Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩

private def orbitRep (i : Index) (j : Fin (orbitSize i)) : Point :=
  ((List.finRange 8).find? fun x => orbitLabel i x == j).getD 0

private def orbitWitness (i : Index) (x : Point) : Key :=
  key ((subgroupData i).orbitWitnesses[x.val]?.getD 0)

private def orbitCheck (i : Index) : Bool :=
  (List.finRange (orbitSize i)).all (fun j => orbitLabel i (orbitRep i j) == j) &&
  (generators i).all (fun a =>
    (List.finRange 8).all (fun x => orbitLabel i (point a x) == orbitLabel i x)) &&
  (List.finRange 8).all (fun x =>
    let k := orbitWitness i x
    marked i k && (point (row k) (orbitRep i (orbitLabel i x)) == x))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem orbits_checked (i : Index) : orbitCheck i = true := by
  fin_cases i <;> decide +kernel

private theorem orbits_spec (i : Index) :
    (∀ j, orbitLabel i (orbitRep i j) = j) ∧
    (∀ a ∈ generators i, ∀ x, orbitLabel i (point a x) = orbitLabel i x) ∧
    (∀ x, marked i (orbitWitness i x) = true ∧
      point (row (orbitWitness i x)) (orbitRep i (orbitLabel i x)) = x) := by
  simpa only [orbitCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies, and_assoc] using orbits_checked i

private theorem orbit_preserved (i : Index) (p : Perm8) (hp : p ∈ U i) (x : Point) :
    orbitLabel i (p x) = orbitLabel i x := by
  revert x
  change p ∈ (U i).toSubmonoid at hp
  rw [U, Subgroup.closure_toSubmonoid_of_finite] at hp
  induction hp using Submonoid.closure_induction_left with
  | one => intro x; rfl
  | mul_left g hg q _ hq =>
    obtain ⟨a, ha, rfl⟩ := hg
    intro x
    change orbitLabel i (perm a (q x)) = orbitLabel i x
    have he := point_code (⇑(perm a) : Point → Point) (q x)
    rw [gens_checked i a ha] at he
    rw [← he, (orbits_spec i).2.1 a ha, hq]

private theorem orbit_connected (i : Index) (x : Point) :
    ∃ p ∈ U i, p (orbitRep i (orbitLabel i x)) = x := by
  obtain ⟨hm, he⟩ := (orbits_spec i).2.2 x
  obtain ⟨p, hp, hc⟩ := row_member i (orbitWitness i x) hm
  rw [← hc, point_code] at he
  exact ⟨p, hp, he⟩

private def pointRep : Representation ℂ CounterGroup (Point → ℂ) where
  toFun g :=
    { toFun := fun f x => f (((g : Perm8)⁻¹) x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext x
    change f (((((g : Perm8) * (h : Perm8))⁻¹) x)) =
      f (((h : Perm8)⁻¹) (((g : Perm8)⁻¹) x))
    rw [mul_inv_rev]
    rfl

/-- The fixed functions on the point set are precisely the functions on its orbits. -/
private noncomputable def orbitLinearEquiv (i : Index) :
    (Fin (orbitSize i) → ℂ) ≃ₗ[ℂ] Representation.invariants (pointRep.comp (K i).subtype) where
  toFun f := ⟨fun x => f (orbitLabel i x), fun g => funext (fun x => by
    change f (orbitLabel i ((g.1.1⁻¹ : Perm8) x)) = f (orbitLabel i x)
    rw [orbit_preserved i _ ((U i).inv_mem (show g.1.1 ∈ U i from g.2))])⟩
  invFun v j := v.1 (orbitRep i j)
  left_inv f := funext (fun j => congrArg f ((orbits_spec i).1 j))
  right_inv v := Subtype.ext (funext (fun x => by
    obtain ⟨p, hp, hx⟩ := orbit_connected i x
    let g : K i := ⟨⟨p, U_le_ground i hp⟩, hp⟩
    have hv := congrFun (v.2 g) x
    change v.1 (p⁻¹ x) = v.1 x at hv
    change v.1 (orbitRep i (orbitLabel i x)) = v.1 x
    calc
      v.1 (orbitRep i (orbitLabel i x)) =
          v.1 (p.symm (p (orbitRep i (orbitLabel i x)))) :=
        congrArg v.1 (p.symm_apply_apply _).symm
      _ = v.1 x := by rw [hx]; exact hv))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem point_fixed_dim (i : Index) : fixedDim pointRep (K i) = orbitSize i := by
  unfold fixedDim
  rw [← (orbitLinearEquiv i).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private def permutationSign : Perm8 →* ℤˣ :=
  MonoidHom.mk' Equiv.Perm.signAux Equiv.Perm.signAux_mul

private noncomputable def complexSign : Perm8 →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp permutationSign)

private noncomputable def signRep : Representation ℂ CounterGroup ℂ where
  toFun g := LinearMap.lsmul ℂ ℂ (complexSign g.1)
  map_one' := by
    apply LinearMap.ext
    intro x
    change complexSign (1 : Perm8) * x = x
    rw [map_one, one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change complexSign (g.1 * h.1) * x = complexSign g.1 * (complexSign h.1 * x)
    rw [map_mul, mul_assoc]

private noncomputable def signCheck (i : Index) : Bool :=
  if (subgroupData i).isEven then
    (generators i).all (fun a => decide (permutationSign (perm a) = 1))
  else
    (generators i).any (fun a => decide (permutationSign (perm a) = -1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem signs_checked (i : Index) : signCheck i = true := by
  fin_cases i <;> decide +kernel

private def signDim (i : Index) : ℕ := if (subgroupData i).isEven then 1 else 0

private theorem sign_fixed_dim (i : Index) : fixedDim signRep (K i) = signDim i := by
  unfold fixedDim signDim
  by_cases he : (subgroupData i).isEven = true
  · have hs : ∀ a ∈ generators i, permutationSign (perm a) = 1 := by
      simpa only [signCheck, he, if_true, List.all_eq_true, decide_eq_true_eq]
        using signs_checked i
    have hk : U i ≤ permutationSign.ker := by
      rw [U, Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      exact MonoidHom.mem_ker.2 (hs a ha)
    have htop : Representation.invariants (signRep.comp (K i).subtype) = ⊤ := by
      apply top_unique
      intro v _
      intro g
      have h := MonoidHom.mem_ker.1 (hk (show g.1.1 ∈ U i from g.2))
      change complexSign g.1.1 * v = v
      simp [complexSign, h]
    rw [if_pos he, htop, finrank_top, Module.finrank_self]
  · obtain ⟨a, ha, hodd⟩ : ∃ a ∈ generators i, permutationSign (perm a) = -1 := by
      have h := signs_checked i
      rw [signCheck, if_neg he] at h
      simpa only [List.any_eq_true, decide_eq_true_eq] using h
    have hp : perm a ∈ U i := Subgroup.subset_closure ⟨a, ha, rfl⟩
    let g : K i := ⟨⟨perm a, U_le_ground i hp⟩, hp⟩
    have hbot : Representation.invariants (signRep.comp (K i).subtype) = ⊥ := by
      apply bot_unique
      intro v hv
      have hh := hv g
      change complexSign (perm a) * v = v at hh
      have hc : complexSign (perm a) = -1 := by simp [complexSign, hodd]
      rw [hc, neg_one_mul] at hh
      exact (Submodule.mem_bot ℂ).2 (by linear_combination -(1 / 2 : ℂ) * hh)
    rw [if_neg he, hbot, finrank_bot]

private theorem sum_overgroups {M : Type*} [AddCommMonoid M]
    (i : Index) (f : Subgroup CounterGroup → M) :
    let : Fintype (Subgroup CounterGroup) := Fintype.ofFinite _
    open Classical in
    (∑ L ∈ Finset.univ.filter (fun L => K i ≤ L), f L) =
      ∑ j ∈ Finset.univ.filter (fun j => K i ≤ K j), f (K j) := by
  classical
  intro
  symm
  refine Finset.sum_bij (fun j _ => K j) ?_ ?_ ?_ ?_
  · intro j hj
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
  · intro j _ j' _ he
    exact K_injective he
  · intro L hL
    have h : K i ≤ L := (Finset.mem_filter.mp hL).2
    obtain ⟨j, rfl⟩ := classified L ((K_base i).trans h)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · intros
    rfl

private theorem moebius_sum (i : Index) :
    open Classical in
    (∑ j ∈ Finset.univ.filter (fun j : Index => K i ≤ K j), mob (K j) ⊤) =
      if i = groundIndex then 1 else 0 := by
  classical
  let : Fintype (Subgroup CounterGroup) := Fintype.ofFinite _
  let : LocallyFiniteOrder (Subgroup CounterGroup) := Fintype.toLocallyFiniteOrder
  rw [← sum_overgroups i (fun L => mob L ⊤)]
  have he : (Finset.univ.filter (fun L : Subgroup CounterGroup => K i ≤ L)) =
      Finset.Icc (K i) ⊤ := by
    ext L
    simp
  rw [he]
  change (∑ L ∈ Finset.Icc (K i) ⊤, IncidenceAlgebra.mu ℤ L ⊤) = _
  rw [IncidenceAlgebra.sum_Icc_mu_left]
  rw [← K_top, K_injective.eq_iff]
  split_ifs <;> rfl

private def weight (i : Index) : ℤ := (subgroupData i).moebius

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem weight_checked (i : Index) :
    (∑ j : Index, if included i j then weight j else 0) =
      if i = groundIndex then 1 else 0 := by
  fin_cases i <;> decide +kernel

private theorem weight_sum (i : Index) :
    open Classical in
    (∑ j ∈ Finset.univ.filter (fun j : Index => K i ≤ K j), weight j) =
      if i = groundIndex then 1 else 0 := by
  classical
  rw [← weight_checked, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have he : included i j = true ↔ K i ≤ K j :=
    (included_iff i j).trans (K_le_iff i j).symm
  by_cases h : K i ≤ K j
  · simp [h, he.mpr h]
  · simp [h, mt he.mp h]

/-- The upper-interval sum rule determines the Möbius values by descending induction. -/
private theorem weight_eq_mob (i : Index) : weight i = mob (K i) ⊤ := by
  classical
  suffices ∀ n : ℕ, ∀ i : Index, 36 - i.val = n → weight i = mob (K i) ⊤ by exact this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    let T := Finset.univ.filter (fun j : Index => K i ≤ K j)
    have hTi : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have he : ∑ j ∈ T.erase i, weight j = ∑ j ∈ T.erase i, mob (K j) ⊤ := by
      apply Finset.sum_congr rfl
      intro j hj
      have h' := Finset.mem_erase.mp hj
      have hle := K_index_le (Finset.mem_filter.mp h'.2).2
      have hne : j.val ≠ i.val := fun h => h'.1 (Fin.ext h)
      have hbound := j.isLt
      exact ih _ (by omega) j rfl
    have hw := (Finset.sum_erase_add T weight hTi).trans (weight_sum i)
    have hm := (Finset.sum_erase_add T (fun j => mob (K j) ⊤) hTi).trans (moebius_sum i)
    rw [he] at hw
    omega

private theorem chi_table {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ CounterGroup V) :
    chiRep ρ (K 0) = -∑ i : Index, weight i * (fixedDim ρ (K i) : ℤ) := by
  classical
  let : Fintype (Subgroup CounterGroup) := Fintype.ofFinite _
  unfold chiRep
  change -(∑ L ∈ Finset.univ.filter (fun L => K 0 ≤ L), mob L ⊤ * (fixedDim ρ L : ℤ)) = _
  rw [sum_overgroups 0 (fun L => mob L ⊤ * (fixedDim ρ L : ℤ))]
  rw [Finset.filter_true_of_mem (fun j _ => K_base j)]
  simp only [← weight_eq_mob]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem point_chi : chiRep pointRep (K 0) = 4 := by
  rw [chi_table]
  simp only [point_fixed_dim]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem sign_chi : chiRep signRep (K 0) = -4 := by
  rw [chi_table]
  simp only [sign_fixed_dim]
  decide +kernel

end OMA_mo_280126

open OMA_mo_280126

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280126.main) := by
  intro h
  obtain ⟨⟨V, addV, modV, finiteV, ρ, hirr, hne⟩, hs⟩ := h CounterGroup (K 0)
  let : AddCommGroup V := addV
  let : Module ℂ V := modV
  let : FiniteDimensional ℂ V := finiteV
  have hsign (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ CounterGroup W) (hσ : σ.IsIrreducible) :
      0 ≤ OMA.S_mo_280126.chiRep ρ (K 0) * OMA.S_mo_280126.chiRep σ (K 0) :=
    hs V ρ hirr W σ hσ
  have hp := chi_nonneg_of_irreducible (K 0) _ hsign pointRep
  have hn := chi_nonneg_of_irreducible (K 0) _ hsign signRep
  rw [point_chi] at hp
  rw [sign_chi] at hn
  omega


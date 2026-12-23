import OMAStatements.S_mo_67402
import Mathlib

/-! mo-67402. Construction: a closed subgroup of a product of dihedral 2-groups. -/

namespace OMA.P_mo_67402

open DihedralGroup

/-- Level `k` (from 0) uses the dihedral group of order `2 * 2^(k+1)`. -/
abbrev D (k : ℕ) := DihedralGroup (2 ^ (k + 1))

instance (n : ℕ) : TopologicalSpace (DihedralGroup n) := ⊥
instance (n : ℕ) : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩

abbrev L (k : ℕ) := D k × D k × D k

abbrev P := ∀ k : ℕ, L k

/-! ## Parity and reflection homomorphisms -/

/-- Reduction mod 2. -/
def c2 (k : ℕ) : ZMod (2 ^ (k + 1)) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)

lemma oa11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := rfl

@[simp] lemma c2_two (k : ℕ) : c2 k 2 = 0 := by rw [map_ofNat]; rfl

/-- Parity of the index: `r i ↦ i mod 2`, `sr i ↦ i mod 2`. -/
def par (k : ℕ) : D k →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r i => Multiplicative.ofAdd (c2 k i)
    | sr i => Multiplicative.ofAdd (c2 k i)
  map_one' := by show Multiplicative.ofAdd (c2 k 0) = 1; simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
    · simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd, map_add, map_sub]
      try (generalize c2 k i = a; generalize c2 k j = b; revert a b; decide)

/-- Reflection indicator: `r i ↦ 0`, `sr i ↦ 1`. -/
def refl (k : ℕ) : D k →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> first | rfl | exact oa11.symm

@[simp] lemma par_r (k : ℕ) (i : ZMod (2 ^ (k + 1))) :
    par k (r i) = Multiplicative.ofAdd (c2 k i) := rfl
@[simp] lemma par_sr (k : ℕ) (i : ZMod (2 ^ (k + 1))) :
    par k (sr i) = Multiplicative.ofAdd (c2 k i) := rfl
@[simp] lemma refl_r (k : ℕ) (i : ZMod (2 ^ (k + 1))) : refl k (r i) = 1 := rfl
@[simp] lemma refl_sr (k : ℕ) (i : ZMod (2 ^ (k + 1))) :
    refl k (sr i) = Multiplicative.ofAdd 1 := rfl

lemma oa2 : Multiplicative.ofAdd (2 : ZMod 2) = 1 := rfl

/-! ## Invariant subgroup -/

/-- The level-`k` condition on the pair (level 0, level k). -/
def cond (k : ℕ) (q : L 0 × L k) : Prop :=
  par k q.2.1 = par 0 q.1.1 ∧ par k q.2.2.1 = par 0 q.1.1 ∧
    par k q.2.2.2 = par 0 q.1.1 ∧ refl k q.2.1 * refl k q.2.2.1 * refl k q.2.2.2 = 1

/-- The invariant subgroup: at each level all coordinates have the parity of the level-0 first
coordinate, and the number of reflections is even. -/
def Inv : Subgroup P where
  carrier := {x | ∀ k, cond k (x 0, x k)}
  one_mem' k := by simp [cond]
  mul_mem' {x y} hx hy k := by
    obtain ⟨h1, h2, h3, h4⟩ := hx k
    obtain ⟨h1', h2', h3', h4'⟩ := hy k
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul] at *; rw [h1, h1']
    · simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul] at *; rw [h2, h2']
    · simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul] at *; rw [h3, h3']
    · simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul] at *
      have := congrArg₂ (· * ·) h4 h4'
      simp only [one_mul] at this
      rw [← this]; ac_rfl
  inv_mem' {x} hx k := by
    obtain ⟨h1, h2, h3, h4⟩ := hx k
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.inv_apply, Prod.fst_inv, Prod.snd_inv, map_inv] at *; rw [h1]
    · simp only [Pi.inv_apply, Prod.fst_inv, Prod.snd_inv, map_inv] at *; rw [h2]
    · simp only [Pi.inv_apply, Prod.fst_inv, Prod.snd_inv, map_inv] at *; rw [h3]
    · simp only [Pi.inv_apply, Prod.fst_inv, Prod.snd_inv, map_inv] at *
      rw [← mul_inv, ← mul_inv, h4, inv_one]

lemma isClosed_Inv : IsClosed (Inv : Set P) := by
  have : (Inv : Set P) = ⋂ k, (fun x : P => (x 0, x k)) ⁻¹' {q | cond k q} := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun k => (isClosed_discrete _).preimage (by fun_prop)

lemma mem_Inv {x : P} (hx : x ∈ Inv) (k : ℕ) : cond k (x 0, x k) := hx k

/-! ## Generators -/

def g : P := fun _ => (r 1, r 1, r 1)
def A : P := fun _ => (sr 0, sr 0, 1)
def B : P := fun _ => (1, sr 2, sr 0)
def C : P := fun _ => (sr 2, 1, sr 2)

lemma A_sq : A ^ 2 = 1 := by
  funext k; simp [A, pow_two, sr_mul_sr, Prod.ext_iff]
lemma B_sq : B ^ 2 = 1 := by
  funext k; simp [B, pow_two, sr_mul_sr, Prod.ext_iff]
lemma C_sq : C ^ 2 = 1 := by
  funext k; simp [C, pow_two, sr_mul_sr, Prod.ext_iff]
lemma ABC : A * B * C = g ^ 2 := by
  funext k; simp [A, B, C, g, pow_two, sr_mul_sr, r_mul_r, Prod.ext_iff, one_add_one_eq_two]

def gens : Set P := {g, A, B, C}

lemma gens_le_Inv : gens ⊆ (Inv : Set P) := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl <;> intro k <;>
    (simp [cond, g, A, B, C, oa11, oa2]; try (rw [c2_two]; rfl))

def K : Subgroup P := Subgroup.closure gens
def H : Subgroup P := K.topologicalClosure

lemma H_le_Inv : H ≤ Inv :=
  Subgroup.topologicalClosure_minimal K ((Subgroup.closure_le _).mpr gens_le_Inv) isClosed_Inv

/-! ## Key lemma: torsion in `Inv` has even parity -/

lemma odd_r_dvd {k : ℕ} {j : ZMod (2 ^ (k + 1))} (hj : c2 k j = 1) {n : ℕ}
    (hn : (r j : D k) ^ n = 1) : 2 ^ (k + 1) ∣ n := by
  have h := orderOf_dvd_of_pow_eq_one hn
  rw [orderOf_r] at h
  have hv : ((j.val : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
    rw [Nat.cast_one, ← hj, c2, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hodd : Odd j.val := by
    rw [ZMod.natCast_eq_natCast_iff'] at hv
    exact Nat.odd_iff.mpr hv
  have hcop : Nat.Coprime (2 ^ (k + 1)) j.val :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  rwa [hcop.gcd_eq_one, Nat.div_one] at h

lemma refl_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide

lemma torsion_even {x : P} (hx : x ∈ Inv) {n : ℕ} (hn : 0 < n) (hxn : x ^ n = 1) :
    par 0 (x 0).1 = 1 := by
  by_contra hp
  have hp' : par 0 (x 0).1 = Multiplicative.ofAdd 1 := by
    generalize par 0 (x 0).1 = a at hp ⊢; revert a; decide
  obtain ⟨h1, h2, h3, h4⟩ := mem_Inv hx n
  dsimp only at h1 h2 h3 h4
  have hxk : (x n) ^ n = 1 := by rw [← Pi.pow_apply, hxn]; rfl
  have hk : ∀ y : D n, y ^ n = 1 → par n y = Multiplicative.ofAdd 1 → ∃ j, y = sr j := by
    intro y hy hpy
    rcases y with j | j
    · exfalso
      have hj : c2 n j = 1 := Multiplicative.ofAdd.injective hpy
      have hd := Nat.le_of_dvd hn (odd_r_dvd hj hy)
      have h1 := n.lt_two_pow_self
      have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ n)
      omega
    · exact ⟨j, rfl⟩
  obtain ⟨a, ha⟩ := hk _ (by simpa using congrArg Prod.fst hxk) (h1.trans hp')
  obtain ⟨b, hb⟩ := hk _ (by simpa using congrArg (fun q => q.2.1) hxk) (h2.trans hp')
  obtain ⟨c, hc⟩ := hk _ (by simpa using congrArg (fun q => q.2.2) hxk) (h3.trans hp')
  rw [ha, hb, hc, refl_sr, refl_sr, refl_sr, oa11, one_mul] at h4
  exact refl_ne h4

/-! ## The profinite group -/

instance : CompactSpace H :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure K).isCompact

def G : ProfiniteGrp.{0} := ProfiniteGrp.of H

/-! ## Leaves on `H` -/

lemma card_L (i : ℕ) : Nat.card (L i) = 2 ^ (3 * (i + 2)) := by
  simp only [L, D, Nat.card_prod, DihedralGroup.nat_card]; ring

lemma proP (N : Subgroup H) (_hN : N.Normal) (ho : IsOpen (N : Set H)) :
    ∃ k : ℕ, N.index = 2 ^ k := by
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : P) ∈ U := by
    have : (1 : H) ∈ (N : Set H) := N.one_mem
    rw [← hUN] at this; exact this
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU 1 h1
  let f : H →* (∀ i : I, L i) :=
    (Pi.monoidHom fun i : I => Pi.evalMonoidHom L (i : ℕ)).comp H.subtype
  have hker : f.ker ≤ N := by
    intro x hx
    have hx' : ∀ i ∈ I, (x : P) i = 1 := fun i hi => congrFun hx ⟨i, hi⟩
    have hxU : (x : P) ∈ U := hsub (fun i hi => by rw [hx' i hi]; exact (hu i hi).2)
    rw [← SetLike.mem_coe, ← hUN]; exact hxU
  have hdvd : N.index ∣ f.ker.index := Subgroup.index_dvd_of_le hker
  rw [Subgroup.index_ker] at hdvd
  have hcard : Nat.card (∀ i : I, L i) = 2 ^ (∑ i : I, 3 * ((i : ℕ) + 2)) := by
    rw [Nat.card_pi]; simp_rw [card_L]; rw [Finset.prod_pow_eq_pow_sum]
  have h2 : Nat.card f.range ∣ 2 ^ (∑ i : I, 3 * ((i : ℕ) + 2)) :=
    hcard ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hdvd.trans h2)
  exact ⟨k, hk⟩

lemma g_mem : g ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))
lemma A_mem : A ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))
lemma B_mem : B ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))
lemma C_mem : C ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))

lemma topFG : ∃ S : Finset H, (Subgroup.closure (S : Set H)).topologicalClosure = ⊤ := by
  classical
  let S : Finset H := {⟨g, g_mem⟩, ⟨A, A_mem⟩, ⟨B, B_mem⟩, ⟨C, C_mem⟩}
  refine ⟨S, ?_⟩
  have himg : Subtype.val '' ((Subgroup.closure (S : Set H) : Subgroup H) : Set H) = (K : Set P) := by
    have := MonoidHom.map_closure H.subtype (S : Set H)
    show ((Subgroup.closure (S : Set H)).map H.subtype : Set P) =
      ((Subgroup.closure gens : Subgroup P) : Set P)
    rw [this]
    congr 2
    ext x; simp [S, gens, eq_comm]
  rw [eq_top_iff]
  intro x _
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  erw [himg]
  rw [← Subgroup.topologicalClosure_coe]
  exact x.2

/-- Level-0 first-coordinate parity. -/
def φ0 : P →* Multiplicative (ZMod 2) :=
  (par 0).comp ((MonoidHom.fst _ _).comp (Pi.evalMonoidHom L 0))

lemma isClosed_ker_φ0 : IsClosed (φ0.ker : Set P) := by
  have : (φ0.ker : Set P) = (fun x : P => x 0) ⁻¹' {y | par 0 y.1 = 1} := rfl
  rw [this]
  exact (isClosed_discrete _).preimage (continuous_apply 0)

/-- Even part of `H`. -/
def E : Subgroup H := φ0.ker.comap H.subtype

lemma isClosed_E : IsClosed (E : Set H) :=
  isClosed_ker_φ0.preimage continuous_subtype_val

lemma closure_T_le_E : (Subgroup.closure {x : H | IsOfFinOrder x}).topologicalClosure ≤ E := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_) isClosed_E
  intro x hx
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hxn' : (x : P) ^ n = 1 := by simpa using congrArg Subtype.val hxn
  exact torsion_even (H_le_Inv x.2) hn hxn'

lemma not_mem : (⟨g, g_mem⟩ : H) ∉
    (Subgroup.closure {x : H | IsOfFinOrder x}).topologicalClosure := by
  intro hmem
  have h := closure_T_le_E hmem
  change par 0 (r 1) = 1 at h
  rw [par_r, map_one] at h
  exact refl_ne h

lemma fin_of_sq {x : H} (hx : x ^ 2 = 1) : x ∈ Subgroup.closure {x : H | IsOfFinOrder x} :=
  Subgroup.subset_closure (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hx⟩)

lemma sq_mem : (⟨g, g_mem⟩ : H) ^ 2 ∈
    (Subgroup.closure {x : H | IsOfFinOrder x}).topologicalClosure := by
  have e : (⟨g, g_mem⟩ : H) ^ 2 = ⟨A, A_mem⟩ * ⟨B, B_mem⟩ * ⟨C, C_mem⟩ :=
    Subtype.ext ABC.symm
  rw [e]
  refine Subgroup.le_topologicalClosure _ (mul_mem (mul_mem ?_ ?_) ?_)
  · exact fin_of_sq (Subtype.ext A_sq)
  · exact fin_of_sq (Subtype.ext B_sq)
  · exact fin_of_sq (Subtype.ext C_sq)

theorem main : ∃ (p : ℕ) (G : ProfiniteGrp.{0}), p.Prime ∧
    (∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = p ^ k) ∧
    (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
    ∃ g : G, g ∉ (Subgroup.closure {x : G | IsOfFinOrder x}).topologicalClosure ∧
      ∃ n : ℕ, 0 < n ∧ g ^ n ∈ (Subgroup.closure {x : G | IsOfFinOrder x}).topologicalClosure :=
  ⟨2, G, Nat.prime_two, proP, topFG, ⟨g, g_mem⟩, not_mem, 2, two_pos, sq_mem⟩

end OMA.P_mo_67402

theorem OMA.solution : type_of% @OMA.S_mo_67402.main :=
  OMA.P_mo_67402.main

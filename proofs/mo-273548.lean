import OMAStatements.S_mo_273548

-- Adapted from the Apache-2.0 open batch PR #192731 by xor2k.
open OMA.S_mo_273548
open CategoryTheory
open scoped TensorProduct

namespace OMA273548

universe u v
variable {R : Type u} [Ring R]

def next {M : Type*} [AddCommGroup M] [Module R M] (a b c d : R)
    (S : AddSubgroup M) : AddSubgroup M where
  carrier := {x | ∃ y z, a • x = b • y ∧ c • y = d • z ∧ z ∈ S}
  zero_mem' := ⟨0, 0, by simp, by simp, S.zero_mem⟩
  add_mem' := by
    rintro x x' ⟨y,z,h,g,hz⟩ ⟨y',z',h',g',hz'⟩
    exact ⟨y+y', z+z', by simpa only [smul_add, h, h'], by simpa only [smul_add,g,g'],
      S.add_mem hz hz'⟩
  neg_mem' := by
    rintro x ⟨y,z,h,g,hz⟩
    exact ⟨-y, -z, by simpa only [smul_neg,h], by simpa only [smul_neg,g], S.neg_mem hz⟩

def chain {M : Type*} [AddCommGroup M] [Module R M] (a b c d : R) :
    ℕ → AddSubgroup M
  | 0 => ⊤
  | n+1 => next a b c d (chain a b c d n)

lemma commute_smul {K M : Type*} [Field K] [Algebra K R]
    [AddCommGroup M] [Module R M] (k : K) (r : R) (t : M) :
    r • (algebraMap K R k • t) = algebraMap K R k • (r • t) := by
  rw [smul_smul, smul_smul, Algebra.commutes]

lemma chain_smul {K M : Type*} [Field K] [Algebra K R]
    [AddCommGroup M] [Module R M] (a b c d : R) (n : ℕ) {x : M}
    (hx : x ∈ chain a b c d n) (k : K) :
    algebraMap K R k • x ∈ chain a b c d n := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,z,h,g,hz⟩ := hx
    refine ⟨algebraMap K R k • y, algebraMap K R k • z, ?_, ?_, ih hz⟩
    · change a • (algebraMap K R k • x) = b • (algebraMap K R k • y)
      rw [commute_smul, commute_smul, h]
    · change c • (algebraMap K R k • y) = d • (algebraMap K R k • z)
      rw [commute_smul, commute_smul, g]

lemma chain_step {M : Type*} [AddCommGroup M] [Module R M] (a b c d : R) (n : ℕ) :
    (chain a b c d (n+1) : AddSubgroup M) ≤ chain a b c d n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rintro x ⟨y,z,h,g,hz⟩
    exact ⟨y,z,h,g,ih hz⟩

lemma chain_map {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a b c d : R)
    (n : ℕ) {x : M} (hx : x ∈ chain a b c d n) :
    f x ∈ chain a b c d n := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,z,h,g,hz⟩ := hx
    exact ⟨f y, f z, by simpa using congrArg f h, by simpa using congrArg f g, ih hz⟩

lemma chain_later {M : Type*} [AddCommGroup M] [Module R M] (a b c d : R)
    (n k : ℕ) (h : (chain a b c d n : AddSubgroup M) = chain a b c d (n+1)) :
    (chain a b c d (n+k) : AddSubgroup M) = chain a b c d (n+k+1) := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg (next a b c d) ih

lemma chain_prod {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (a b c d : R) (n : ℕ) (x : M × N) :
    x ∈ chain a b c d n ↔ x.1 ∈ chain a b c d n ∧ x.2 ∈ chain a b c d n := by
  constructor
  · intro hx
    exact ⟨chain_map (LinearMap.fst R M N) a b c d n hx,
      chain_map (LinearMap.snd R M N) a b c d n hx⟩
  · induction n generalizing x with
    | zero => intro; trivial
    | succ n ih =>
      rintro ⟨⟨y,z,h,g,hz⟩, ⟨y',z',h',g',hz'⟩⟩
      exact ⟨(y,y'), (z,z'), Prod.ext h h', Prod.ext g g', ih _ ⟨hz,hz'⟩⟩

lemma stable_equiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (a b c d : R) (n : ℕ)
    (h : (chain a b c d n : AddSubgroup N) = chain a b c d (n+1)) :
    (chain a b c d n : AddSubgroup M) = chain a b c d (n+1) := by
  apply le_antisymm _ (chain_step a b c d n)
  intro x hx
  have he := chain_map e.toLinearMap a b c d n hx
  change e x ∈ chain a b c d n at he
  rw [h] at he
  simpa using chain_map e.symm.toLinearMap a b c d (n+1) he

end OMA273548

namespace OMA273548

universe u v
variable {R : Type u} [Ring R]
variable (K : Type v) [Field K] [Algebra K R] [FiniteDimensional K R]

lemma stable_exists (K : Type v) [Field K] [Algebra K R] [FiniteDimensional K R] (M : ModuleCat.{u} R) [Module.Finite R M] (a b c d : R) :
    ∃ n, (chain a b c d n : AddSubgroup M) = chain a b c d (n+1) := by
  letI : Module K M := Module.compHom M (algebraMap K R)
  letI : IsScalarTower K R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module.Finite K M := Module.Finite.trans R M
  let S (n : ℕ) : Submodule K M :=
    { chain a b c d n with smul_mem' := fun k _ hx => chain_smul a b c d n hx k }
  let f : ℕ →o (Submodule K M)ᵒᵈ :=
    ⟨S, monotone_nat_of_le_succ (fun n => chain_step a b c d n)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  exact ⟨n, congrArg Submodule.toAddSubgroup (hn (n+1) (by omega))⟩

def isoLinear {X Y : ModuleCat.{u} R} (e : X ≅ Y) : X ≃ₗ[R] Y :=
  { e.hom.hom with
    invFun := e.inv.hom
    left_inv := fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x
    right_inv := fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) x }

lemma rank_split {M X Y : ModuleCat.{u} R} (e : M ≅ X ⊞ Y) [Module.Finite R M]
    (hx : ¬ Limits.IsZero X) (hy : ¬ Limits.IsZero Y) :
    let rank (V : ModuleCat.{u} R) :=
      letI : Module K V := Module.compHom V (algebraMap K R)
      Module.finrank K V
    Module.Finite R X ∧ Module.Finite R Y ∧ rank X < rank M ∧ rank Y < rank M := by
  dsimp only
  let f := isoLinear (e ≪≫ ModuleCat.biprodIsoProd X Y)
  letI : Module.Finite R X :=
    Module.Finite.of_surjective ((LinearMap.fst R X Y).comp f.toLinearMap)
      (fun x => ⟨f.symm (x, 0), by simp⟩)
  letI : Module.Finite R Y :=
    Module.Finite.of_surjective ((LinearMap.snd R X Y).comp f.toLinearMap)
      (fun y => ⟨f.symm (0, y), by simp⟩)
  letI : Module K M := Module.compHom M (algebraMap K R)
  letI : Module K X := Module.compHom X (algebraMap K R)
  letI : Module K Y := Module.compHom Y (algebraMap K R)
  letI : IsScalarTower K R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower K R Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : FiniteDimensional K X := Module.Finite.trans R X
  letI : FiniteDimensional K Y := Module.Finite.trans R Y
  have E : Module.finrank K M = Module.finrank K (X × Y) :=
    (f.restrictScalars K).finrank_eq
  rw [Module.finrank_prod] at E
  letI : Nontrivial X := not_subsingleton_iff_nontrivial.mp (mt ModuleCat.isZero_iff_subsingleton.mpr hx)
  letI : Nontrivial Y := not_subsingleton_iff_nontrivial.mp (mt ModuleCat.isZero_iff_subsingleton.mpr hy)
  have ex : 0 < Module.finrank K X := Module.finrank_pos
  have ey : 0 < Module.finrank K Y := Module.finrank_pos
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  all_goals omega

lemma finite_bound (K : Type v) [Field K] [Algebra K R] [FiniteDimensional K R] (H : HasFiniteRepresentationType R) (a b c d : R) :
    ∃ N, ∀ M : ModuleCat.{u} R, Module.Finite R M →
      (chain a b c d N : AddSubgroup M) = chain a b c d (N+1) := by
  classical
  obtain ⟨n, F, hF, hAll⟩ := H
  have h (i : Fin n) : ∃ k, (chain a b c d k : AddSubgroup (F i)) = chain a b c d (k+1) :=
    haveI := (hF i).1
    stable_exists K (F i) a b c d
  choose k hk using h
  let N := Finset.univ.sup k
  let rankM (V : ModuleCat.{u} R) :=
    letI : Module K V := Module.compHom V (algebraMap K R)
    Module.finrank K V
  refine ⟨N, ?_⟩
  intro M
  generalize he : rankM M = m
  induction m using Nat.strong_induction_on generalizing M with
  | h m ih =>
    intro hM
    by_cases hz : Limits.IsZero M
    · haveI := ModuleCat.isZero_iff_subsingleton.mp hz
      ext x
      rw [Subsingleton.elim x 0]
      simp
    by_cases hI : Indecomposable M
    · obtain ⟨i, ⟨e⟩⟩ := hAll M hM hI
      apply stable_equiv (isoLinear e)
      have hi : k i ≤ N := Finset.le_sup (f := k) (Finset.mem_univ i)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj]
      exact chain_later a b c d (k i) j (hk i)
    unfold Indecomposable at hI
    push Not at hI
    obtain ⟨X,Y,e,hX,hY⟩ := hI hz
    obtain ⟨fX,fY,rX,rY⟩ := rank_split K e hX hY
    have EX := ih (rankM X) (he ▸ rX) X rfl fX
    have EY := ih (rankM Y) (he ▸ rY) Y rfl fY
    apply stable_equiv (isoLinear (e ≪≫ ModuleCat.biprodIsoProd X Y))
    ext x
    rw [chain_prod, chain_prod, EX, EY]

end OMA273548

namespace OMA273548

lemma deep {K R : Type*} [Field K] [Ring R] [Algebra K R] [FiniteDimensional K R]
    (h : ¬ RadicalSquareZero R) :
    ∃ a b : R, a * b ≠ 0 ∧ (∀ r : R, a * r * (a * b) = 0) ∧
      (∀ r : R, (a * b) * r * b = 0) := by
  classical
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  let J := Ring.jacobson R
  have hn : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  obtain ⟨k, hk⟩ := hn
  change J ^ k = (⊥ : Ideal R) at hk
  have jone : J ^ 1 = J := by
    rw [Submodule.pow_succ]
    change (1 : Ideal R) * J = J
    rw [Ideal.one_eq_top, Ideal.top_mul]
  have hx : ∃ n : ℕ, J ^ (n + 3) = ⊥ :=
    ⟨k, le_antisymm (by simpa only [hk] using (Ideal.pow_le_pow_right (I := J) (show k ≤ k + 3 by omega))) bot_le⟩
  generalize he : Nat.find hx = m at *
  have hm : J ^ (m + 3) = ⊥ := he ▸ Nat.find_spec hx
  have hm' : J ^ (m + 2) ≠ ⊥ := by
    intro hz
    cases m with
    | zero =>
      apply h
      intro a ha b hb
      have hh := Ideal.mul_mem_mul ha hb
      change a * b ∈ J * J at hh
      rwa [show J * J = J ^ 2 by rw [show (2 : ℕ) = 1+1 by rfl, Submodule.pow_succ, jone], hz, Ideal.mem_bot] at hh
    | succ n =>
      exact Nat.find_min hx (show n < Nat.find hx by rw [he]; omega) hz
  have hab : ∃ a ∈ J ^ (m + 1), ∃ b ∈ J, a * b ≠ 0 := by
    by_contra! hh
    apply hm'
    apply le_antisymm _ bot_le
    rw [show m + 2 = (m + 1) + 1 by omega, Submodule.pow_succ, Ideal.mul_le]
    simpa only [Ideal.mem_bot] using hh
  obtain ⟨a, ha, b, hb, hab⟩ := hab
  have haJ : a ∈ J := (jone ▸ Ideal.pow_le_pow_right (I := J) (show 1 ≤ m+1 by omega)) ha
  have hp : a * b ∈ J ^ (m + 2) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Submodule.pow_succ]
    exact Ideal.mul_mem_mul ha hb
  refine ⟨a, b, hab, ?_, ?_⟩
  · intro r
    have H := Ideal.mul_mem_mul (J.mul_mem_right r haJ) hp
    have eq : J * J ^ (m+2) = J ^ (m+3) := (Ideal.IsTwoSided.pow_succ (I := J) (m+2)).symm
    rwa [eq, hm, Ideal.mem_bot] at H
  · intro r
    have H := Ideal.mul_mem_mul ((J ^ (m + 2)).mul_mem_right r hp) hb
    rwa [← Submodule.pow_succ, hm, Ideal.mem_bot] at H

end OMA273548

namespace OMA273548

variable {R : Type*} [Ring R]

def shift (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun f i := if hi : i.val + 1 < n then f ⟨i.val + 1, hi⟩ else 0
  map_add' f g := by
    funext i
    dsimp
    split <;> simp
  map_smul' r f := by
    funext i
    dsimp
    split <;> simp

def atom (n j : ℕ) (r : R) : Fin n → R :=
  fun i => if i.val = j then r else 0

lemma shift_atom (n j : ℕ) (r : R) (hj : j+1 < n) :
    shift n (atom n (j+1) r) = atom n j r := by
  ext i
  by_cases hi : i.val + 1 < n
  · change (if h : i.val + 1 < n then atom n (j+1) r ⟨i.val+1,h⟩ else 0) = _
    simp [atom, hi]
  · have hj' : i.val ≠ j := by omega
    change (if h : i.val + 1 < n then atom n (j+1) r ⟨i.val+1,h⟩ else 0) = _
    simp [atom, hi, hj']

lemma shift_atom_zero (n : ℕ) (r : R) :
    shift n (atom n 0 r) = 0 := by
  ext i
  change (if h : i.val + 1 < n then atom n 0 r ⟨i.val+1,h⟩ else 0) = 0
  simp [atom]

lemma smul_atom (n j : ℕ) (r s : R) : r • atom n j s = atom n j (r*s) := by
  ext i
  change r * (if i.val = j then s else 0) = _
  by_cases e : i.val = j <;> simp [atom, e]

def rel (n : ℕ) (h l p q : R) : Submodule R ((Fin n → R) × (Fin n → R)) where
  carrier := {x | ∀ (r : R) (i : Fin n),
    l * r * (x.1 i * p + x.2 i * q) = 0 ∧
    h * r * (shift n x.1 i * p + x.2 i * q) = 0}
  zero_mem' := by
    intro r i
    simp
  add_mem' := by
    intro x y hx hy r i
    have H := hx r i
    have G := hy r i
    change l*r*((x.1 i+y.1 i)*p+(x.2 i+y.2 i)*q)=0 ∧
      h*r*(shift n (x.1+y.1) i*p+(x.2 i+y.2 i)*q)=0
    rw [map_add]
    change l*r*((x.1 i+y.1 i)*p+(x.2 i+y.2 i)*q)=0 ∧
      h*r*((shift n x.1 i+shift n y.1 i)*p+(x.2 i+y.2 i)*q)=0
    constructor
    · calc
        _ = l*r*(x.1 i*p+x.2 i*q) + l*r*(y.1 i*p+y.2 i*q) := by noncomm_ring
        _ = 0 := by rw [H.1, G.1, add_zero]
    · calc
        _ = h*r*(shift n x.1 i*p+x.2 i*q) + h*r*(shift n y.1 i*p+y.2 i*q) := by noncomm_ring
        _ = 0 := by rw [H.2, G.2, add_zero]
  smul_mem' := by
    intro a x hx r i
    change l*r*((a • x.1) i*p+(a • x.2) i*q)=0 ∧
      h*r*(shift n (a • x.1) i*p+(a • x.2) i*q)=0
    rw [map_smul]
    change l*r*(a*x.1 i*p+a*x.2 i*q)=0 ∧
      h*r*(a*shift n x.1 i*p+a*x.2 i*q)=0
    simpa only [mul_assoc, ← mul_add] using hx (r*a) i

lemma rel_eq {n : ℕ} {h l p q : R} {x y : (Fin n → R) × (Fin n → R)} :
    (rel n h l p q).mkQ x = (rel n h l p q).mkQ y ↔
      ∀ (r : R) (i : Fin n),
        l*r*(x.1 i*p+x.2 i*q) = l*r*(y.1 i*p+y.2 i*q) ∧
        h*r*(shift n x.1 i*p+x.2 i*q) = h*r*(shift n y.1 i*p+y.2 i*q) := by
  change Submodule.Quotient.mk x = Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq (rel n h l p q)]
  change (∀ r i, _ ∧ _) ↔ _
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub, sub_mul, mul_sub]
  constructor <;> intro H r i <;> specialize H r i
  · constructor <;> apply sub_eq_zero.mp
    · convert H.1 using 1 <;> noncomm_ring
    · convert H.2 using 1 <;> noncomm_ring
  · constructor
    · have E := sub_eq_zero.mpr H.1
      convert E using 1 <;> noncomm_ring
    · have E := sub_eq_zero.mpr H.2
      convert E using 1 <;> noncomm_ring

end OMA273548

namespace OMA273548

universe u
variable {R : Type u} [Ring R]

lemma obstruction (a b c d h l p q : R)
    (U : a*p = b*q) (V : c*q = d*p)
    (hu : ∀ r : R, h*r*(a*p) = 0) (lv : ∀ r : R, l*r*(d*p) = 0)
    (P : h*d = l*a) (Q : h*c = l*b)
    (zp : ∀ r : R, l*b*r*p = 0) (zq : ∀ r : R, l*a*r*q = 0)
    (nz : l*a*p ≠ 0) (N : ℕ) :
    ∃ M : ModuleCat.{u} R, Module.Finite R M ∧
      (chain a b c d N : AddSubgroup M) ≠ chain a b c d (N+1) := by
  let n := N+1
  let S := rel n h l p q
  let M := ModuleCat.of R (((Fin n → R) × (Fin n → R)) ⧸ S)
  let e (j : ℕ) : M := S.mkQ (atom n j 1, 0)
  let f (j : ℕ) : M := S.mkQ (0, atom n j 1)
  have E (j : ℕ) : a • e j = b • f j := by
    change a • S.mkQ _ = b • S.mkQ _
    rw [← map_smul, ← map_smul]
    apply rel_eq.mpr
    intro r i
    change l*r*((a • atom n j 1) i*p+(a • (0 : Fin n → R)) i*q) =
      l*r*((b • (0 : Fin n → R)) i*p+(b • atom n j 1) i*q) ∧
      h*r*(shift n (a • atom n j 1) i*p+(a • (0 : Fin n → R)) i*q) =
      h*r*(shift n (b • (0 : Fin n → R)) i*p+(b • atom n j 1) i*q)
    simp only [smul_zero, Pi.zero_apply, map_zero, zero_mul, zero_add, add_zero, smul_atom, mul_one]
    obtain _ | j := j
    · rw [shift_atom_zero]
      by_cases hi : i.val = 0 <;> simp [atom, hi, ← U, hu]
    · by_cases hj : j+1 < n
      · rw [shift_atom n j a hj]
        by_cases hi : i.val = j <;> by_cases hi' : i.val = j+1 <;> simp [atom, hi, hi', ← U, hu]
      · have ea : atom n (j+1) a = 0 := by
          ext t
          have ht : t.val ≠ j+1 := by have := t.isLt; omega
          simp [atom, ht]
        have eb : atom n (j+1) b = 0 := by
          ext t
          have ht : t.val ≠ j+1 := by have := t.isLt; omega
          simp [atom, ht]
        simp [ea, eb]
  have F (j : ℕ) (hj : j+1 < n) : c • f j = d • e (j+1) := by
    change c • S.mkQ _ = d • S.mkQ _
    rw [← map_smul, ← map_smul]
    apply rel_eq.mpr
    intro r i
    change l*r*((c • (0 : Fin n → R)) i*p+(c • atom n j 1) i*q) =
      l*r*((d • atom n (j+1) 1) i*p+(d • (0 : Fin n → R)) i*q) ∧
      h*r*(shift n (c • (0 : Fin n → R)) i*p+(c • atom n j 1) i*q) =
      h*r*(shift n (d • atom n (j+1) 1) i*p+(d • (0 : Fin n → R)) i*q)
    simp only [smul_zero, map_zero, Pi.zero_apply, zero_mul, zero_add, add_zero, smul_atom, mul_one,
      shift_atom n j d hj]
    by_cases hi : i.val = j <;> by_cases hi' : i.val = j+1 <;> simp [atom, hi, hi', V, lv]
  have mem (k j : ℕ) (hj : j+k < n) : e j ∈ chain a b c d k := by
    induction k generalizing j with
    | zero => trivial
    | succ k ih =>
      exact ⟨f j, e (j+1), E j, F j (by omega), ih (j+1) (by omega)⟩
  have vanish (k : ℕ) (x : (Fin n → R) × (Fin n → R))
      (hx : S.mkQ x ∈ (chain a b c d k : AddSubgroup M))
      (i : Fin n) (hi : n ≤ i.val+k) : l*a*x.1 i*p = 0 := by
    induction k generalizing x i with
    | zero => have := i.isLt; omega
    | succ k ih =>
      obtain ⟨y,z,H,G,hz⟩ := hx
      obtain ⟨y, rfl⟩ := S.mkQ_surjective y
      obtain ⟨z, rfl⟩ := S.mkQ_surjective z
      change a • S.mkQ x = b • S.mkQ y at H
      change c • S.mkQ y = d • S.mkQ z at G
      rw [← map_smul, ← map_smul] at H G
      have H' := (rel_eq.mp H 1 i).1
      have G' := (rel_eq.mp G 1 i).2
      change l*1*((a • x.1) i*p+(a • x.2) i*q) =
        l*1*((b • y.1) i*p+(b • y.2) i*q) at H'
      change h*1*(shift n (c • y.1) i*p+(c • y.2) i*q) =
        h*1*(shift n (d • z.1) i*p+(d • z.2) i*q) at G'
      rw [map_smul, map_smul] at G'
      change h*1*((c*shift n y.1 i)*p+(c*y.2 i)*q) =
        h*1*((d*shift n z.1 i)*p+(d*z.2 i)*q) at G'
      change l*1*((a*x.1 i)*p+(a*x.2 i)*q) =
        l*1*((b*y.1 i)*p+(b*y.2 i)*q) at H'
      simp only [mul_one, mul_add, ← mul_assoc, zp, zq, add_zero, zero_add] at H'
      simp only [mul_one, mul_add, ← mul_assoc, P, Q, zp, zq, add_zero, zero_add] at G'
      rw [H', G']
      change l*a*(if t : i.val+1 < n then z.1 ⟨i.val+1,t⟩ else 0)*p = 0
      split
      · apply ih z hz
        change n ≤ i.val+1+k
        omega
      · simp
  refine ⟨M, ?_, ?_⟩
  · exact Module.Finite.of_surjective S.mkQ S.mkQ_surjective
  · intro eq
    have H := mem N 0 (by dsimp [n]; omega)
    rw [eq] at H
    have Z := vanish (N+1) (atom n 0 1, 0) H ⟨0, by dsimp [n]; omega⟩ (by simp [n])
    exact nz (by simpa [atom] using Z)

end OMA273548

namespace OMA273548

lemma tmul_nonzero {K A B : Type*} [Field K] [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B] {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ⊗ₜ[K] b ≠ 0 := by
  classical
  let D := Module.Free.chooseBasis K A
  obtain ⟨i, hi⟩ : ∃ i, D.repr a i ≠ 0 := by
    by_contra! h
    apply ha
    apply D.repr.injective
    ext i
    simpa using h i
  intro h
  have E := congrArg (fun z => TensorProduct.lid K B
    (TensorProduct.map (D.coord i) (LinearMap.id : B →ₗ[K] B) z)) h
  exact smul_ne_zero hi hb (by simpa using E)

lemma sandwich {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (a a' : A) (b b' : B)
    (H : (∀ x : A, a*x*a' = 0) ∨ ∀ y : B, b*y*b' = 0) (r : A ⊗[K] B) :
    (a ⊗ₜ[K] b)*r*(a' ⊗ₜ[K] b') = 0 := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
    rcases H with H | H
    · simp [H x]
    · simp [H y]
  | add x y hx hy => simp only [mul_add, add_mul, hx, hy, add_zero]

end OMA273548

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_273548.main := by
  classical
  intro K _ A B _ _ _ _ _ _ H
  by_contra! h
  obtain ⟨x, s, hs, hx, hxs⟩ := OMA273548.deep (K := K) h.1
  obtain ⟨y, t, ht, hy, hyt⟩ := OMA273548.deep (K := K) h.2
  let a := x ⊗ₜ[K] t
  let b := (x*s) ⊗ₜ[K] (1 : B)
  let c := s ⊗ₜ[K] y
  let d := (1 : A) ⊗ₜ[K] (y*t)
  let u := x ⊗ₜ[K] (1 : B)
  let l := (1 : A) ⊗ₜ[K] y
  let p := s ⊗ₜ[K] (1 : B)
  let q := (1 : A) ⊗ₜ[K] t
  obtain ⟨N, HN⟩ := OMA273548.finite_bound K H a b c d
  have U : a*p = b*q := by simp [a,b,p,q,Algebra.TensorProduct.tmul_mul_tmul]
  have V : c*q = d*p := by simp [c,d,p,q,Algebra.TensorProduct.tmul_mul_tmul]
  have P : u*d = l*a := by simp [u,d,l,a,Algebra.TensorProduct.tmul_mul_tmul]
  have Q : u*c = l*b := by simp [u,c,l,b,Algebra.TensorProduct.tmul_mul_tmul]
  have hu : ∀ r, u*r*(a*p) = 0 := by
    intro r
    simp only [u,a,p,Algebra.TensorProduct.tmul_mul_tmul,mul_one]
    exact OMA273548.sandwich x (x*s) 1 t (Or.inl hx) r
  have lv : ∀ r, l*r*(d*p) = 0 := by
    intro r
    simp only [l,d,p,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
    exact OMA273548.sandwich 1 s y (y*t) (Or.inr hy) r
  have zp : ∀ r, l*b*r*p = 0 := by
    intro r
    simp only [l,b,p,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
    exact OMA273548.sandwich (x*s) s y 1 (Or.inl hxs) r
  have zq : ∀ r, l*a*r*q = 0 := by
    intro r
    simp only [l,a,q,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    exact OMA273548.sandwich x 1 (y*t) t (Or.inr hyt) r
  have nz : l*a*p ≠ 0 := by
    simpa [l,a,p,Algebra.TensorProduct.tmul_mul_tmul] using
      OMA273548.tmul_nonzero (K := K) hs ht
  obtain ⟨M, hM, bad⟩ := OMA273548.obstruction a b c d u l p q U V hu lv P Q zp zq nz N
  exact bad (HN M hM)

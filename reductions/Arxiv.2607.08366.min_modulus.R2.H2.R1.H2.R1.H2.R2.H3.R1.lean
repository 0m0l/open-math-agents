import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A generating nine-set modulo 420 with noninvertible pair differences
admits two geometric normal forms. A pair with difference of gcd three can
be sent to zero and three. An outsider modulo three must exist in a set
without a collision, and the pair stabilizer puts that outsider at one of
twenty-two seeds. In the other case all differences are nonunits modulo 140.
Generation gives a pair of gcd five or fifteen and then a third point
outside the multiples of five. The pair stabilizer leaves just ten triples.

The projected capacity target and earlier exhaustive pruning are due to
@holoiii. Affine transport adapts the modulus-330 certificate by @jacklarmer,
commit 3d78218a7eb718b84749c55e53b8e3080a82ba90. -/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1

/-- The twenty-two affine representatives of the gcd-three branch. -/
def H1 : Prop :=
  ∀ b : (ZMod 420), b.val ∈ ([5,7,8,10,25,28,35,38,49,52,55,58,65,68,77,80,95,98,119,122,125,128] : List ℕ) →
    ∀ A : Finset (ZMod 420), A.card = 9 → 0 ∈ A → 3 ∈ A → b ∈ A →
    (∀ x ∈ A, ∀ y ∈ A, ¬ IsUnit (y-x)) →
    ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

/-- The ten affine triples with nonunit pair differences modulo 140. -/
def H2 : Prop :=
  ∀ (g : ℕ) (b : (ZMod 420)), ((g = 5 ∧ b ∈ ({12,26,54,68,82,124} : Finset (ZMod 420))) ∨
  (g = 15 ∧ b ∈ ({8,22,36,78} : Finset (ZMod 420)))) →
    ∀ A : Finset (ZMod 420), A.card = 9 → ({0,(g : (ZMod 420)),b} : Finset (ZMod 420)) ⊆ A →
    (∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 140 ≠ 1) →
    ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

theorem gcd_of_val_mod (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

theorem gcd_preserved (u : (ZMod 420)ˣ) (z : (ZMod 420)) : ((u : (ZMod 420))*z).val.gcd 420 = z.val.gcd 420 := by
  rw [ZMod.val_mul, gcd_of_val_mod]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

theorem unit_scale_gcd420 (z : (ZMod 420)) : ∃ u : (ZMod 420)ˣ, (u : (ZMod 420))*z = (z.val.gcd 420 : (ZMod 420)) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd 420 = d := by
    rw [hz, gcd_preserved, ZMod.val_natCast, gcd_of_val_mod, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

theorem distinct_coordinates {K L : Type} [Ring K] [Nontrivial K]
    [Ring L] [Nontrivial L] (f : (ZMod 420) →+* K) (h : (ZMod 420) →+* L) (A : Finset (ZMod 420)) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set (ZMod 420)) = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, f (b-a) ≠ 0 ∧ h (b-a) ≠ 0 := by
  have nz {R : Type} [Ring R] [Nontrivial R] (g : (ZMod 420) →+* R) : ∃ x ∈ A, g x ≠ 0 := by
    by_contra! all
    have hk := (AddSubgroup.closure_le g.toAddMonoidHom.ker).mpr (fun x hx => all x hx)
    rw [hg] at hk
    have impossible := hk (show (1:(ZMod 420)) ∈ (⊤ : AddSubgroup (ZMod 420)) from trivial)
    change g 1 = 0 at impossible
    simp at impossible
  obtain ⟨x,hx,fx⟩ := nz f
  obtain ⟨y,hy,hy'⟩ := nz h
  by_cases hx' : h x = 0
  · by_cases fy : f y = 0
    · exact ⟨x,hx,y,hy,by simpa [map_sub,fy] using fx, by simpa [map_sub,hx'] using hy'⟩
    · exact ⟨0,h0,y,hy,by simpa using fy, by simpa using hy'⟩
  · exact ⟨0,h0,x,hx,by simpa using fx, by simpa using hx'⟩

theorem has_nonmultiple_five (B : Finset (ZMod 420))
    (generates : AddSubgroup.closure (B : Set (ZMod 420)) = ⊤) :
    ∃ x ∈ B, x.val % 5 ≠ 0 := by
  let f := ZMod.castHom (by decide : 5 ∣ 420) (ZMod 5)
  by_contra! all_zero
  have in_kernel : AddSubgroup.closure (B : Set (ZMod 420)) ≤ f.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom (by decide : 5 ∣ 420) (ZMod 5) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
    exact all_zero x hx
  rw [generates] at in_kernel
  have one := in_kernel (show (1 : (ZMod 420)) ∈ (⊤ : AddSubgroup (ZMod 420)) from trivial)
  change f 1 = 0 at one
  exact (by decide : (1 : ZMod 5) ≠ 0) (by simpa using one)

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H3 := by
  intro seventeen six A size zero generates nonunit
  let NonunitPairs (A : Finset (ZMod 420)) : Prop := ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)
  let centeredSum (a : (ZMod 420)) (S : Finset (ZMod 420)) : (ZMod 420) := ∑ x ∈ S, (x - a)
  let Collision (B : Finset (ZMod 420)) : Prop :=
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
      S ≠ T ∧ centeredSum a S = centeredSum a T
  let OverCapacity (A : Finset (ZMod 420)) : Prop :=
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 420 ∧ ∃ r < d,
      420 / d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)).card
  let affineEquiv (u : (ZMod 420)ˣ) (t : (ZMod 420)) : (ZMod 420) ≃ (ZMod 420) :=
    { toFun := fun x => (u : (ZMod 420))*(x-t)
      invFun := fun y => (↑u⁻¹ : (ZMod 420))*y+t
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun y => by simp [← mul_assoc] }
  have collision_map_of_difference (e : (ZMod 420) ≃ (ZMod 420)) (m : (ZMod 420))
      (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset (ZMod 420)} (h : Collision A) :
      Collision (A.map e.toEmbedding) := by
    obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
    have center (X : Finset (ZMod 420)) :
        centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
      simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
    refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
      T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
    · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
        (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
    · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
        (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
    · rw [center, center, hs]
  have collision_affine (u : (ZMod 420)ˣ) (t : (ZMod 420)) (A : Finset (ZMod 420)) :
      Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
    let e := affineEquiv u t
    constructor
    · intro h
      have he (x a : (ZMod 420)) : e.symm x - e.symm a = (↑u⁻¹ : (ZMod 420)) * (x-a) := by
        change _ * x + t - (_ * a + t) = _; ring
      have back := collision_map_of_difference e.symm _ he h
      have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
        ext x
        simp
      rwa [restore] at back
    · apply collision_map_of_difference e (u : (ZMod 420))
      intro x a
      change _ * (x-t) - _ * (a-t) = _; ring
  have overCapacity_of_collision {A : Finset (ZMod 420)} (h : Collision A) : OverCapacity A := by
    obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := h
    let r := (centeredSum a S).val
    refine ⟨a,ha,420,by decide,dvd_refl _,r,(centeredSum a S).val_lt,?_⟩
    have smem : S ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 420 = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
    have tmem : T ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 420 = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,he ▸ Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
    exact Finset.one_lt_card.mpr ⟨S,smem,T,tmem,hne⟩
  have collision_of_overCapacity {A : Finset (ZMod 420)} (overflow : OverCapacity A) : Collision A := by
    classical
    rcases overflow with ⟨a,ha,d,hd,hdvd,r,_,large⟩
    let P := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
    have less : (Finset.range (420/d)).card < P.card := by simpa only [Finset.card_range] using large
    have onto : Set.MapsTo (fun S => (centeredSum a S).val/d) (↑P) (↑(Finset.range (420/d))) := by
      intro S _
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.div_mul_cancel hdvd]
      exact ZMod.val_lt _
    obtain ⟨S,hs,T,ht,hne,quot⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to less onto
    obtain ⟨hS,rs⟩ := Finset.mem_filter.mp hs
    obtain ⟨hT,rt⟩ := Finset.mem_filter.mp ht
    refine ⟨a,ha,S,Finset.mem_powerset.mp hS,T,Finset.mem_powerset.mp hT,hne,ZMod.val_injective 420 ?_⟩
    have mult := congrArg (fun i : ℕ => d*i) quot
    have ds := Nat.div_add_mod (centeredSum a S).val d
    have dt := Nat.div_add_mod (centeredSum a T).val d
    change d*((centeredSum a S).val/d) = d*((centeredSum a T).val/d) at mult
    change (centeredSum a S).val % d = r at rs
    change (centeredSum a T).val % d = r at rt
    omega
  let Compatible (A : Finset (ZMod 420)) : Prop := ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 140 ≠ 1
  have compatible_affine (u : (ZMod 420)ˣ) (t : (ZMod 420)) {B : Finset (ZMod 420)} (hB : Compatible B) :
      Compatible (B.map (affineEquiv u t).toEmbedding) := by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hj
    change ((u:(ZMod 420))*(z-t)-(u:(ZMod 420))*(x-t)).val.gcd 140 ≠ 1
    have eq : (u:(ZMod 420))*(z-t)-(u:(ZMod 420))*(x-t) = (u:(ZMod 420))*(z-x) := by ring
    have reduce (k : ℕ) : (k%420).gcd 140 = k.gcd 140 := Nat.ModEq.gcd_eq
      (show (k%420) ≡ k [MOD 140] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 140 ∣ 420)])
    rw [eq, ZMod.val_mul, reduce, Nat.Coprime.gcd_mul_left_cancel _ ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 140 ∣ 420))]
    exact hB x hx z hz
  have generating_affine {A : Finset (ZMod 420)} (h0 : 0 ∈ A)
      (hg : AddSubgroup.closure (A : Set (ZMod 420)) = ⊤) (u : (ZMod 420)ˣ) (t : (ZMod 420)) :
      AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset (ZMod 420)) : Set (ZMod 420)) = ⊤ := by
    let H := AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset (ZMod 420)) : Set (ZMod 420))
    let f : (ZMod 420) →+ (ZMod 420) := AddMonoidHom.mulLeft (u : (ZMod 420))
    have entry {x : (ZMod 420)} (hx : x ∈ A) : (u : (ZMod 420))*(x-t) ∈ H :=
      AddSubgroup.subset_closure (Finset.mem_map_of_mem (affineEquiv u t).toEmbedding hx)
    have sub : AddSubgroup.closure (A : Set (ZMod 420)) ≤ H.comap f := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      change (u:(ZMod 420))*x ∈ H
      convert H.sub_mem (entry hx) (entry h0) using 1; ring
    rw [hg] at sub
    apply top_unique
    intro y _
    have hy := sub (show (↑u⁻¹ : (ZMod 420))*y ∈ (⊤ : AddSubgroup (ZMod 420)) from trivial)
    change (u:(ZMod 420))*((↑u⁻¹ : (ZMod 420))*y) ∈ H at hy
    change y ∈ H
    simpa [← mul_assoc] using hy
  have normalized_two_pivot (A : Finset (ZMod 420)) (h0 : 0 ∈ A)
      (hg : AddSubgroup.closure (A : Set (ZMod 420)) = ⊤) (hc : Compatible A) :
      ∃ (u : (ZMod 420)ˣ) (t : (ZMod 420)) (g : ℕ), g ∈ ({5,15} : Finset ℕ) ∧
        0 ∈ A.map (affineEquiv u t).toEmbedding ∧ (g : (ZMod 420)) ∈ A.map (affineEquiv u t).toEmbedding ∧
        Compatible (A.map (affineEquiv u t).toEmbedding) ∧
        AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset (ZMod 420)) : Set (ZMod 420)) = ⊤ := by
    let _ : Nontrivial (ZMod 7) := ⟨⟨0,1,by decide⟩⟩
    obtain ⟨a,ha,b,hb,h2,h7⟩ := distinct_coordinates
      (ZMod.castHom (by decide : 2 ∣ 420) (ZMod 2))
      (ZMod.castHom (by decide : 7 ∣ 420) (ZMod 7)) A h0 hg
    have nz {k : ℕ} [NeZero k] (hd : k ∣ 420) (h : ZMod.castHom hd (ZMod k) (b-a) ≠ 0) :
        (b-a).val%k ≠ 0 := by
      intro hz
      apply h
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_iff_mod_eq_zero.mpr hz
    have possible : ∀ i : Fin 420, i.val%2 ≠ 0 → i.val%7 ≠ 0 → i.val.gcd 140 ≠ 1 →
        i.val.gcd 420 ∈ ({5,15} : Finset ℕ) := by decide +kernel
    obtain ⟨u,hu⟩ := unit_scale_gcd420 (b-a)
    exact ⟨u,a,(b-a).val.gcd 420,possible ⟨_,(b-a).val_lt⟩ (nz _ h2) (nz _ h7) (hc a ha b hb),
      mem_map.mpr ⟨a,ha,by change (u:(ZMod 420))*(a-a)=0; simp⟩,mem_map.mpr ⟨b,hb,hu⟩,
      compatible_affine u a hc,generating_affine h0 hg u a⟩
  let ThirdSeed (g : ℕ) (b : (ZMod 420)) : Prop :=
    (g = 5 ∧ b ∈ ({12,26,54,68,82,124} : Finset (ZMod 420))) ∨
    (g = 15 ∧ b ∈ ({8,22,36,78} : Finset (ZMod 420)))
  let unit5 (i : Fin 8) : (ZMod 420)ˣ :=
    match i with
    | 0 => 1
    | 1 => ZMod.unitOfCoprime 169 (by decide)
    | 2 => ZMod.unitOfCoprime 253 (by decide)
    | 3 => ZMod.unitOfCoprime 337 (by decide)
    | 4 => 1
    | 5 => ZMod.unitOfCoprime 169 (by decide)
    | 6 => ZMod.unitOfCoprime 253 (by decide)
    | 7 => ZMod.unitOfCoprime 337 (by decide)
  let unit15 (i : Fin 8) : (ZMod 420)ˣ :=
    match i with
    | 0 => 1
    | 1 => ZMod.unitOfCoprime 29 (by decide)
    | 2 => ZMod.unitOfCoprime 113 (by decide)
    | 3 => ZMod.unitOfCoprime 169 (by decide)
    | 4 => ZMod.unitOfCoprime 197 (by decide)
    | 5 => ZMod.unitOfCoprime 253 (by decide)
    | 6 => ZMod.unitOfCoprime 281 (by decide)
    | 7 => ZMod.unitOfCoprime 337 (by decide)
  let pivotUnit (g : ℕ) (i : Fin 8) : (ZMod 420)ˣ := if g=5 then unit5 i else unit15 i
  have pivotUnit_fix {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) (i : Fin 8) :
      (pivotUnit g i : (ZMod 420)) * (g : (ZMod 420)) = (g : (ZMod 420)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> fin_cases i <;> simp only [pivotUnit, unit5, unit15] <;> decide
  have third_orbit {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) :
      ∀ z : (ZMod 420), z.val % 5 ≠ 0 → z.val.gcd 140 ≠ 1 → (z - (g : (ZMod 420))).val.gcd 140 ≠ 1 →
        ∃ i : Fin 8, ThirdSeed g ((pivotUnit g i : (ZMod 420)) * z) ∨
          ThirdSeed g ((pivotUnit g i : (ZMod 420)) * ((g : (ZMod 420)) - z)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp only [ThirdSeed, pivotUnit, unit5, unit15] <;> decide +kernel
  have normalize_third_point {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ))
      {B : Finset (ZMod 420)} (h0 : 0 ∈ B) (hp : (g : (ZMod 420)) ∈ B) (compatible : Compatible B)
      {z : (ZMod 420)} (hz : z ∈ B) (h5 : z.val % 5 ≠ 0) :
      ∃ (u : (ZMod 420)ˣ) (t b : (ZMod 420)), ThirdSeed g b ∧
        0 ∈ B.map (affineEquiv u t).toEmbedding ∧
        (g : (ZMod 420)) ∈ B.map (affineEquiv u t).toEmbedding ∧
        b ∈ B.map (affineEquiv u t).toEmbedding := by
    have hc : z.val.gcd 140 ≠ 1 := by simpa using compatible 0 h0 z hz
    obtain ⟨i, hi | hi⟩ := third_orbit hg z h5 hc (compatible _ hp z hz)
    · let u := pivotUnit g i
      refine ⟨u, 0, (u : (ZMod 420)) * z, hi, ?_, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨0, h0, by simp [affineEquiv]⟩
      · exact Finset.mem_map.mpr ⟨g, hp, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
      · exact Finset.mem_map.mpr ⟨z, hz, by simp [affineEquiv]⟩
    · let u := pivotUnit g i
      refine ⟨-u, g, (u : (ZMod 420)) * ((g : (ZMod 420)) - z), hi, ?_, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨g, hp, by simp [affineEquiv]⟩
      · exact Finset.mem_map.mpr ⟨0, h0, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
      · refine Finset.mem_map.mpr ⟨z, hz, ?_⟩
        change (-u : (ZMod 420)ˣ).val * (z - (g : (ZMod 420))) = (u : (ZMod 420)) * ((g : (ZMod 420)) - z)
        rw [Units.val_neg]
        ring
  have affine_map_twice (A : Finset (ZMod 420)) (u v : (ZMod 420)ˣ) (t s : (ZMod 420)) :
      (A.map (affineEquiv u t).toEmbedding).map (affineEquiv v s).toEmbedding =
        A.map (affineEquiv (v * u) (t + (↑u⁻¹ : (ZMod 420)) * s)).toEmbedding := by
    rw [Finset.map_map]
    congr 1
    ext x
    change (v : (ZMod 420)) * ((u : (ZMod 420)) * (x - t) - s) =
      ((v : (ZMod 420)) * (u : (ZMod 420))) * (x - (t + (↑u⁻¹ : (ZMod 420)) * s))
    have inv_mul : (u : (ZMod 420)) * (↑u⁻¹ : (ZMod 420)) = 1 := u.mul_inv
    calc
      _ = (v : (ZMod 420)) * ((u : (ZMod 420)) * (x - t) - 1 * s) := by rw [one_mul]
      _ = _ := by rw [← inv_mul]; ring
  have exists_affine_third_seed (A : Finset (ZMod 420)) (h0 : 0 ∈ A)
      (hg : AddSubgroup.closure (A : Set (ZMod 420)) = ⊤) (hA : Compatible A) :
      ∃ (u : (ZMod 420)ˣ) (t : (ZMod 420)) (g : ℕ) (b : (ZMod 420)), ThirdSeed g b ∧
        ({0, (g : (ZMod 420)), b} : Finset (ZMod 420)) ⊆ A.map (affineEquiv u t).toEmbedding := by
    obtain ⟨u,t,g,hp,hzero,hpivot,hcomp,hgen⟩ := normalized_two_pivot A h0 hg hA
    obtain ⟨z,hz,h5⟩ := has_nonmultiple_five _ hgen
    obtain ⟨v,s,b,hseed,hz',hg',hb'⟩ := normalize_third_point hp hzero hpivot hcomp hz h5
    refine ⟨v * u, t + (↑u⁻¹ : (ZMod 420)) * s, g, b, hseed, ?_⟩
    rw [← affine_map_twice A u v t s]
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hz' (And.intro hg' hb')
  have compatible_of_no_three {A : Finset (ZMod 420)} (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬IsUnit (y-x))
      (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 420 ≠ 3) : Compatible A := by
    have check : ∀ i : Fin 420, ¬ i.val.Coprime 420 → i.val.gcd 420 ≠ 3 →
        i.val.gcd 140 ≠ 1 := by decide +kernel
    intro x hx y hy
    apply check ⟨(y-x).val, (y-x).val_lt⟩ _ (noThree x hx y hy)
    intro h
    apply nonunit x hx y hy
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (y-x).val 420).mpr h
  have collision_of_ten_triples
      (checked : ∀ g b, ThirdSeed g b → ∀ B : Finset (ZMod 420), B.card=9 →
        ({0,(g : (ZMod 420)),b} : Finset (ZMod 420)) ⊆ B → Compatible B → Collision B)
      (A : Finset (ZMod 420)) (size : A.card=9) (h0 : 0∈A)
      (gen : AddSubgroup.closure (A : Set (ZMod 420)) = ⊤)
      (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬IsUnit (y-x))
      (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 420 ≠ 3) : Collision A := by
    have hA := compatible_of_no_three nonunit noThree
    obtain ⟨u,t,g,b,hseed,hsub⟩ := exists_affine_third_seed A h0 gen hA
    exact (collision_affine u t A).mp (checked g b hseed _ (by simpa using size) hsub
      (compatible_affine u t hA))
  let seeds : List ℕ := [5,7,8,10,25,28,35,38,49,52,55,58,65,68,77,80,95,98,119,122,125,128]
  let Seed (b : (ZMod 420)) : Prop := b.val ∈ seeds
  let direct_pivotUnit (i : Fin 2) : (ZMod 420)ˣ :=
    match i with
    | 0 => 1
    | 1 => ZMod.unitOfCoprime 281 (by decide)
  have direct_pivotUnit_fix (i : Fin 2) : (direct_pivotUnit i : (ZMod 420)) * 3 = 3 := by
    fin_cases i <;> simp only [direct_pivotUnit] <;> decide
  have direct_third_orbit : ∀ z : (ZMod 420), z.val%3 ≠ 0 → z.val.gcd 420 ≠ 1 →
      (z-3).val.gcd 420 ≠ 1 → ∃ i : Fin 2, Seed ((direct_pivotUnit i : (ZMod 420))*z) ∨
      Seed ((direct_pivotUnit i : (ZMod 420))*(3-z)) := by
    simp only [Seed, seeds, direct_pivotUnit]
    decide +kernel
  have mandatory_outsider {A : Finset (ZMod 420)} (hc : A.card=9) (h0 : 0∈A) (unique : ¬ Collision A) :
      ∃ z ∈ A, z.val%3 ≠ 0 := by
    classical
    by_contra! none
    apply unique
    apply collision_of_overCapacity
    refine ⟨0,h0,3,by decide,by decide,0,by decide,?_⟩
    let f := ZMod.castHom (by decide : 3 ∣ 420) (ZMod 3)
    have castzero (x : (ZMod 420)) : f x = 0 ↔ x.val%3 = 0 := by
      change ZMod.castHom _ (ZMod 3) x = 0 ↔ _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    have allsum (S : Finset (ZMod 420)) (hS : S ⊆ A.erase 0) : (centeredSum 0 S).val%3=0 := by
      apply (castzero _).mp
      simp only [centeredSum, sub_zero, map_sum]
      exact Finset.sum_eq_zero (fun x hx => (castzero x).mpr (none x (Finset.mem_of_mem_erase (hS hx))))
    have eq : (A.erase 0).powerset.filter (fun S => (centeredSum 0 S).val%3=0) = (A.erase 0).powerset := by
      apply Finset.filter_true_of_mem
      exact fun S hS => allsum S (Finset.mem_powerset.mp hS)
    rw [eq, Finset.card_powerset, Finset.card_erase_of_mem h0, hc]
    decide
  have nonunit_affine (u : (ZMod 420)ˣ) (t : (ZMod 420)) {A : Finset (ZMod 420)} (hn : NonunitPairs A) :
      NonunitPairs (A.map (affineEquiv u t).toEmbedding) := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
    change ¬ IsUnit ((u:(ZMod 420))*(y'-t)-(u:(ZMod 420))*(x'-t))
    rw [show (u:(ZMod 420))*(y'-t)-(u:(ZMod 420))*(x'-t) = (u:(ZMod 420))*(y'-x') by ring]
    intro h
    apply hn x' hx' y' hy'
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using (u⁻¹).isUnit.mul h
  have gcd_ne_one {x : (ZMod 420)} (hn : ¬ IsUnit x) : x.val.gcd 420 ≠ 1 := by
    intro h
    apply hn
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 420).mpr h
  have normalize_third {A : Finset (ZMod 420)} (h0 : 0∈A) (h3 : 3∈A) (hn : NonunitPairs A)
      {z : (ZMod 420)} (hz : z∈A) (hz3 : z.val%3 ≠ 0) :
      ∃ (u : (ZMod 420)ˣ) (t b : (ZMod 420)), Seed b ∧ 0∈A.map (affineEquiv u t).toEmbedding ∧
        3∈A.map (affineEquiv u t).toEmbedding ∧ b∈A.map (affineEquiv u t).toEmbedding := by
    have hn0 : ¬ IsUnit z := by simpa only [sub_zero] using hn 0 h0 z hz
    obtain ⟨i, hi | hi⟩ := direct_third_orbit z hz3 (gcd_ne_one hn0) (gcd_ne_one (hn 3 h3 z hz))
    · let u := direct_pivotUnit i
      refine ⟨u,0,(u:(ZMod 420))*z,hi,?_,?_,?_⟩
      · exact Finset.mem_map.mpr ⟨0,h0,by simp [affineEquiv]⟩
      · exact Finset.mem_map.mpr ⟨3,h3,by simpa [affineEquiv,u] using direct_pivotUnit_fix i⟩
      · exact Finset.mem_map.mpr ⟨z,hz,by simp [affineEquiv]⟩
    · let u := direct_pivotUnit i
      refine ⟨-u,3,(u:(ZMod 420))*(3-z),hi,?_,?_,?_⟩
      · exact Finset.mem_map.mpr ⟨3,h3,by simp [affineEquiv]⟩
      · exact Finset.mem_map.mpr ⟨0,h0,by simpa [affineEquiv,u] using direct_pivotUnit_fix i⟩
      · refine Finset.mem_map.mpr ⟨z,hz,?_⟩
        change (-u : (ZMod 420)ˣ).val*(z-3) = (u:(ZMod 420))*(3-z)
        rw [Units.val_neg]
        ring
  let TripleCases : Prop := ∀ b : (ZMod 420), Seed b → ∀ A : Finset (ZMod 420), A.card=9 → 0∈A → 3∈A →
    b∈A → NonunitPairs A → Collision A
  have collision_of_twenty_two (checked : TripleCases) {A : Finset (ZMod 420)} (hc : A.card=9)
      (hn : NonunitPairs A) {a b : (ZMod 420)} (ha : a∈A) (hb : b∈A) (hg : (b-a).val.gcd 420=3) :
      Collision A := by
    classical
    obtain ⟨u, hu⟩ := unit_scale_gcd420 (b-a)
    let B := A.map (affineEquiv u a).toEmbedding
    have h0 : 0 ∈ B := Finset.mem_map.mpr ⟨a,ha,by change (u:(ZMod 420))*(a-a)=0; simp⟩
    have h3 : 3 ∈ B := Finset.mem_map.mpr ⟨b,hb,by
      change (u:(ZMod 420))*(b-a)=3
      simpa only [hg,Nat.cast_ofNat] using hu⟩
    have size : B.card=9 := (Finset.card_map _).trans hc
    have nunit : NonunitPairs B := nonunit_affine u a hn
    apply (collision_affine u a A).mp
    by_contra unique
    obtain ⟨z,hz,hz3⟩ := mandatory_outsider size h0 unique
    obtain ⟨v,t,c,hseed,zero,three,third⟩ := normalize_third h0 h3 nunit hz hz3
    apply unique
    apply (collision_affine v t B).mp
    exact checked c hseed _ ((Finset.card_map _).trans size) zero three third (nonunit_affine v t nunit)
  apply overCapacity_of_collision
  by_cases ex : ∃ a ∈ A, ∃ b ∈ A, (b-a).val.gcd 420 = 3
  · obtain ⟨a,ha,b,hb,hg⟩ := ex
    exact collision_of_twenty_two seventeen size nonunit ha hb hg
  · exact collision_of_ten_triples six A size zero generates nonunit
      (fun a ha b hb e => ex ⟨a,ha,b,hb,e⟩)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1

import OMAStatements.S_mo_209304
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_209304
open scoped commutatorElement IsMulCommutative
open Subgroup

namespace OMA.P_mo_209304

abbrev Q (n : ℕ) := F ⧸ lower (n+2)

def q (n : ℕ) : F →* Q n := QuotientGroup.mk' _

lemma qkill (n : ℕ) (a : F) : q n a = 1 ↔ a ∈ lower (n+2) :=
  QuotientGroup.eq_one_iff a

lemma central (n : ℕ) (a : F) (ha : a ∈ lower (n+1)) :
    q n a ∈ center (Q n) := by
  rw [mem_center_iff]
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lower (n+2)) z
  have h := commutator_mem_commutator ha (mem_top g)
  have hq : q n ⁅a,g⁆ = 1 := (qkill n _).2 h
  rw [map_commutatorElement] at hq
  exact (commutatorElement_eq_one_iff_mul_comm.mp hq).symm

def C (n : ℕ) (a : lower (G := F) n) (b : F) : center (Q n) :=
  ⟨⁅q n a,q n b⁆, by
    rw [← map_commutatorElement]
    exact central n _ (commutator_mem_commutator a.property (mem_top b))⟩

lemma conj_center {G : Type*} [Group G] (z : center G) (g : G) :
    g * (z : G) * g⁻¹ = z := by
  rw [mem_center_iff.mp z.property g]
  group

def L (n : ℕ) (a : lower (G := F) n) : F →* center (Q n) where
  toFun := C n a
  map_one' := by ext; simp [C]
  map_mul' b c := by
    apply Subtype.ext
    change ⁅q n a, q n (b*c)⁆ = (C n a b : Q n) * (C n a c : Q n)
    rw [map_mul, commutatorElement_mul_right_eq_mul_conj]
    change (C n a b : Q n) * q n b * (C n a c : Q n) * (q n b)⁻¹ = _
    simp only [mul_assoc]; rw [← mul_assoc (q n b), conj_center]

def R (n : ℕ) (b : F) : lower (G := F) n →* center (Q n) where
  toFun a := C n a b
  map_one' := by ext; simp [C]
  map_mul' a c := by
    apply Subtype.ext
    change ⁅q n ((a : F)*c), q n b⁆ = (C n a b : Q n) * (C n c b : Q n)
    rw [map_mul, commutatorElement_mul_left_eq_conj_mul]
    change q n a * (C n c b : Q n) * (q n a)⁻¹ * (C n a b : Q n) = _
    rw [conj_center, mem_center_iff.mp (C n a b).property]

def H (n : ℕ) (b d : F) : lower (G := F) n × lower (G := F) n →* center (Q n) where
  toFun a := R n b a.1 * R n d a.2
  map_one' := by simp
  map_mul' a c := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

lemma words {G : Type*} [CommGroup G] (a b : G) :
    a = (firstWord a b)^(-5 : ℤ) * (secondWord a b)^(-3 : ℤ) ∧
    b = (firstWord a b)^(3 : ℤ) * (secondWord a b)^(2 : ℤ) := by
  constructor <;> simp only [firstWord, secondWord, mul_pow, mul_zpow, ← zpow_natCast,
    ← zpow_mul] <;> norm_num <;> rw [mul_mul_mul_comm] <;> group
  · simp only [mul_assoc]
    rw [mul_left_comm (b^ (15 : ℤ)) (a^(-15 : ℤ))]
    group
  · simp only [mul_assoc]
    rw [mul_left_comm (b^(-9 : ℤ)) (a^(10 : ℤ))]
    group

lemma corr (n : ℕ) (u v e : F) (he : e ∈ lower (n+1)) :
    ∃ a b : lower (G := F) n, q n e =
      ⁅q n (a : F), q n (u * firstWord x y * u⁻¹)⁆ *
      ⁅q n (b : F), q n (v * secondWord x y * v⁻¹)⁆ := by
  let B := u * firstWord x y * u⁻¹
  let D := v * secondWord x y * v⁻¹
  let K := (H n B D).range
  have hgen (a : lower (G := F) n) (g : F) : L n a g ∈ K := by
    have hb : L n a B ∈ K := ⟨(a,1), by simp [H, R, L, C]⟩
    have hd : L n a D ∈ K := ⟨(1,a), by simp [H, R, L, C]⟩
    have hB : L n a B = firstWord (L n a x) (L n a y) := by
      simp only [B, firstWord, map_mul, map_inv, map_zpow]
      rw [mul_comm (L n a u), mul_assoc, mul_inv_cancel, mul_one]
    have hD : L n a D = secondWord (L n a x) (L n a y) := by
      simp only [D, secondWord, map_mul, map_inv, map_zpow, map_pow]
      rw [mul_comm (L n a v), mul_assoc, mul_inv_cancel, mul_one]
    have hw := words (L n a x) (L n a y)
    rw [← hB, ← hD] at hw
    have hx : L n a x ∈ K := hw.1 ▸ K.mul_mem (K.zpow_mem hb _) (K.zpow_mem hd _)
    have hy : L n a y ∈ K := hw.2 ▸ K.mul_mem (K.zpow_mem hb _) (K.zpow_mem hd _)
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of i => cases i <;> assumption
    | inv_of i hi => rw [map_inv]; exact K.inv_mem hi
    | mul g h hg hh => rw [map_mul]; exact K.mul_mem hg hh
  have hk : e ∈ (K.map (center (Q n)).subtype).comap (q n) := by
    apply (commutator_le.mpr ?_ : ⁅lower n, (⊤ : Subgroup F)⁆ ≤ _) he
    intro a ha g _
    exact ⟨L n ⟨a,ha⟩ g, hgen ⟨a,ha⟩ g, by simp [L, C]⟩
  obtain ⟨z, ⟨⟨a,b⟩, rfl⟩, hz⟩ := hk
  exact ⟨a,b,hz.symm⟩

lemma initial : target x y * (conjugateProduct (firstWord x y) (secondWord x y) 1 1)⁻¹ ∈ lower 1 := by
  change _ ∈ commutator F
  apply (QuotientGroup.eq_one_iff _).mp
  change (Abelianization.of (target x y * _⁻¹) : Abelianization F) = 1
  simp only [target,conjugateProduct, firstWord, secondWord, map_mul, map_inv, map_one, one_mul,
    inv_one,mul_one,map_zpow,map_pow,mul_pow]
  rw [mul_mul_mul_comm]
  group
  simp only [mul_assoc]
  rw [mul_left_comm (Abelianization.of y ^ (-3 : ℤ)) (Abelianization.of x ^ (-5 : ℤ))]
  group

lemma step (n : ℕ) (u v : F)
    (he : target x y * (conjugateProduct (firstWord x y) (secondWord x y) u v)⁻¹ ∈ lower (n+1)) :
    ∃ U V : F, U*u⁻¹ ∈ lower n ∧ V*v⁻¹ ∈ lower n ∧
      target x y * (conjugateProduct (firstWord x y) (secondWord x y) U V)⁻¹ ∈ lower (n+2) := by
  obtain ⟨a,b,h⟩ := corr n u v _ he
  refine ⟨a*u,b*v,?_,?_,?_⟩
  · simpa [mul_assoc] using a.property
  · simpa [mul_assoc] using b.property
  apply (qkill n _).mp
  let A := q n (u * firstWord x y * u⁻¹)
  let B := q n (v * secondWord x y * v⁻¹)
  have hc := mem_center_iff.mp (C n b (v * secondWord x y * v⁻¹)).property A
  change A * ⁅q n (b : F),B⁆ = ⁅q n (b : F),B⁆ * A at hc
  simp only [conjugateProduct,map_mul,map_inv] at h ⊢
  change q n (target x y) * (A*B)⁻¹ = ⁅q n (a : F),A⁆ * ⁅q n (b : F),B⁆ at h
  have hh : q n (target x y) = ⁅q n (a : F),A⁆ * ⁅q n (b : F),B⁆ * (A*B) := by
    rw [← h]; group
  rw [hh]
  have hA : q n (a : F) * A * (q n (a : F))⁻¹ = ⁅q n (a : F),A⁆ * A := by
    rw [commutatorElement_def]; group
  have hB : q n (b : F) * B * (q n (b : F))⁻¹ = ⁅q n (b : F),B⁆ * B := by
    rw [commutatorElement_def]; group
  have heq : q n (conjugateProduct (firstWord x y) (secondWord x y) (a*u) (b*v)) =
      ⁅q n (a : F),A⁆ * ⁅q n (b : F),B⁆ * (A*B) := by
    simp only [conjugateProduct,map_mul,map_inv,mul_inv_rev]
    change _ = _
    calc
      _ = (q n (a : F) * A * (q n (a : F))⁻¹) * (q n (b : F) * B * (q n (b : F))⁻¹) := by dsimp [A,B]; simp only [map_mul,map_inv]; group
      _ = _ := by rw [hA,hB]; simp only [mul_assoc]; rw [← mul_assoc A, hc, mul_assoc]
  simp only [conjugateProduct,map_mul,map_inv] at heq
  rw [heq, mul_inv_cancel]

end OMA.P_mo_209304

open OMA.P_mo_209304

theorem OMA.solution : type_of% @OMA.S_mo_209304.main := by
  classical
  intro p hp
  let T (n : ℕ) := {s : F × F // target x y *
    (conjugateProduct (firstWord x y) (secondWord x y) s.1 s.2)⁻¹ ∈ lower (n+1)}
  have nxt (n : ℕ) (s : T n) :
      ∃ t : T (n+1), t.val.1*s.val.1⁻¹ ∈ lower n ∧ t.val.2*s.val.2⁻¹ ∈ lower n := by
    obtain ⟨U,V,hU,hV,h⟩ := step n s.val.1 s.val.2 s.property
    exact ⟨⟨(U,V),h⟩, hU,hV⟩
  let seq : ∀ n, T n := Nat.rec ⟨(1,1),initial⟩ (fun n s => (nxt n s).choose)
  let S (n : ℕ) := (seq n).val
  have herr (n : ℕ) := (seq n).property
  have hs (n : ℕ) : (S (n+1)).1*(S n).1⁻¹ ∈ lower n ∧
      (S (n+1)).2*(S n).2⁻¹ ∈ lower n := (nxt n (seq n)).choose_spec
  have vanish (I : FinitePQuotient p) : ∃ N : ℕ, ∀ a ∈ lower N, I.project a = 1 := by
    letI := I.finite
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨N,hN⟩ := _root_.nilpotent_iff_lowerCentralSeries.mp I.pGroup.isNilpotent
    refine ⟨N,fun a ha => ?_⟩
    have h := Subgroup.lowerCentralSeries.map I.project N (show I.project a ∈ (lower N).map I.project from ⟨a,ha,rfl⟩)
    rw [hN] at h
    exact h
  let N (I : FinitePQuotient p) := (vanish I).choose
  have kill (I : FinitePQuotient p) (m : ℕ) (hm : N I ≤ m) (a : F) (ha : a ∈ lower m) :
      I.project a = 1 := (vanish I).choose_spec a ((⊤ : Subgroup F).lowerCentralSeries_antitone hm ha)
  have stable (I : FinitePQuotient p) (m : ℕ) (hm : N I ≤ m) :
      I.project (S m).1 = I.project (S (N I)).1 ∧ I.project (S m).2 = I.project (S (N I)).2 := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ m hm ih =>
      have h₁ := kill I m hm _ (hs m).1
      have h₂ := kill I m hm _ (hs m).2
      rw [map_mul,map_inv,mul_inv_eq_one] at h₁ h₂
      exact ⟨h₁.trans ih.1,h₂.trans ih.2⟩
  have trans (I J : FinitePQuotient p) (h : I.kernel ≤ J.kernel) (a : F) :
      I.transition J h (I.project a) = J.project a := rfl
  let u : ProPElement p := ⟨fun I => I.project (S (N I)).1, by
    intro I J h
    let m := max (N I) (N J)
    change I.transition J h (I.project (S (N I)).1) = J.project (S (N J)).1
    rw [← (stable I m (le_max_left _ _)).1, trans, (stable J m (le_max_right _ _)).1]⟩
  let v : ProPElement p := ⟨fun I => I.project (S (N I)).2, by
    intro I J h
    let m := max (N I) (N J)
    change I.transition J h (I.project (S (N I)).2) = J.project (S (N J)).2
    rw [← (stable I m (le_max_left _ _)).2, trans, (stable J m (le_max_right _ _)).2]⟩
  refine ⟨S,u,v,rfl,herr,hs,fun I => ⟨?_,N I,stable I⟩⟩
  have hh := kill I (N I+1) (Nat.le_succ _) _ (herr (N I))
  rw [map_mul,map_inv,mul_inv_eq_one] at hh
  simpa only [conjugateProduct,map_mul,map_inv,u,v] using hh

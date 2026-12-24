import OMAReductions.R_Green26_green_26_variants_open_R2
-- Problem: Green26.green_26.variants.open (Green's Open Problem 26, variant: cube covers of F_p^n)
-- Step Green26.green_26.variants.open.R2.H2: the counting form (k = 1) for p % 4 = 3.
-- Vendored proved root body (proofs/Green26.green_26.variants.open.lean, solved 30 pts, PR 299398): its
-- theorem is `∀ p [Fact p.Prime], ∃ C, ∀ n A, (∀ i, IsCube (A i)) → ∑ i, A i = univ`; with t := C and k := 1 the
-- step's `Nat.card (𝔽 p n) ≤ 1 * (∑ i, A i).ncard` is that covering equality restricted by p % 4.

-- Credit: @LearnChtholly
-- Proof of Green Open Problem 26 for all prime fields with C(p) = 2p - 2
-- via a weighted Koszul complex over square-zero algebras.

noncomputable section

open scoped BigOperators Classical Matrix Pointwise

namespace z145
structure z1 (R : Type*) (m : ℕ) where
  coeff : Finset (Fin m) → R
lemma z1.ext {R : Type*} {m : ℕ} {a b : z1 R m} (h : ∀ S, a.coeff S = b.coeff S) : a = b := by
  cases a; cases b; congr; funext S; exact h S
namespace z1
section CommRing
variable {R : Type*} [CommRing R] {m : ℕ}
instance : Zero (z1 R m) := ⟨⟨fun _ => 0⟩⟩
instance : One (z1 R m) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance : Add (z1 R m) := ⟨fun a b => ⟨fun S => a.coeff S + b.coeff S⟩⟩
instance : Neg (z1 R m) := ⟨fun a => ⟨fun S => -a.coeff S⟩⟩
instance : Sub (z1 R m) := ⟨fun a b => ⟨fun S => a.coeff S - b.coeff S⟩⟩
instance : SMul R (z1 R m) := ⟨fun r a => ⟨fun S => r * a.coeff S⟩⟩
instance : Mul (z1 R m) :=
  ⟨fun a b => ⟨fun S => ∑ I ∈ S.powerset, a.coeff I * b.coeff (S \ I)⟩⟩
@[simp] lemma zero_coeff (S : Finset (Fin m)) : (0 : z1 R m).coeff S = 0 := rfl
@[simp] lemma one_coeff (S : Finset (Fin m)) :
    (1 : z1 R m).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff (a b : z1 R m) (S : Finset (Fin m)) :
    (a + b).coeff S = a.coeff S + b.coeff S := rfl
@[simp] lemma neg_coeff (a : z1 R m) (S : Finset (Fin m)) :
    (-a).coeff S = -a.coeff S := rfl
@[simp] lemma sub_coeff (a b : z1 R m) (S : Finset (Fin m)) :
    (a - b).coeff S = a.coeff S - b.coeff S := rfl
@[simp] lemma z76 (r : R) (a : z1 R m) (S : Finset (Fin m)) :
    (r • a).coeff S = r * a.coeff S := rfl
lemma mul_coeff (a b : z1 R m) (S : Finset (Fin m)) :
    (a * b).coeff S = ∑ I ∈ S.powerset, a.coeff I * b.coeff (S \ I) := rfl
private lemma mul_assoc_aux (a b c : z1 R m) : (a * b) * c = a * (b * c) := by
  apply z1.ext; intro S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x ∈ S.powerset, ∑ i ∈ x.powerset, a.coeff i * b.coeff (x \ i) * c.coeff (S \ x)
      = ∑ p ∈ S.powerset.sigma (fun x => x.powerset),
          a.coeff p.2 * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1) :=
        Finset.sum_sigma' S.powerset (fun x => x.powerset)
          (fun x i => a.coeff i * b.coeff (x \ i) * c.coeff (S \ x))
    _ = ∑ q ∈ S.powerset.sigma (fun x => (S \ x).powerset),
          a.coeff q.1 * (b.coeff q.2 * c.coeff ((S \ q.1) \ q.2)) := by
        refine Finset.sum_nbij'
          (fun p : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          (fun q : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨q.1 ∪ q.2, q.1⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl I)⟩
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          exact Sigma.ext (Finset.union_sdiff_of_subset h.2) (heq_of_eq rfl)
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hdisj : Disjoint I K := Disjoint.mono_right h.2 disjoint_sdiff_self_right
          exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hsdiff : (S \ I) \ (J \ I) = S \ J := by
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hxS, hxI⟩, hnot⟩
              exact ⟨hxS, fun hxJ => hnot ⟨hxJ, hxI⟩⟩
            · rintro ⟨hxS, hxJ⟩
              exact ⟨⟨hxS, fun hxI => hxJ (h.2 hxI)⟩, fun h' => hxJ h'.1⟩
          rw [hsdiff, mul_assoc]
    _ = ∑ x ∈ S.powerset, ∑ i ∈ (S \ x).powerset,
          a.coeff x * (b.coeff i * c.coeff ((S \ x) \ i)) :=
        (Finset.sum_sigma' S.powerset (fun x => (S \ x).powerset)
          (fun x i => a.coeff x * (b.coeff i * c.coeff ((S \ x) \ i)))).symm
private lemma mul_comm_aux (a b : z1 R m) : a * b = b * a := by
  apply z1.ext; intro S
  simp only [mul_coeff]
  refine Finset.sum_nbij' (fun I => S \ I) (fun I => S \ I) ?_ ?_ ?_ ?_ ?_
  · intro I _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro I _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro I hI; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
  · intro I hI; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
  · intro I hI
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI), mul_comm]
private lemma one_mul_aux (a : z1 R m) : (1 : z1 R m) * a = a := by
  apply z1.ext; intro S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro I _ hI; simp [hI]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
instance : CommRing (z1 R m) where
  add_assoc a b c := by apply z1.ext; intro S; exact add_assoc _ _ _
  zero_add a := by apply z1.ext; intro S; exact zero_add _
  add_zero a := by apply z1.ext; intro S; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply z1.ext; intro S; exact neg_add_cancel _
  add_comm a b := by apply z1.ext; intro S; exact add_comm _ _
  sub_eq_add_neg a b := by apply z1.ext; intro S; exact sub_eq_add_neg _ _
  left_distrib a b c := by
    apply z1.ext; intro S; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply z1.ext; intro S; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by apply z1.ext; intro S; simp [mul_coeff]
  mul_zero a := by apply z1.ext; intro S; simp [mul_coeff]
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one a := by rw [mul_comm_aux, one_mul_aux]
  mul_comm := mul_comm_aux
def z302 : R →+* z1 R m where
  toFun r := r • 1
  map_one' := by apply z1.ext; intro S; simp
  map_mul' r s := by
    apply z1.ext; intro S; simp only [z76, one_coeff, mul_coeff]
    rw [Finset.sum_eq_single ∅]
    · by_cases h : S = ∅ <;> simp [h]
    · intro I _ hI; simp [hI]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
  map_zero' := by apply z1.ext; intro S; simp
  map_add' r s := by
    apply z1.ext; intro S; by_cases h : S = ∅ <;> simp [h]
instance : Algebra R (z1 R m) where
  algebraMap := z302
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    apply z1.ext; intro S
    simp only [z76, mul_coeff, z302, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, one_coeff]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro I _ hI; simp [hI]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
@[simp] lemma algebraMap_coeff (r : R) (S : Finset (Fin m)) :
    (algebraMap R (z1 R m) r).coeff S = if S = ∅ then r else 0 := by
  change (r • (1 : z1 R m)).coeff S = _
  by_cases h : S = ∅ <;> simp [h]
@[simp] lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → z1 R m) (S : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_coeff, ih, Finset.sum_insert ha]
def map {S : Type*} [CommRing S] (φ : R →+* S) : z1 R m →+* z1 S m where
  toFun a := ⟨fun I => φ (a.coeff I)⟩
  map_one' := by apply z1.ext; intro I; by_cases h : I = ∅ <;> simp [h]
  map_mul' a b := by apply z1.ext; intro I; simp [mul_coeff, map_sum, map_mul]
  map_zero' := by apply z1.ext; intro I; simp
  map_add' a b := by apply z1.ext; intro I; simp
@[simp] lemma map_coeff {S : Type*} [CommRing S] (φ : R →+* S)
    (a : z1 R m) (I : Finset (Fin m)) :
    (map φ a).coeff I = φ (a.coeff I) := rfl
def monom (I : Finset (Fin m)) : z1 R m :=
  ⟨fun J => if J = I then 1 else 0⟩
@[simp] lemma z227 (I J : Finset (Fin m)) :
    (monom I : z1 R m).coeff J = if J = I then 1 else 0 := rfl
@[simp] lemma monom_empty : (monom ∅ : z1 R m) = 1 := by
  apply z1.ext; intro J; simp
lemma z252 (I J : Finset (Fin m)) :
    (monom I : z1 R m) * monom J = if Disjoint I J then monom (I ∪ J) else 0 := by
  apply z1.ext; intro S
  simp only [mul_coeff, z227]
  by_cases hIJ : Disjoint I J
  · rw [if_pos hIJ, z227]
    by_cases hS : S = I ∪ J
    · subst hS
      rw [if_pos rfl, Finset.sum_eq_single I]
      · simp [Finset.union_sdiff_cancel_left hIJ]
      · intro K _ hK; simp [hK]
      · intro h; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) h
    · rw [if_neg hS]
      refine Finset.sum_eq_zero fun K hK => ?_
      by_cases hKI : K = I
      · subst hKI
        have hne : S \ K ≠ J := by
          intro heq
          apply hS
          rw [← heq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hK)]
        simp [hne]
      · simp [hKI]
  · rw [if_neg hIJ, zero_coeff]
    refine Finset.sum_eq_zero fun K hK => ?_
    by_cases hKI : K = I
    · subst hKI
      have hne : S \ K ≠ J := by
        intro heq
        apply hIJ
        rw [← heq]
        exact disjoint_sdiff_self_right
      simp [hne]
    · simp [hKI]
def var (k : Fin m) : z1 R m := monom {k}
@[simp] lemma var_coeff (k : Fin m) (S : Finset (Fin m)) :
    (var k : z1 R m).coeff S = if S = {k} then 1 else 0 := rfl
@[simp] lemma var_mul_self (k : Fin m) : (var k : z1 R m) * var k = 0 := by
  simp [var, z252]
@[simp] lemma var_sq (k : Fin m) : (var k : z1 R m) ^ 2 = 0 := by
  rw [sq, var_mul_self]
lemma prod_var (I : Finset (Fin m)) : ∏ k ∈ I, (var k : z1 R m) = monom I := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, var, z252]
      have hdisj : Disjoint ({a} : Finset (Fin m)) s := Finset.disjoint_singleton_left.mpr ha
      rw [if_pos hdisj, Finset.singleton_union]
def z3 (v : Fin m → R) : z1 R m :=
  ∑ k : Fin m, v k • var k
lemma z93 (v : Fin m → R) (S : Finset (Fin m)) :
    (z3 v).coeff S = ∑ k : Fin m, if S = {k} then v k else 0 := by
  simp [z3]
@[simp] lemma z24 (v : Fin m → R) (k : Fin m) :
    (z3 v).coeff {k} = v k := by
  rw [z93, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ k) h
lemma z7 (v : Fin m → R) {S : Finset (Fin m)} (hS : S.card ≠ 1) :
    (z3 v).coeff S = 0 := by
  rw [z93]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : S ≠ {k} := fun h => hS (by rw [h, Finset.card_singleton])
  simp [hne]
lemma z92 {S : Type*} [CommRing S] (φ : R →+* S) (v : Fin m → R) :
    map φ (z3 v) = z3 (fun k => φ (v k)) := by
  apply z1.ext; intro I
  simp only [map_coeff, z93, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
lemma linForm_add (u v : Fin m → R) : z3 (u + v) = z3 u + z3 v := by
  apply z1.ext; intro I
  simp only [z93, add_coeff, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
lemma linForm_smul (r : R) (v : Fin m → R) : z3 (r • v) = r • z3 v := by
  apply z1.ext; intro I
  simp only [z93, z76, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
lemma linForm_sum {ι : Type*} (s : Finset ι) (f : ι → Fin m → R) :
    z3 (∑ i ∈ s, f i) = ∑ i ∈ s, z3 (f i) := by
  induction s using Finset.induction_on with
  | empty => apply z1.ext; intro I; simp [z93]
  | insert a s ha ih => rw [Finset.sum_insert ha, linForm_add, ih, Finset.sum_insert ha]
def z14 (e : ℕ) (a : z1 R m) : Prop :=
  ∀ S : Finset (Fin m), S.card ≠ e → a.coeff S = 0
lemma z14.zero (e : ℕ) : z14 e (0 : z1 R m) := fun _ _ => rfl
lemma z14.one : z14 0 (1 : z1 R m) := fun S hS => by
  simp [Finset.card_eq_zero.not.mp hS]
lemma z14.add {e} {a b : z1 R m} (ha : z14 e a) (hb : z14 e b) :
    z14 e (a + b) := fun S hS => by simp [ha S hS, hb S hS]
lemma z14.neg {e} {a : z1 R m} (ha : z14 e a) :
    z14 e (-a) := fun S hS => by simp [ha S hS]
lemma z14.smul {e} (r : R) {a : z1 R m} (ha : z14 e a) :
    z14 e (r • a) := fun S hS => by simp [ha S hS]
lemma z14.z3 (v : Fin m → R) : z14 1 (z3 v) :=
  fun _ hS => z7 v hS
lemma z14.mul {e₁ e₂} {a b : z1 R m} (ha : z14 e₁ a) (hb : z14 e₂ b) :
    z14 (e₁ + e₂) (a * b) := by
  intro S hS
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun I hI => ?_
  have hsub := Finset.mem_powerset.mp hI
  by_cases h1 : I.card = e₁
  · have h2 : (S \ I).card ≠ e₂ := by
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rw [hb _ h2, mul_zero]
  · rw [ha _ h1, zero_mul]
lemma z14.pow {e} {a : z1 R m} (ha : z14 e a) :
    ∀ k : ℕ, z14 (k * e) (a ^ k)
  | 0 => by simpa using z14.one
  | k + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact (ha.pow k).mul ha
lemma z42 (v : Fin m → R) :
    ∀ (k : ℕ) (S : Finset (Fin m)),
      ((z3 v) ^ k).coeff S = if S.card = k then (k.factorial : R) * ∏ a ∈ S, v a else 0
  | 0, S => by
      simp only [pow_zero, one_coeff, Nat.factorial_zero, Nat.cast_one, one_mul]
      by_cases h : S = ∅
      · subst h; simp
      · have hne : S.card ≠ 0 := Finset.card_eq_zero.not.mpr h
        simp [h, hne]
  | k + 1, S => by
      rw [pow_succ, mul_coeff]
      by_cases hS : S.card = k + 1
      · rw [if_pos hS]
        have hsub : S.image (fun a => S.erase a) ⊆ S.powerset := by
          intro I hI
          rcases Finset.mem_image.mp hI with ⟨a, _, rfl⟩
          exact Finset.mem_powerset.mpr (Finset.erase_subset a S)
        have hsum_eq :
            ∑ I ∈ S.powerset, ((z3 v) ^ k).coeff I * (z3 v).coeff (S \ I) =
            ∑ I ∈ S.image (fun a => S.erase a),
              ((z3 v) ^ k).coeff I * (z3 v).coeff (S \ I) := by
          symm
          refine Finset.sum_subset hsub fun I hI hnot => ?_
          by_cases h1 : (S \ I).card = 1
          · exfalso
            obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
            have haS : a ∈ S := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
            have hIeq : I = S.erase a := by
              ext b
              simp only [Finset.mem_erase]
              constructor
              · intro hb
                refine ⟨fun hba => ?_, Finset.mem_powerset.mp hI hb⟩
                subst hba
                exact (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self b)).2 hb
              · rintro ⟨hba, hbS⟩
                by_contra hbI
                have hmem : b ∈ S \ I := Finset.mem_sdiff.mpr ⟨hbS, hbI⟩
                rw [ha_eq, Finset.mem_singleton] at hmem
                exact hba hmem
            exact hnot (Finset.mem_image.mpr ⟨a, haS, hIeq.symm⟩)
          · rw [z7 v h1, mul_zero]
        rw [hsum_eq, Finset.sum_image]
        · have hterm : ∀ a ∈ S,
              ((z3 v) ^ k).coeff (S.erase a) * (z3 v).coeff (S \ S.erase a) =
              (k.factorial : R) * ∏ b ∈ S, v b := by
            intro a ha
            have hsdiff : S \ S.erase a = {a} := by
              ext b
              simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · rintro ⟨hbS, hnot⟩
                by_contra hne
                exact hnot ⟨hne, hbS⟩
              · rintro rfl
                exact ⟨ha, fun h => h.1 rfl⟩
            have hcard : (S.erase a).card = k := by
              rw [Finset.card_erase_of_mem ha, hS]; omega
            rw [hsdiff, z42 v k (S.erase a), if_pos hcard, z24,
                mul_assoc, ← Finset.prod_erase_mul S v ha]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS, nsmul_eq_mul,
              Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        · intro a ha b hb heq
          dsimp only at heq
          by_contra hne
          have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩
          rw [heq] at hb_in
          exact (Finset.mem_erase.mp hb_in).1 rfl
      · rw [if_neg hS]
        refine Finset.sum_eq_zero fun I hI => ?_
        rw [z42 v k I]
        by_cases hIcard : I.card = k
        · rw [if_pos hIcard]
          have hne1 : (S \ I).card ≠ 1 := by
            have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hI)
            omega
          rw [z7 v hne1, mul_zero]
        · rw [if_neg hIcard, zero_mul]
lemma z68 {p : ℕ} [CharP R p] (hp : p.Prime) (v : Fin m → R) :
    (z3 v) ^ p = 0 := by
  apply z1.ext; intro S
  rw [z42, zero_coeff]
  split_ifs with hS
  · have hdvd : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, zero_mul]
  · rfl
lemma homog_one_pow_char_eq_zero {p : ℕ} [CharP R p] (hp : p.Prime)
    {u : z1 R m} (hu : z14 1 u) : u ^ p = 0 := by
  have heq : u = z3 (fun k => u.coeff {k}) := by
    apply z1.ext; intro S
    by_cases hS : S.card = 1
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
      simp
    · rw [hu S hS, z7 _ hS]
  rw [heq]
  exact z68 hp _
def toSqZero : MvPolynomial (Fin m) R →ₐ[R] z1 R m :=
  MvPolynomial.aeval (var : Fin m → z1 R m)
@[simp] lemma toSqZero_X (k : Fin m) : toSqZero (MvPolynomial.X k : MvPolynomial (Fin m) R) = var k := by
  simp [toSqZero]
def sqfreeDeg (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  ∑ a ∈ S, Finsupp.single a 1
lemma z71 (S : Finset (Fin m)) (k : Fin m) :
    sqfreeDeg S k = if k ∈ S then 1 else 0 := by
  unfold sqfreeDeg
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hk : k = a
      · subst hk; simp [ha]
      · have hne : a ≠ k := Ne.symm hk
        simp [hk, hne]
lemma toSqZero_monomial (d : Fin m →₀ ℕ) (r : R) :
    toSqZero (MvPolynomial.monomial d r) =
      if ∀ k, d k ≤ 1 then r • monom d.support else 0 := by
  rw [toSqZero, MvPolynomial.aeval_monomial]
  split_ifs with hd
  · rw [← prod_var, Algebra.smul_def]
    congr 1
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hpos : 0 < d k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    have h1 : d k = 1 := by have := hd k; omega
    rw [h1, pow_one]
  · push_neg at hd
    obtain ⟨k, hk⟩ := hd
    have hk_supp : k ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [Finsupp.prod, ← Finset.mul_prod_erase d.support _ hk_supp]
    have hpow0 : (var k : z1 R m) ^ d k = 0 := by
      have : d k = (d k - 2) + 2 := by omega
      rw [this, pow_add, var_sq, mul_zero]
    rw [hpow0, zero_mul, mul_zero]
lemma z203 (P : MvPolynomial (Fin m) R) (S : Finset (Fin m)) :
    (toSqZero P).coeff S = P.coeff (sqfreeDeg S) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
      rw [toSqZero_monomial, MvPolynomial.coeff_monomial]
      by_cases h : d = sqfreeDeg S
      · subst h
        have hle : ∀ k, sqfreeDeg S k ≤ 1 := fun k => by rw [z71]; split_ifs <;> omega
        have hsupp : (sqfreeDeg S).support = S := by
          ext k; simp [Finsupp.mem_support_iff, z71]
        rw [if_pos hle, if_pos rfl, z76, hsupp, z227, if_pos rfl, mul_one]
      · rw [if_neg h]
        split_ifs with hle
        · rw [z76, z227]
          have hne : S ≠ d.support := by
            intro heq
            apply h
            ext k
            rw [z71, heq]
            have := hle k
            by_cases hk : d k = 0
            · have hnot : k ∉ d.support := by simp [Finsupp.mem_support_iff, hk]
              simp [hnot, hk]
            · have hmem : k ∈ d.support := Finsupp.mem_support_iff.mpr hk
              rw [if_pos hmem]; omega
          rw [if_neg hne, mul_zero]
        · rfl
  | add P Q ihP ihQ =>
      rw [map_add, add_coeff, ihP, ihQ]
      exact (congrArg (fun f => f (sqfreeDeg S)) (AddMonoidAlgebra.coeff_add P Q)).symm
lemma toSqZero_linForm (v : Fin m → R) :
    toSqZero (∑ k : Fin m, MvPolynomial.C (v k) * MvPolynomial.X k) = z3 v := by
  simp only [map_sum, map_mul, toSqZero_X, z3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toSqZero, MvPolynomial.aeval_C, ← Algebra.smul_def]
end CommRing
end z1
section Support
variable {K : Type*} [Field K] {m : ℕ}
def vecSupp (v : Fin m → K) : Finset (Fin m) :=
  Finset.univ.filter fun a => v a ≠ 0
def z23 (W : Submodule K (Fin m → K)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ∃ w ∈ W, w a ≠ 0
def z16 (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) : Submodule K (Fin m → K) where
  carrier := {w ∈ U | ∀ a, a ∉ S → w a = 0}
  add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
    ⟨U.add_mem ha hb, fun i hi => by simp [ha' i hi, hb' i hi]⟩
  zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun r _ ⟨ha, ha'⟩ =>
    ⟨U.smul_mem r ha, fun i hi => by simp [ha' i hi]⟩
lemma z118 (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    z16 U S ≤ U := fun _ hw => hw.1
lemma z150 (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    z23 (z16 U S) ⊆ S := by
  intro a ha
  obtain ⟨w, hw, hwa⟩ := (Finset.mem_filter.mp ha).2
  by_contra hnot
  exact hwa (hw.2 a hnot)
lemma z186 {U W : Submodule K (Fin m → K)} (hWU : W ≤ U) :
    W ≤ z16 U (z23 W) := by
  intro w hw
  refine ⟨hWU hw, fun a ha => ?_⟩
  by_contra hne
  exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, w, hw, hne⟩)
def BU (p : ℕ) (U : Submodule K (Fin m → K)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin m) =>
    S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S))
lemma BU_le_set (p : ℕ) (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    BU p U ≤ S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S)) :=
  Finset.inf'_le _ (Finset.mem_univ S)
lemma z163 (p : ℕ) {U W : Submodule K (Fin m → K)} (hWU : W ≤ U) :
    BU p U ≤ (z23 W).card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) := by
  have hle : Module.finrank K W ≤ Module.finrank K (z16 U (z23 W)) :=
    Submodule.finrank_mono (z186 hWU)
  have h1 := BU_le_set p U (z23 W)
  have h2 : Module.finrank K U - Module.finrank K (z16 U (z23 W))
      ≤ Module.finrank K U - Module.finrank K W := Nat.sub_le_sub_left hle _
  have h3 := Nat.mul_le_mul_left (2 * (p - 1)) h2
  omega
lemma z169 (p : ℕ) (U : Submodule K (Fin m → K)) :
    ∃ W ≤ U, (z23 W).card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) = BU p U := by
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun S : Finset (Fin m) =>
      S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S)))
  refine ⟨z16 U S, z118 U S, le_antisymm ?_ (z163 p (z118 U S))⟩
  have hcard : (z23 (z16 U S)).card ≤ S.card :=
    Finset.card_le_card (z150 U S)
  have hBUeq : BU p U = S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (z16 U S)) := hS
  rw [hBUeq]
  omega
lemma BU_le_top (p : ℕ) (U : Submodule K (Fin m → K)) :
    BU p U ≤ 2 * (p - 1) * Module.finrank K U := by
  have h := z163 p (bot_le : (⊥ : Submodule K (Fin m → K)) ≤ U)
  have hsupp : z23 (⊥ : Submodule K (Fin m → K)) = ∅ := by
    ext a; simp [z23]
  rw [hsupp, Finset.card_empty, finrank_bot, Nat.sub_zero, zero_add] at h
  exact h
lemma BU_gt_iff {p : ℕ} (hp : 2 ≤ p) (U : Submodule K (Fin m → K)) :
    2 * (p - 1) * Module.finrank K U < BU p U + p ↔
    ∀ W ≤ U, W ≠ ⊥ → (2 * Module.finrank K W - 1) * (p - 1) ≤ (z23 W).card := by
  constructor
  · intro hBU W hWU hWne
    have h1 := z163 p hWU
    have hw_pos : 1 ≤ Module.finrank K W := by
      have hne0 : Module.finrank K W ≠ 0 := fun hz => hWne (Submodule.finrank_eq_zero.mp hz)
      omega
    have hw_le : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono hWU
    have hmul : 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) +
        2 * (p - 1) * Module.finrank K W = 2 * (p - 1) * Module.finrank K U := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hw_le]
    have hmul2 : (2 * Module.finrank K W - 1) * (p - 1) + (p - 1)
        = 2 * (p - 1) * Module.finrank K W := by
      zify [hw_pos, show 1 ≤ p by omega, show 1 ≤ 2 * Module.finrank K W by omega]
      ring
    omega
  · intro hcond
    obtain ⟨W, hWU, hWeq⟩ := z169 p U
    rw [← hWeq]
    by_cases hW : W = ⊥
    · subst hW
      have hsupp : z23 (⊥ : Submodule K (Fin m → K)) = ∅ := by
        ext a; simp [z23]
      rw [hsupp, Finset.card_empty, finrank_bot, Nat.sub_zero, zero_add]
      omega
    · have hc := hcond W hWU hW
      have hw_pos : 1 ≤ Module.finrank K W := by
        have hne0 : Module.finrank K W ≠ 0 := fun hz => hW (Submodule.finrank_eq_zero.mp hz)
        omega
      have hw_le : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono hWU
      have hmul : 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) +
          2 * (p - 1) * Module.finrank K W = 2 * (p - 1) * Module.finrank K U := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hw_le]
      have hmul2 : (2 * Module.finrank K W - 1) * (p - 1) + (p - 1)
          = 2 * (p - 1) * Module.finrank K W := by
        zify [hw_pos, show 1 ≤ p by omega, show 1 ≤ 2 * Module.finrank K W by omega]
        ring
      omega
private lemma z176 {F : Type*} [Field F] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) F) :
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) M
      (0 : Matrix (Fin c) (Fin r) F) (0 : Matrix (Fin c) (Fin c) F)).rank = M.rank := by
  let A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) F :=
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) M
      (0 : Matrix (Fin c) (Fin r) F) (0 : Matrix (Fin c) (Fin c) F)
  let emb : (Fin r → F) →ₗ[F] (Fin r ⊕ Fin c → F) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin c) F F).symm.toLinearMap ∘ₗ
      LinearMap.inl F (Fin r → F) (Fin c → F)
  have hemb_apply : ∀ (v : Fin r → F) (i : Fin r ⊕ Fin c),
      emb v i = Sum.elim v 0 i := by
    intro v i; cases i <;> rfl
  have hrange : LinearMap.range A.mulVecLin = Submodule.map emb (LinearMap.range M.mulVecLin) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨M.mulVec (x ∘ Sum.inr), ⟨x ∘ Sum.inr, rfl⟩, ?_⟩
      ext i
      rw [hemb_apply]
      cases i with
      | inl a => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
      | inr b => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨Sum.elim 0 z, ?_⟩
      ext i
      rw [hemb_apply]
      cases i with
      | inl a => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
      | inr b => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have hinj : Function.Injective emb := by
    intro a b hab
    ext i
    have h := congrFun hab (Sum.inl i)
    simpa [hemb_apply] using h
  change Module.finrank F (LinearMap.range A.mulVecLin) =
    Module.finrank F (LinearMap.range M.mulVecLin)
  rw [hrange]
  have hdom : LinearMap.range (emb.domRestrict (LinearMap.range M.mulVecLin)) =
      Submodule.map emb (LinearMap.range M.mulVecLin) := by
    ext v; simp [Submodule.mem_map]
  rw [← hdom]
  exact (LinearEquiv.ofInjective (emb.domRestrict (LinearMap.range M.mulVecLin))
    (fun a b h => Subtype.ext (hinj h))).finrank_eq.symm
private lemma z253 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K₁) :
    (A.map φ).rank = A.rank := by
  obtain ⟨V, U, e, hV, hU, hform⟩ := Matrix.exists_rank_normal_form A
  have hVdet : IsUnit (V.map φ).det := by
    have h : (V.map φ).det = φ V.det := by simpa using (φ.map_det V).symm
    rw [h]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV).map φ
  have hUdet : IsUnit (U.map φ).det := by
    have h : (U.map φ).det = φ U.det := by simpa using (φ.map_det U).symm
    rw [h]
    exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map φ
  have hmap_form : (V.map φ) * (A.map φ) * (U.map φ) =
      (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K₂) 0 0 0).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hform]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    cases e i <;> cases e j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hr1 : (A.map φ).rank = ((V.map φ) * (A.map φ) * (U.map φ)).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (U.map φ) ((V.map φ) * (A.map φ)) hUdet,
        Matrix.rank_mul_eq_right_of_isUnit_det (V.map φ) (A.map φ) hVdet]
  rw [hr1, hmap_form, Matrix.rank_submatrix _ e e]
  have hdiag : (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K₂)
      (0 : Matrix (Fin A.rank) (Fin (Fintype.card ι - A.rank)) K₂) 0 0) =
      Matrix.diagonal (Sum.elim (fun _ => (1 : K₂)) (fun _ => 0)) := by
    ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.diagonal, Matrix.one_apply]
  rw [hdiag, Matrix.rank_diagonal]
  have heq : Fintype.card {i : Fin A.rank ⊕ Fin (Fintype.card ι - A.rank) //
      Sum.elim (fun _ => (1 : K₂)) (fun _ => 0) i ≠ 0} = Fintype.card (Fin A.rank) := by
    refine Fintype.card_congr
      { toFun := fun x => match x with
          | ⟨Sum.inl a, _⟩ => a
          | ⟨Sum.inr _, h⟩ => absurd rfl h
        invFun := fun a => ⟨Sum.inl a, one_ne_zero⟩
        left_inv := fun x => match x with
          | ⟨Sum.inl _, _⟩ => rfl
          | ⟨Sum.inr _, h⟩ => absurd rfl h
        right_inv := fun _ => rfl }
  simpa using heq
lemma z81 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {r c : ℕ} (M : Matrix (Fin r) (Fin c) K₁) :
    (M.map φ).rank = M.rank := by
  let A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) K₁ :=
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K₁) M
      (0 : Matrix (Fin c) (Fin r) K₁) (0 : Matrix (Fin c) (Fin c) K₁)
  have hAmap : A.map φ = Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K₂) (M.map φ)
      (0 : Matrix (Fin c) (Fin r) K₂) (0 : Matrix (Fin c) (Fin c) K₂) := by
    ext i j; cases i <;> cases j <;> simp [A, Matrix.fromBlocks]
  rw [← z176 (M.map φ), ← hAmap, z253 φ A, z176]
def z11 {F : Type*} [Field F] {n m : ℕ} (M : Matrix (Fin n) (Fin m) F) :
    Submodule F (Fin m → F) :=
  Submodule.span F (Set.range fun i : Fin n => fun a : Fin m => M i a)
lemma z97 {F : Type*} [Field F] {n m : ℕ} (M : Matrix (Fin n) (Fin m) F) :
    Module.finrank F (z11 M) = M.rank := by
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  rfl
lemma z38 {F : Type*} [Field F] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) F) (hli : LinearIndependent F (fun i : Fin n => fun a : Fin m => M i a))
    (S : Finset (Fin m)) :
    Module.finrank F (z16 (z11 M) S) +
      (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then 0 else M i a).rank = n := by
  let f : (Fin n → F) →ₗ[F] (Fin m → F) := Mᵀ.mulVecLin
  have hf_apply : ∀ c a, f c a = ∑ i : Fin n, M i a * c i := by
    intro c a; simp [f, Matrix.vecMul, dotProduct, mul_comm]
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ i : Fin n, c i • (fun a => M i a) = 0 := by
      ext a
      have ha := congrFun hc a
      rw [hf_apply] at ha
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using ha
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum)
  let M' : Matrix (Fin n) (Fin m) F := Matrix.of fun i a => if a ∈ S then 0 else M i a
  let g : (Fin n → F) →ₗ[F] (Fin m → F) := M'ᵀ.mulVecLin
  have hg_apply : ∀ c a, g c a = if a ∈ S then 0 else f c a := by
    intro c a
    simp only [g, M', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, hf_apply]
    split_ifs <;> simp
  have hmap_ker : Submodule.map f (LinearMap.ker g) = z16 (z11 M) S := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, fun a ha => ?_⟩
      · have hlin : f c = ∑ i : Fin n, c i • (fun a => M i a) := by
          ext a; rw [hf_apply]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hlin]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · have ha' := congrFun hc a
        rw [hg_apply, if_neg ha] at ha'
        exact ha'
    · rintro ⟨hvU, hvS⟩
      rw [z11, Submodule.mem_span_range_iff_exists_fun] at hvU
      obtain ⟨c, rfl⟩ := hvU
      refine ⟨c, ?_, ?_⟩
      · ext a
        rw [hg_apply]
        split_ifs with ha
        · rfl
        · have h1 := hvS a ha
          rw [hf_apply]
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
      · ext a; rw [hf_apply]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hfin1 : Module.finrank F (z16 (z11 M) S) = Module.finrank F (LinearMap.ker g) := by
    rw [← hmap_ker]
    have hdom : LinearMap.range (f.domRestrict (LinearMap.ker g)) =
        Submodule.map f (LinearMap.ker g) := by
      ext v; simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (f.domRestrict (LinearMap.ker g))
      (fun a b h => Subtype.ext (hf_inj h))).finrank_eq.symm
  have hfin2 : Module.finrank F (LinearMap.range g) = M'.rank := by
    rw [← Matrix.rank_transpose]; rfl
  have hnull := LinearMap.finrank_range_add_finrank_ker g
  rw [Module.finrank_fin_fun] at hnull
  rw [hfin1, ← hfin2]
  omega
lemma z114 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) K₁)
    (hli : LinearIndependent K₁ (fun i : Fin n => fun a : Fin m => M i a)) :
    LinearIndependent K₂ (fun i : Fin n => fun a : Fin m => (M.map φ) i a) := by
  have hrank : M.rank = n := by
    rw [← z97, z11, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank₂ : (M.map φ).rank = n := by rw [z81, hrank]
  let f : (Fin n → K₂) →ₗ[K₂] (Fin m → K₂) := (M.map φ)ᵀ.mulVecLin
  have hrange : Module.finrank K₂ (LinearMap.range f) = n := by
    change ((M.map φ)ᵀ).rank = n
    rw [Matrix.rank_transpose, hrank₂]
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, Module.finrank_fin_fun] at hnull
  have hker0 : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfc : f c = 0 := by
    ext a
    have ha := congrFun hc a
    simpa [f, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
  have hmem : c ∈ LinearMap.ker f := hfc
  rw [hker0, Submodule.mem_bot] at hmem
  exact fun i => congrFun hmem i
lemma z303 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    (p : ℕ) {n m : ℕ} (M : Matrix (Fin n) (Fin m) K₁)
    (hli : LinearIndependent K₁ (fun i : Fin n => fun a : Fin m => M i a)) :
    BU p (z11 (M.map φ)) = BU p (z11 M) := by
  have hli₂ := z114 φ M hli
  have hrank : M.rank = n := by
    rw [← z97, z11, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank₂ : (M.map φ).rank = n := by rw [z81, hrank]
  unfold BU
  congr 1
  ext S
  have h1 := z38 M hli S
  have h2 := z38 (M.map φ) hli₂ S
  have hM'eq : (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K₂) else (M.map φ) i a) =
      (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K₁) else M i a).map φ := by
    ext i a; simp only [Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp
  rw [hM'eq, z81] at h2
  have heq : Module.finrank K₂ (z16 (z11 (M.map φ)) S) =
      Module.finrank K₁ (z16 (z11 M) S) := by omega
  rw [z97, z97, hrank, hrank₂, heq]
end Support

abbrev z0 (R : Type*) (m n : ℕ) := Finset (Fin m) × Finset (Fin n) → R
namespace z0
section Basic
variable {R : Type*} [CommRing R] {m n : ℕ}
def mulA (a : z1 R m) (x : z0 R m n) : z0 R m n :=
  fun p => ∑ J ∈ p.1.powerset, a.coeff J * x (p.1 \ J, p.2)
@[simp] lemma z35 (a : z1 R m) (x : z0 R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    mulA a x (S, I) = ∑ J ∈ S.powerset, a.coeff J * x (S \ J, I) := rfl
lemma z54 (x : z0 R m n) : mulA (0 : z1 R m) x = 0 := by
  ext ⟨S, I⟩; simp
lemma z25 (a : z1 R m) : mulA a (0 : z0 R m n) = 0 := by
  ext ⟨S, I⟩; simp
lemma mulA_one (x : z0 R m n) : mulA (1 : z1 R m) x = x := by
  ext ⟨S, I⟩
  simp only [z35, z1.one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ; simp [hJ]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
lemma z79 (a b : z1 R m) (x : z0 R m n) :
    mulA (a + b) x = mulA a x + mulA b x := by
  ext ⟨S, I⟩; simp [add_mul, Finset.sum_add_distrib]
lemma z36 (a : z1 R m) (x y : z0 R m n) :
    mulA a (x + y) = mulA a x + mulA a y := by
  ext ⟨S, I⟩; simp [mul_add, Finset.sum_add_distrib]
lemma z102 (r : R) (a : z1 R m) (x : z0 R m n) :
    mulA (r • a) x = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_assoc]
lemma z89 (a : z1 R m) (r : R) (x : z0 R m n) :
    mulA a (r • x) = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_left_comm]
lemma mulA_mul (a b : z1 R m) (x : z0 R m n) :
    mulA (a * b) x = mulA a (mulA b x) := by
  ext ⟨S, L⟩
  simp only [z35, z1.mul_coeff, Finset.sum_mul, Finset.mul_sum]
  calc ∑ y ∈ S.powerset, ∑ i ∈ y.powerset, a.coeff i * b.coeff (y \ i) * x (S \ y, L)
      = ∑ p ∈ S.powerset.sigma (fun y => y.powerset),
          a.coeff p.2 * b.coeff (p.1 \ p.2) * x (S \ p.1, L) :=
        Finset.sum_sigma' S.powerset (fun y => y.powerset)
          (fun y i => a.coeff i * b.coeff (y \ i) * x (S \ y, L))
    _ = ∑ q ∈ S.powerset.sigma (fun y => (S \ y).powerset),
          a.coeff q.1 * (b.coeff q.2 * x ((S \ q.1) \ q.2, L)) := by
        refine Finset.sum_nbij'
          (fun p : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          (fun q : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨q.1 ∪ q.2, q.1⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl I)⟩
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          exact Sigma.ext (Finset.union_sdiff_of_subset h.2) (heq_of_eq rfl)
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hdisj : Disjoint I K := Disjoint.mono_right h.2 disjoint_sdiff_self_right
          exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hsdiff : (S \ I) \ (J \ I) = S \ J := by
            ext k
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hkS, hkI⟩, hnot⟩
              exact ⟨hkS, fun hkJ => hnot ⟨hkJ, hkI⟩⟩
            · rintro ⟨hkS, hkJ⟩
              exact ⟨⟨hkS, fun hkI => hkJ (h.2 hkI)⟩, fun h' => hkJ h'.1⟩
          rw [hsdiff, mul_assoc]
    _ = ∑ y ∈ S.powerset, ∑ i ∈ (S \ y).powerset,
          a.coeff y * (b.coeff i * x ((S \ y) \ i, L)) :=
        (Finset.sum_sigma' S.powerset (fun y => (S \ y).powerset)
          (fun y i => a.coeff y * (b.coeff i * x ((S \ y) \ i, L)))).symm
def mulALin (a : z1 R m) : z0 R m n →ₗ[R] z0 R m n where
  toFun := mulA a
  map_add' := z36 a
  map_smul' := z89 a
@[simp] lemma z80 (a : z1 R m) (x : z0 R m n) :
    mulALin a x = mulA a x := rfl
def extSign (i : Fin n) (I : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ (I.filter (· < i)).card
lemma extSign_sq (i : Fin n) (I : Finset (Fin n)) : extSign i I * extSign i I = 1 := by
  simp [extSign, ← pow_add, ← two_mul, pow_mul]
lemma z283 (i : Fin n) (I : Finset (Fin n)) :
    extSign i (insert i I) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩
lemma z296 (i : Fin n) (I : Finset (Fin n)) :
    extSign i (I.erase i) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt hlt, hk⟩, hlt⟩
lemma z155 {i j : Fin n} (hij : i < j) (I : Finset (Fin n)) :
    extSign i (insert j I) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd (lt_trans hij hlt) (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩
lemma z113 {i j : Fin n} (hji : j < i) {I : Finset (Fin n)} (hj : j ∉ I) :
    extSign i (insert j I) = -extSign i I := by
  unfold extSign
  have hfilt : (insert j I).filter (· < i) = insert j (I.filter (· < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hlt⟩
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨Or.inl rfl, hji⟩
      · exact ⟨Or.inr hk, hlt⟩
  have hnot : j ∉ I.filter (· < i) := fun h => hj (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring
lemma z174 {i j : Fin n} (hij : i < j) (I : Finset (Fin n)) :
    extSign i (I.erase j) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt hij), hk⟩, hlt⟩
lemma z175 {i j : Fin n} (hji : j < i) {I : Finset (Fin n)} (hj : j ∈ I) :
    extSign i (I.erase j) = -extSign i I := by
  have h1 := z113 hji (Finset.notMem_erase j I)
  rw [Finset.insert_erase hj] at h1
  omega
def eps (i : Fin n) : z0 R m n →ₗ[R] z0 R m n where
  toFun x p := if i ∈ p.2 then (extSign i p.2 : R) * x (p.1, p.2.erase i) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
def iota (i : Fin n) : z0 R m n →ₗ[R] z0 R m n where
  toFun x p := if i ∉ p.2 then (extSign i p.2 : R) * x (p.1, insert i p.2) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
@[simp] lemma eps_apply (i : Fin n) (x : z0 R m n) (S : Finset (Fin m)) (I : Finset (Fin n)) :
    eps i x (S, I) = if i ∈ I then (extSign i I : R) * x (S, I.erase i) else 0 := rfl
@[simp] lemma z52 (i : Fin n) (x : z0 R m n) (S : Finset (Fin m)) (I : Finset (Fin n)) :
    iota i x (S, I) = if i ∉ I then (extSign i I : R) * x (S, insert i I) else 0 := rfl
lemma eps_mulA (i : Fin n) (a : z1 R m) (x : z0 R m n) :
    eps i (mulA a x) = mulA a (eps i x) := by
  ext ⟨S, I⟩
  simp only [eps_apply, z35]
  split_ifs with hi
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp
lemma iota_mulA (i : Fin n) (a : z1 R m) (x : z0 R m n) :
    iota i (mulA a x) = mulA a (iota i x) := by
  ext ⟨S, I⟩
  simp only [z52, z35]
  by_cases hi : i ∉ I
  · simp only [if_pos hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp [hi]
lemma eps_self (i : Fin n) (x : z0 R m n) : eps i (eps i x) = 0 := by
  ext ⟨S, I⟩; simp
lemma iota_self (i : Fin n) (x : z0 R m n) : iota i (iota i x) = 0 := by
  ext ⟨S, I⟩; simp
lemma z259 (i j : Fin n) (x : z0 R m n) :
    eps i (eps j x) + eps j (eps i x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, eps_apply]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
      have hi' : i ∈ I.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z175 hij hi, z174 hij I, Finset.erase_right_comm]
      push_cast; ring
    · simp
    · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hj⟩
      have hi' : i ∈ I.erase j := Finset.mem_erase.mpr ⟨ne_of_gt hji, hi⟩
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z174 hji I, z175 hji hj, Finset.erase_right_comm]
      push_cast; ring
  · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    simp [hi, hj, hj']
  · have hi' : i ∉ I.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    simp [hi, hj, hi']
  · simp [hi, hj]
lemma z139 (i j : Fin n) (x : z0 R m n) :
    iota i (iota j x) + iota j (iota i x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, z52]
  by_cases hi : i ∉ I <;> by_cases hj : j ∉ I
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hj' : j ∉ insert i I := by simp [ne_of_gt hij, hj]
      have hi' : i ∉ insert j I := by simp [ne_of_lt hij, hi]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z113 hij hi, z155 hij I, Finset.insert_comm]
      push_cast; ring
    · simp
    · have hj' : j ∉ insert i I := by simp [ne_of_lt hji, hj]
      have hi' : i ∉ insert j I := by simp [ne_of_gt hji, hi]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi',
          z155 hji I, z113 hji hj, Finset.insert_comm]
      push_cast; ring
  · push_neg at hj
    have hj' : j ∈ insert i I := Finset.mem_insert_of_mem hj
    simp [hi, hj, hj']
  · push_neg at hi
    have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
    simp [hi, hj, hi']
  · simp [hi, hj]
lemma z53 (i j : Fin n) (x : z0 R m n) :
    eps i (iota j x) + iota j (eps i x) = if i = j then x else 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, eps_apply, z52]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [if_neg (ne_of_lt hij), Pi.zero_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∉ I
    · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
      have hcomm : insert j (I.erase i) = (insert j I).erase i := by
        rw [Finset.erase_insert_of_ne (ne_of_gt hij)]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', hcomm,
          z175 hij hi, z155 hij I]
      push_cast; ring
    · push_neg at hj
      have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
      simp [hi, hj, hj']
    · have hi' : i ∉ insert j I := by simp [ne_of_lt hij, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]
  · rw [if_pos rfl]
    by_cases hi : i ∈ I
    · have hnot : i ∉ I.erase i := Finset.notMem_erase i I
      rw [if_pos hi, if_pos hnot, if_neg (not_not.mpr hi), add_zero,
          z296, Finset.insert_erase hi, ← mul_assoc]
      have hsq : ((extSign i I : R) * (extSign i I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
    · have hmem : i ∈ insert i I := Finset.mem_insert_self i I
      rw [if_neg hi, if_pos hi, if_pos hmem, zero_add,
          z283, Finset.erase_insert hi, ← mul_assoc]
      have hsq : ((extSign i I : R) * (extSign i I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
  · rw [if_neg (ne_of_gt hji), Pi.zero_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∉ I
    · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
      have hcomm : insert j (I.erase i) = (insert j I).erase i := by
        rw [Finset.erase_insert_of_ne (ne_of_lt hji)]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', hcomm,
          z174 hji I, z113 hji hj]
      push_cast; ring
    · push_neg at hj
      have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hj⟩
      simp [hi, hj, hj']
    · have hi' : i ∉ insert j I := by simp [ne_of_gt hji, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]
lemma z202 (i j k : Fin n) (x : z0 R m n) :
    iota i (iota j (eps k x)) - eps k (iota i (iota j x)) =
      (if j = k then iota i x else 0) - (if i = k then iota j x else 0) := by
  have h1 : iota j (eps k x) = (if k = j then x else 0) - eps k (iota j x) :=
    eq_sub_of_add_eq' (z53 k j x)
  have h2 : iota i (eps k (iota j x)) =
      (if k = i then iota j x else 0) - eps k (iota i (iota j x)) :=
    eq_sub_of_add_eq' (z53 k i (iota j x))
  rw [h1, map_sub, h2]
  have hjk : (k = j) ↔ (j = k) := eq_comm
  have hik : (k = i) ↔ (i = k) := eq_comm
  by_cases h1' : j = k <;> by_cases h2' : i = k
  · simp [h1', h2']
  · have h2'' : ¬ k = i := fun h => h2' h.symm
    simp [h1', h2', h2'']
  · have h1'' : ¬ k = j := fun h => h1' h.symm
    simp [h1', h1'', h2']
  · have h1'' : ¬ k = j := fun h => h1' h.symm
    have h2'' : ¬ k = i := fun h => h2' h.symm
    simp [h1', h1'', h2', h2'']
def z18 (p : ℕ) (S : Finset (Fin m)) (I : Finset (Fin n)) : ℤ :=
  2 * (S.card : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ)
def z6 (p : ℕ) (h : ℤ) (x : z0 R m n) : Prop :=
  ∀ S I, z18 p S I ≠ h → x (S, I) = 0
def weightProj (p : ℕ) (h : ℤ) : z0 R m n →ₗ[R] z0 R m n where
  toFun x q := if z18 p q.1 q.2 = h then x q else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
@[simp] lemma weightProj_apply (p : ℕ) (h : ℤ) (x : z0 R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    weightProj p h x (S, I) = if z18 p S I = h then x (S, I) else 0 := rfl
lemma isWeight_weightProj (p : ℕ) (h : ℤ) (x : z0 R m n) :
    z6 p h (weightProj p h x) := fun S I hne => by simp [hne]
lemma z6.weightProj_eq {p : ℕ} {h : ℤ} {x : z0 R m n} (hx : z6 p h x) :
    weightProj p h x = x := by
  ext ⟨S, I⟩
  by_cases h' : z18 p S I = h
  · simp [h']
  · simp [h', hx S I h']
lemma z6.zero (p : ℕ) (h : ℤ) : z6 p h (0 : z0 R m n) := fun _ _ _ => rfl
lemma z6.add {p h} {x y : z0 R m n} (hx : z6 p h x) (hy : z6 p h y) :
    z6 p h (x + y) := fun S I hne => by simp [hx S I hne, hy S I hne]
lemma z6.neg {p h} {x : z0 R m n} (hx : z6 p h x) :
    z6 p h (-x) := fun S I hne => by simp [hx S I hne]
lemma z6.sub {p h} {x y : z0 R m n} (hx : z6 p h x) (hy : z6 p h y) :
    z6 p h (x - y) := fun S I hne => by simp [hx S I hne, hy S I hne]
lemma z6.smul {p h} (r : R) {x : z0 R m n} (hx : z6 p h x) :
    z6 p h (r • x) := fun S I hne => by simp [hx S I hne]
lemma z6.sum {ι : Type*} {p h} (s : Finset ι) (f : ι → z0 R m n)
    (hf : ∀ i ∈ s, z6 p h (f i)) : z6 p h (∑ i ∈ s, f i) := by
  intro S I hne
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi S I hne
lemma z6.mulA {p e : ℕ} {h : ℤ} {a : z1 R m} {x : z0 R m n}
    (ha : a.z14 e) (hx : z6 p h x) :
    z6 p (h + 2 * (e : ℤ)) (mulA a x) := by
  intro S I hne
  rw [z35]
  refine Finset.sum_eq_zero fun J hJ => ?_
  by_cases hJe : J.card = e
  · have hsub := Finset.mem_powerset.mp hJ
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hne' : z18 p (S \ J) I ≠ h := by
      unfold z18 at hne ⊢
      omega
    rw [hx (S \ J) I hne', mul_zero]
  · rw [ha J hJe, zero_mul]
lemma z6.eps {p : ℕ} {h : ℤ} (i : Fin n) {x : z0 R m n} (hx : z6 p h x) :
    z6 p (h + ((p : ℤ) - 2)) (eps i x) := by
  intro S I hne
  rw [eps_apply]
  split_ifs with hi
  · have hcard : ((I.erase i).card : ℤ) + 1 = (I.card : ℤ) := by
      have := Finset.card_erase_add_one hi
      omega
    have hne' : z18 p S (I.erase i) ≠ h := by
      unfold z18 at hne ⊢
      intro heq
      apply hne
      rw [← hcard, ← heq]
      ring
    rw [hx S (I.erase i) hne', mul_zero]
  · rfl
lemma z6.iota {p : ℕ} {h : ℤ} (i : Fin n) {x : z0 R m n} (hx : z6 p h x) :
    z6 p (h - ((p : ℤ) - 2)) (iota i x) := by
  intro S I hne
  rw [z52]
  by_cases hi : i ∉ I
  · rw [if_pos hi]
    have hcard : ((insert i I).card : ℤ) = (I.card : ℤ) + 1 := by
      rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    have hne' : z18 p S (insert i I) ≠ h := by
      unfold z18 at hne ⊢
      intro heq
      apply hne
      rw [hcard] at heq
      rw [← heq]
      ring
    rw [hx S (insert i I) hne', mul_zero]
  · rw [if_neg hi]
def z2 (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) :
    z0 R m n →ₗ[R] z0 R m n :=
  ∑ i : Fin n,
    (mulALin (z1.z3 (u i)) ∘ₗ eps i +
     (τ i) • (mulALin ((z1.z3 (u i)) ^ (p - 1)) ∘ₗ iota i))
lemma z21 (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (x : z0 R m n) :
    z2 p u τ x =
      ∑ i : Fin n,
        (mulA (z1.z3 (u i)) (eps i x) +
         τ i • mulA ((z1.z3 (u i)) ^ (p - 1)) (iota i x)) := by
  simp [z2, LinearMap.sum_apply]
lemma z49 {p : ℕ} (hp : 1 ≤ p) (u : Fin n → Fin m → R) (τ : Fin n → R)
    {h : ℤ} {x : z0 R m n} (hx : z6 p h x) :
    z6 p (h + (p : ℤ)) (z2 p u τ x) := by
  rw [z21]
  refine z6.sum Finset.univ _ fun i _ => z6.add ?_ ?_
  · have h1 := (hx.eps i).mulA (z1.z14.z3 (u i))
    have heq : h + ((p : ℤ) - 2) + 2 * (1 : ℕ) = h + (p : ℤ) := by push_cast; ring
    rwa [heq] at h1
  · have h2 := (hx.iota i).mulA ((z1.z14.z3 (u i)).pow (p - 1))
    have h2' := h2.smul (τ i)
    have heq : h - ((p : ℤ) - 2) + 2 * (((p - 1) * 1 : ℕ) : ℤ) = h + (p : ℤ) := by
      rw [mul_one, Nat.cast_sub hp]; push_cast; ring
    rwa [heq] at h2'
lemma z83 {p : ℕ} [CharP R p] (hp : p.Prime)
    (u : Fin n → Fin m → R) (τ : Fin n → R) (x : z0 R m n) :
    z2 p u τ (z2 p u τ x) = 0 := by
  let a : Fin n → z1 R m := fun i => z1.z3 (u i)
  let b : Fin n → z1 R m := fun i => τ i • (a i ^ (p - 1))
  let Dε : z0 R m n →ₗ[R] z0 R m n := ∑ i : Fin n, mulALin (a i) ∘ₗ eps i
  let Dι : z0 R m n →ₗ[R] z0 R m n := ∑ i : Fin n, mulALin (b i) ∘ₗ iota i
  have hD : z2 p u τ = Dε + Dι := by
    ext x q
    simp only [z2, Dε, Dι, b, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, z80, z102,
      Finset.sum_add_distrib]
    rfl
  have hε2 : ∀ y : z0 R m n, Dε (Dε y) = 0 := by
    intro y
    have hsum : Dε (Dε y) = ∑ q : Fin n × Fin n, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dε, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z80, eps_mulA, ← mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2
    let gtSet := Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1
    let eqSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hq => ?_
      have hij : i = j := (Finset.mem_filter.mp hq).2
      subst hij; rw [eps_self, z25]
    have hgt : ∑ q ∈ gtSet, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) =
        ∑ q ∈ ltSet, mulA (a q.1 * a q.2) (eps q.2 (eps q.1 y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rw [mul_comm (a i) (a j)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [← z36, z259, z25]
  have hι2 : ∀ y : z0 R m n, Dι (Dι y) = 0 := by
    intro y
    have hsum : Dι (Dι y) = ∑ q : Fin n × Fin n, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z80, iota_mulA, ← mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2
    let gtSet := Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1
    let eqSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hq => ?_
      have hij : i = j := (Finset.mem_filter.mp hq).2
      subst hij; rw [iota_self, z25]
    have hgt : ∑ q ∈ gtSet, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) =
        ∑ q ∈ ltSet, mulA (b q.1 * b q.2) (iota q.2 (iota q.1 y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rw [mul_comm (b i) (b j)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [← z36, z139, z25]
  have hcross : Dε (Dι x) + Dι (Dε x) = 0 := by
    have h1 : Dε (Dι x) = ∑ i : Fin n, ∑ j : Fin n, mulA (a i * b j) (eps i (iota j x)) := by
      simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z80, eps_mulA, ← mulA_mul]
    have h2 : Dι (Dε x) = ∑ i : Fin n, ∑ j : Fin n, mulA (a i * b j) (iota j (eps i x)) := by
      have h2' : Dι (Dε x) = ∑ j : Fin n, ∑ i : Fin n, mulA (b j * a i) (iota j (eps i x)) := by
        simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [z80, iota_mulA, ← mulA_mul]
      rw [h2', Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (b j) (a i)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← z36, z53]
    split_ifs with hij
    · subst hij
      have hpow0 : a i * b i = 0 := by
        dsimp only [a, b]
        rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le,
            z1.z68 hp (u i), smul_zero]
      rw [hpow0, z54]
    · rw [z25]
  rw [hD]
  simp only [LinearMap.add_apply, map_add, hε2, hι2, zero_add, add_zero]
  rw [add_comm]
  exact hcross
def z19 {S : Type*} [CommRing S] (φ : R →+* S) (x : z0 R m n) : z0 S m n :=
  fun q => φ (x q)
@[simp] lemma z56 {S : Type*} [CommRing S] (φ : R →+* S)
    (x : z0 R m n) (q : Finset (Fin m) × Finset (Fin n)) :
    z19 φ x q = φ (x q) := rfl
lemma z277 {S : Type*} [CommRing S] (φ : R →+* S) :
    z19 φ (0 : z0 R m n) = 0 := by ext q; simp
lemma mapExt_add {S : Type*} [CommRing S] (φ : R →+* S) (x y : z0 R m n) :
    z19 φ (x + y) = z19 φ x + z19 φ y := by ext q; simp
lemma z264 {S : Type*} [CommRing S] (φ : R →+* S) (x y : z0 R m n) :
    z19 φ (x - y) = z19 φ x - z19 φ y := by ext q; simp
lemma z48 {S : Type*} [CommRing S] (φ : R →+* S) (r : R) (x : z0 R m n) :
    z19 φ (r • x) = φ r • z19 φ x := by ext q; simp
lemma mapExt_mulA {S : Type*} [CommRing S] (φ : R →+* S)
    (a : z1 R m) (x : z0 R m n) :
    z19 φ (mulA a x) = mulA (z1.map φ a) (z19 φ x) := by
  ext ⟨I, J⟩; simp [map_sum, map_mul]
lemma mapExt_eps {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin n) (x : z0 R m n) :
    z19 φ (eps i x) = eps i (z19 φ x) := by
  ext ⟨I, J⟩; simp only [z56, eps_apply]; split_ifs <;> simp
lemma mapExt_iota {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin n) (x : z0 R m n) :
    z19 φ (iota i x) = iota i (z19 φ x) := by
  ext ⟨I, J⟩; simp only [z56, z52]; split_ifs <;> simp
lemma z47 {S : Type*} [CommRing S] (φ : R →+* S) {p : ℕ} {h : ℤ}
    {x : z0 R m n} (hx : z6 p h x) :
    z6 p h (z19 φ x) := fun I J hne => by simp [hx I J hne]
lemma z31 {S : Type*} [CommRing S] (φ : R →+* S)
    (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (x : z0 R m n) :
    z19 φ (z2 p u τ x) =
      z2 p (fun i a => φ (u i a)) (fun i => φ (τ i)) (z19 φ x) := by
  rw [z21, z21]
  ext ⟨I, J⟩
  simp only [z56, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_add, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrFun (mapExt_mulA φ (z1.z3 (u i)) (eps i x)) (I, J)
  have h2 := congrFun (mapExt_mulA φ ((z1.z3 (u i)) ^ (p - 1)) (iota i x)) (I, J)
  simp only [z56, mapExt_eps, mapExt_iota, z1.z92, map_pow] at h1 h2
  rw [h1, h2]
end Basic
end z0
section CohomologyDefs
variable {R : Type*} [CommRing R] {m n : ℕ}
def z28 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) (x : z0 R m n) : Prop :=
  z0.z6 p h x ∧ D x = 0
def z5 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) (x : z0 R m n) : Prop :=
  ∃ y : z0 R m n, z0.z6 p (h - (p : ℤ)) y ∧ D y = x
def z8 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) : Prop :=
  ∀ x : z0 R m n, z28 p D h x → z5 p D h x
def z55 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) : Prop :=
  ∃ x : z0 R m n, z28 p D h x ∧ ¬ z5 p D h x
lemma z78 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) :
    ¬ z8 p D h ↔ z55 p D h := by
  unfold z8 z55
  push_neg
  rfl
end CohomologyDefs

section CycleBoundary
variable {R : Type*} [CommRing R] {m n p : ℕ} {D : z0 R m n →ₗ[R] z0 R m n} {h : ℤ}
lemma z28.zero : z28 p D h (0 : z0 R m n) :=
  ⟨z0.z6.zero p h, map_zero D⟩
lemma z28.add {x y : z0 R m n} (hx : z28 p D h x) (hy : z28 p D h y) :
    z28 p D h (x + y) :=
  ⟨hx.1.add hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
lemma z28.neg {x : z0 R m n} (hx : z28 p D h x) :
    z28 p D h (-x) :=
  ⟨hx.1.neg, by rw [map_neg, hx.2, neg_zero]⟩
lemma z28.sub {x y : z0 R m n} (hx : z28 p D h x) (hy : z28 p D h y) :
    z28 p D h (x - y) :=
  ⟨hx.1.sub hy.1, by rw [map_sub, hx.2, hy.2, sub_zero]⟩
lemma z28.smul (r : R) {x : z0 R m n} (hx : z28 p D h x) :
    z28 p D h (r • x) :=
  ⟨hx.1.smul r, by rw [map_smul, hx.2, smul_zero]⟩
lemma z28.sum {ι : Type*} (s : Finset ι) (f : ι → z0 R m n)
    (hf : ∀ i ∈ s, z28 p D h (f i)) :
    z28 p D h (∑ i ∈ s, f i) :=
  ⟨z0.z6.sum s f (fun i hi => (hf i hi).1),
   by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (hf i hi).2⟩
lemma z5.zero : z5 p D h (0 : z0 R m n) :=
  ⟨0, z0.z6.zero p (h - (p : ℤ)), map_zero D⟩
lemma z5.add {x y : z0 R m n} (hx : z5 p D h x) (hy : z5 p D h y) :
    z5 p D h (x + y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux + uy, hux.add huy, map_add D ux uy⟩
lemma z5.neg {x : z0 R m n} (hx : z5 p D h x) :
    z5 p D h (-x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨-u, hu.neg, map_neg D u⟩
lemma z5.sub {x y : z0 R m n} (hx : z5 p D h x) (hy : z5 p D h y) :
    z5 p D h (x - y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux - uy, hux.sub huy, map_sub D ux uy⟩
lemma z5.smul (r : R) {x : z0 R m n} (hx : z5 p D h x) :
    z5 p D h (r • x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨r • u, hu.smul r, map_smul D r u⟩
lemma z5.sum {ι : Type*} (s : Finset ι) (f : ι → z0 R m n)
    (hf : ∀ i ∈ s, z5 p D h (f i)) :
    z5 p D h (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (z5.zero (p := p) (D := D) (h := h))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
lemma z5.isWeight
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    {x : z0 R m n} (hx : z5 p D h x) :
    z0.z6 p h x := by
  rcases hx with ⟨y, hy, rfl⟩
  have h1 := hD_wt (h - (p : ℤ)) y hy
  rwa [sub_add_cancel] at h1
lemma z5.isCycle
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    {x : z0 R m n} (hx : z5 p D h x) :
    z28 p D h x :=
  ⟨hx.isWeight hD_wt, by rcases hx with ⟨y, _, rfl⟩; exact hD_sq y⟩
def z265 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ) (z : z0 R m n) :
    Ideal R where
  carrier := {r : R | z5 p D h (r • z)}
  zero_mem' := by
    show z5 p D h ((0 : R) • z)
    rw [zero_smul]
    exact z5.zero
  add_mem' {a b} ha hb := by
    show z5 p D h ((a + b) • z)
    rw [add_smul]
    exact ha.add hb
  smul_mem' c {a} ha := by
    show z5 p D h ((c • a) • z)
    rw [smul_eq_mul, mul_smul]
    exact ha.smul c
@[simp] lemma z195 (p : ℕ) (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ)
    (z : z0 R m n) {r : R} :
    r ∈ z265 p D h z ↔ z5 p D h (r • z) := Iff.rfl
end CycleBoundary
section FieldExt
private def z33 {K L : Type*} [Field K] [Field L] [Algebra K L] {m n : ℕ}
    (ρ : L →ₗ[K] K) (y : z0 L m n) : z0 K m n :=
  fun q => ρ (y q)
private lemma z275 {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m n p : ℕ} {h : ℤ} (ρ : L →ₗ[K] K) {y : z0 L m n} (hy : z0.z6 p h y) :
    z0.z6 p h (z33 ρ y) := fun S I hne => by
  simp only [z33, hy S I hne, map_zero]
private lemma z249 {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (a : z1 K m) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.mulA (z1.map φ a) y) = z0.mulA a (z33 ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [z33, z0.z35, z1.map_coeff, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsmul : φ (a.coeff J) * y (S \ J, I) = (a.coeff J) • y (S \ J, I) := rfl
  rw [hsmul, map_smul, smul_eq_mul]
private lemma retractExt_eps {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (i : Fin n) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.eps i y) = z0.eps i (z33 ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [z33, z0.eps_apply]
  by_cases hi : i ∈ I
  · rw [if_pos hi, if_pos hi]
    have hsmul : ((z0.extSign i I : ℤ) : L) * y (S, I.erase i) =
        ((z0.extSign i I : ℤ) : K) • y (S, I.erase i) := by
      show _ = φ ((z0.extSign i I : ℤ) : K) * y (S, I.erase i)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [if_neg hi, if_neg hi, map_zero]
private lemma retractExt_iota {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (i : Fin n) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.iota i y) = z0.iota i (z33 ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [z33, z0.z52]
  by_cases hi : i ∉ I
  · rw [if_pos hi, if_pos hi]
    have hsmul : ((z0.extSign i I : ℤ) : L) * y (S, insert i I) =
        ((z0.extSign i I : ℤ) : K) • y (S, insert i I) := by
      show _ = φ ((z0.extSign i I : ℤ) : K) * y (S, insert i I)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [if_neg hi, if_neg hi, map_zero]
private lemma z250 {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n p : ℕ} (u : Fin n → Fin m → K) (τ : Fin n → K) (y : z0 L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      z33 ρ (z0.z2 p (fun i a => φ (u i a)) (fun i => φ (τ i)) y) =
        z0.z2 p u τ (z33 ρ y) := by
  intro _ ρ
  rw [z0.z21, z0.z21]
  ext ⟨S, I⟩
  simp only [z33, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ρ (z0.mulA (z1.z3 (fun a => φ (u i a))) (z0.eps i y) (S, I)) =
      z0.mulA (z1.z3 (u i)) (z0.eps i (z33 ρ y)) (S, I) := by
    rw [← z1.z92 φ (u i)]
    have := congrFun (z249 φ (z1.z3 (u i)) (z0.eps i y) ρ) (S, I)
    simpa only [z33, retractExt_eps φ i y ρ] using this
  have h2 : ρ (φ (τ i) * z0.mulA ((z1.z3 (fun a => φ (u i a))) ^ (p - 1))
        (z0.iota i y) (S, I)) =
      τ i * z0.mulA ((z1.z3 (u i)) ^ (p - 1))
        (z0.iota i (z33 ρ y)) (S, I) := by
    have hsmul : φ (τ i) * z0.mulA ((z1.z3 (fun a => φ (u i a))) ^ (p - 1))
        (z0.iota i y) (S, I) =
        (τ i) • z0.mulA ((z1.z3 (fun a => φ (u i a))) ^ (p - 1))
        (z0.iota i y) (S, I) := rfl
    rw [hsmul, map_smul, smul_eq_mul, ← z1.z92 φ (u i), ← map_pow]
    congr 1
    have := congrFun (z249 φ ((z1.z3 (u i)) ^ (p - 1)) (z0.iota i y) ρ)
      (S, I)
    simpa only [z33, retractExt_iota φ i y ρ] using this
  rw [h1, h2]
lemma z208 {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n p : ℕ} {u : Fin n → Fin m → K} {τ : Fin n → K} {h : ℤ}
    (hz : z55 p (z0.z2 p u τ) h) :
    z55 p (z0.z2 p (fun i a => φ (u i a)) (fun i => φ (τ i))) h := by
  let _ : Algebra K L := φ.toAlgebra
  rcases hz with ⟨x, hx_cyc, hx_nbdry⟩
  refine ⟨z0.z19 φ x, ?_, ?_⟩
  · refine ⟨z0.z47 φ hx_cyc.1, ?_⟩
    rw [← z0.z31 φ p u τ x, hx_cyc.2, z0.z277]
  · rintro ⟨y, hy_wt, hy_eq⟩
    let b := Module.Basis.ofVectorSpace K L
    have h1ne : b.repr (1 : L) ≠ 0 := by
      intro h0
      have : (1 : L) = 0 := by
        simpa [h0] using (b.repr.symm_apply_apply (1 : L)).symm
      exact one_ne_zero this
    obtain ⟨α, hα⟩ : ∃ α, b.repr (1 : L) α ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact h1ne (Finsupp.ext hall)
    let ρ : L →ₗ[K] K := (b.repr (1 : L) α)⁻¹ • b.coord α
    have hρ1 : ρ (1 : L) = 1 := by
      simp only [ρ, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
      exact inv_mul_cancel₀ hα
    have hρ_retract : z33 ρ (z0.z19 φ x) = x := by
      ext q
      simp only [z33, z0.z56]
      have hsmul : φ (x q) = (x q) • (1 : L) := by
        show φ (x q) = φ (x q) * 1
        rw [mul_one]
      rw [hsmul, map_smul, hρ1, smul_eq_mul, mul_one]
    apply hx_nbdry
    refine ⟨z33 ρ y, z275 ρ hy_wt, ?_⟩
    rw [← z250 φ u τ y ρ, hy_eq, hρ_retract]
end FieldExt
section Lemma3
variable {R R' : Type*} [CommRing R] [CommRing R'] {m n p : ℕ}
private lemma z122 (π : R →+* R') (hπ : Function.Surjective π)
    {h : ℤ} {x' : z0 R' m n} (hx' : z0.z6 p h x') :
    ∃ x : z0 R m n, z0.z6 p h x ∧ z0.z19 π x = x' := by
  let x : z0 R m n := fun q =>
    if z0.z18 p q.1 q.2 = h then Classical.choose (hπ (x' q)) else 0
  refine ⟨x, ?_, ?_⟩
  · intro S I hne
    simp [x, hne]
  · ext ⟨S, I⟩
    simp only [z0.z56, x]
    split_ifs with hwt
    · exact Classical.choose_spec (hπ (x' (S, I)))
    · rw [map_zero, hx' S I hwt]
private lemma z98 (π : R →+* R') (l : R)
    (hker : RingHom.ker π = Ideal.span {l})
    {h : ℤ} {x : z0 R m n} (hx : z0.z6 p h x)
    (h0 : z0.z19 π x = 0) :
    ∃ y : z0 R m n, z0.z6 p h y ∧ x = l • y := by
  have hdvd : ∀ q, ∃ r : R, x q = l * r := by
    intro q
    have hq : x q ∈ RingHom.ker π := by
      rw [RingHom.mem_ker]
      exact congrFun h0 q
    rw [hker, Ideal.mem_span_singleton] at hq
    exact hq
  let y : z0 R m n := fun q =>
    if z0.z18 p q.1 q.2 = h then Classical.choose (hdvd q) else 0
  refine ⟨y, ?_, ?_⟩
  · intro S I hne
    simp [y, hne]
  · ext ⟨S, I⟩
    simp only [Pi.smul_apply, smul_eq_mul, y]
    split_ifs with hwt
    · exact Classical.choose_spec (hdvd (S, I))
    · rw [mul_zero, hx S I hwt]
private lemma z148 (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    {x y : z0 R m n} (hxy : l • x = l • y) : x = y := by
  ext q
  have h1 : l * (x q - y q) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact congrFun hxy q
  exact sub_eq_zero.mp (hl_reg _ h1)
lemma z173
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {h : ℤ}
    (hh : z8 p D h)
    (hhp : z8 p D (h + (p : ℤ))) :
    z8 p D' h := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  intro x' hx'
  obtain ⟨x, hx_wt, hx_map⟩ := z122 π hπ hx'.1
  have hDx_map : z0.z19 π (D x) = 0 := by
    rw [hcomm, hx_map, hx'.2]
  obtain ⟨w, hw_wt, hDx_eq⟩ :=
    z98 π l hker (hD_wt h x hx_wt) hDx_map
  have hDw : D w = 0 := by
    apply z148 l hl_reg
    rw [smul_zero, ← map_smul, ← hDx_eq, hD_sq]
  have hw_bdry : z5 p D (h + (p : ℤ)) w := hhp w ⟨hw_wt, hDw⟩
  rcases hw_bdry with ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : z28 p D h (x - l • u) := by
    refine ⟨hx_wt.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDx_eq, hDu, sub_self]
  rcases hh (x - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  refine ⟨z0.z19 π y, z0.z47 π hy_wt, ?_⟩
  rw [← hcomm, hDy, z0.z264, z0.z48, hπl, zero_smul, sub_zero, hx_map]
lemma z168
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {b : ℤ} {w z : z0 R m n}
    (hvan : z8 p D (b - (p : ℤ)))
    (hz_wt : z0.z6 p (b - (p : ℤ)) z)
    (hDz : D z = l • w) :
    z28 p D' (b - (p : ℤ)) (z0.z19 π z) ∧
      ∀ r : R, z5 p D' (b - (p : ℤ)) (π r • z0.z19 π z) ↔
        z5 p D b (r • w) := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  refine ⟨⟨z0.z47 π hz_wt, ?_⟩, ?_⟩
  · rw [← hcomm, hDz, z0.z48, hπl, zero_smul]
  · intro r
    constructor
    · rintro ⟨y', hy'_wt, hDy'⟩
      obtain ⟨y, hy_wt, hy_map⟩ := z122 π hπ hy'_wt
      have hDy_wt : z0.z6 p (b - (p : ℤ)) (D y) := by
        have h1 := hD_wt ((b - (p : ℤ)) - (p : ℤ)) y hy_wt
        rwa [sub_add_cancel] at h1
      have hdiff_wt : z0.z6 p (b - (p : ℤ)) (r • z - D y) :=
        (hz_wt.smul r).sub hDy_wt
      have hdiff_map : z0.z19 π (r • z - D y) = 0 := by
        rw [z0.z264, z0.z48, hcomm, hy_map, hDy', sub_self]
      obtain ⟨u, hu_wt, hu_eq⟩ := z98 π l hker hdiff_wt hdiff_map
      refine ⟨u, hu_wt, ?_⟩
      apply z148 l hl_reg
      rw [← map_smul, ← hu_eq, map_sub, map_smul, hDz, hD_sq, sub_zero, smul_comm]
    · rintro ⟨u, hu_wt, hDu⟩
      have hcyc : z28 p D (b - (p : ℤ)) (r • z - l • u) := by
        refine ⟨(hz_wt.smul r).sub (hu_wt.smul l), ?_⟩
        rw [map_sub, map_smul, map_smul, hDz, hDu, smul_comm, sub_self]
      rcases hvan (r • z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
      refine ⟨z0.z19 π y, z0.z47 π hy_wt, ?_⟩
      rw [← hcomm, hDy, z0.z264, z0.z48, z0.z48,
        hπl, zero_smul, sub_zero]
lemma z239
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hD_wt : ∀ h' x, z0.z6 p h' x → z0.z6 p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {b : ℤ} {w : z0 R m n}
    (hvan : z8 p D (b - (p : ℤ)))
    (hlw : z5 p D b (l • w)) :
    ∃ z : z0 R m n,
      z0.z6 p (b - (p : ℤ)) z ∧
      D z = l • w ∧
      z28 p D' (b - (p : ℤ)) (z0.z19 π z) ∧
      ∀ r : R, z5 p D' (b - (p : ℤ)) (π r • z0.z19 π z) ↔
        z5 p D b (r • w) := by
  rcases hlw with ⟨z, hz_wt, hDz⟩
  have hann := z168 π hπ l hl_reg hker D D' hD_wt hD_sq hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hDz, hann.1, hann.2⟩
lemma z254
    (π : R →+* R') (l : R) (hl_ker : π l = 0)
    (D : z0 R m n →ₗ[R] z0 R m n)
    (D' : z0 R' m n →ₗ[R'] z0 R' m n)
    (hcomm : ∀ x, z0.z19 π (D x) = D' (z0.z19 π x))
    {h : ℤ} {z w : z0 R m n}
    (hvan : z8 p D h)
    (hz : z0.z6 p h z)
    (hDz : D z = l • w)
    (hnot : ¬ z5 p D' h (z0.z19 π z)) :
    ¬ z5 p D (h + (p : ℤ)) w := by
  rintro ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : z28 p D h (z - l • u) := by
    refine ⟨hz.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDz, hDu, sub_self]
  rcases hvan (z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  apply hnot
  refine ⟨z0.z19 π y, z0.z47 π hy_wt, ?_⟩
  rw [← hcomm, hDy, z0.z264, z0.z48, hl_ker, zero_smul, sub_zero]
end Lemma3
section PolyGrading
private lemma z26 {K : Type*} [CommRing K] {σ : Type*} (e : σ →₀ ℕ) :
    (0 : MvPolynomial σ K).coeff e = 0 := by
  exact MvPolynomial.coeff_zero e
private lemma z101 {K : Type*} [CommRing K] {σ : Type*}
    (f g : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (f + g).coeff e = f.coeff e + g.coeff e := by
  exact MvPolynomial.coeff_add e f g
private lemma z271 {K : Type*} [CommRing K] {σ : Type*}
    (f : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (-f).coeff e = -f.coeff e := by
  have h := z101 (-f) f e
  rw [neg_add_cancel, z26] at h
  exact eq_neg_of_add_eq_zero_left h.symm
private lemma poly_coeff_sub {K : Type*} [CommRing K] {σ : Type*}
    (f g : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (f - g).coeff e = f.coeff e - g.coeff e := by
  rw [sub_eq_add_neg, z101, z271, ← sub_eq_add_neg]
def z9 (K : Type*) [CommRing K] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) K →+* MvPolynomial (Fin d) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
@[simp] lemma z180 (K : Type*) [CommRing K] (d : ℕ) (c : K) :
    z9 K d (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z9]
@[simp] lemma z199 (K : Type*) [CommRing K] (d : ℕ) :
    z9 K d (MvPolynomial.X (0 : Fin (d + 1))) = 0 := by
  simp [z9]
@[simp] lemma z107 (K : Type*) [CommRing K] (d : ℕ) (i : Fin d) :
    z9 K d (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [z9]
lemma z231 (K : Type*) [CommRing K] (d : ℕ) (g : MvPolynomial (Fin d) K) :
    z9 K d (MvPolynomial.rename Fin.succ g) = g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, z107]
lemma z59 (K : Type*) [CommRing K] (d : ℕ) :
    Function.Surjective (z9 K d) :=
  fun g => ⟨MvPolynomial.rename Fin.succ g, z231 K d g⟩
private lemma z128 {d : ℕ} (e' : Fin d →₀ ℕ) :
    Finsupp.mapDomain Fin.succ e' (0 : Fin (d + 1)) = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero i hi
private lemma z129 {d : ℕ} (e' : Fin d →₀ ℕ) (i : Fin d) :
    Finsupp.mapDomain Fin.succ e' i.succ = e' i :=
  Finsupp.mapDomain_apply (Fin.succ_injective d) e' i
private lemma z196 {d : ℕ} (e' : Fin d →₀ ℕ) :
    (Finsupp.mapDomain Fin.succ e').sum (fun _ k => k) = e'.sum (fun _ k => k) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
lemma z156 {K : Type*} [CommRing K] {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) K) (e' : Fin d →₀ ℕ) :
    (z9 K d f).coeff e' = f.coeff (Finsupp.mapDomain Fin.succ e') := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [z9, MvPolynomial.eval₂Hom_monomial]
    let gvar : Fin (d + 1) → MvPolynomial (Fin d) K :=
      Fin.cases (motive := fun _ => MvPolynomial (Fin d) K) 0 MvPolynomial.X
    by_cases h0 : e 0 = 0
    · let e₀ : Fin d →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective d).injOn
      have he : e = Finsupp.mapDomain Fin.succ e₀ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [h0, z128]
        · intro j
          rw [z129]
          exact (Finsupp.comapDomain_apply Fin.succ e _ j).symm
      have hprod : e.prod (fun i k => gvar i ^ k) = MvPolynomial.monomial e₀ (1 : K) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
        have hsupp : e.support = e₀.support.map ⟨Fin.succ, Fin.succ_injective d⟩ := by
          ext i
          simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hi
            refine Fin.cases (fun h => absurd h0 h) (fun j hj => ⟨j, hj, rfl⟩) i hi
          · rintro ⟨j, hj, rfl⟩
            exact hj
        conv_lhs => rw [hsupp, Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [gvar, e₀, Finsupp.comapDomain_apply]
      change (MvPolynomial.C c * e.prod (fun i k => gvar i ^ k)).coeff e' = _
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : e₀ = e' ↔ e = Finsupp.mapDomain Fin.succ e' := by
        constructor
        · rintro rfl; exact he
        · intro h
          ext j
          rw [Finsupp.comapDomain_apply, h, z129]
      by_cases h1 : e₀ = e'
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
    · have h0mem : (0 : Fin (d + 1)) ∈ e.support := Finsupp.mem_support_iff.mpr h0
      have hprod0 : e.prod (fun i k => gvar i ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero h0mem ?_
        simp [gvar, zero_pow h0]
      change (MvPolynomial.C c * e.prod (fun i k => gvar i ^ k)).coeff e' = _
      rw [hprod0, mul_zero, z26, MvPolynomial.coeff_monomial]
      have hne : e ≠ Finsupp.mapDomain Fin.succ e' := by
        intro heq
        apply h0
        rw [heq, z128]
      rw [if_neg hne]
  | add p q hp hq =>
    rw [map_add, z101, z101, hp, hq]
lemma z109 (K : Type*) [CommRing K] (d : ℕ) :
    RingHom.ker (z9 K d) = Ideal.span {MvPolynomial.X (0 : Fin (d + 1))} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [Ideal.mem_span_singleton]
    have hpos : ∀ e ∈ f.support, 1 ≤ e 0 := by
      intro e he
      by_contra hlt
      have h0 : e 0 = 0 := by omega
      let e' : Fin d →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective d).injOn
      have hmap : Finsupp.mapDomain Fin.succ e' = e := by
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [h0, z128]
        · intro j; rw [z129, Finsupp.comapDomain_apply]
      have hcoeff0 : f.coeff e = 0 := by
        rw [← hmap, ← z156, hf, z26]
      exact (Finsupp.mem_support_iff.mp he) hcoeff0
    let g : MvPolynomial (Fin (d + 1)) K :=
      ∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (f.coeff e)
    refine ⟨g, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have heq : Finsupp.single (0 : Fin (d + 1)) 1 + (e - Finsupp.single 0 1) = e := by
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hi : (0 : Fin (d + 1)) = i
      · subst hi
        have h1 := hpos e he
        rw [if_pos rfl]
        omega
      · rw [if_neg hi]
        omega
    rw [heq]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact z199 K d
lemma z96 {K : Type*} [CommRing K] {σ : Type*} (i : σ)
    (f : MvPolynomial σ K) (h : MvPolynomial.X i * f = 0) : f = 0 := by
  ext e
  rw [z26]
  have h1 : (MvPolynomial.X i * f).coeff (Finsupp.single i 1 + e) = f.coeff e := by
    rw [MvPolynomial.X, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single i 1, e)]
    · simp [MvPolynomial.coeff_monomial]
    · rintro ⟨a, b⟩ hab hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with ha
      · exfalso
        apply hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        subst ha
        have hb : b = e := add_left_cancel hab
        subst hb
        rfl
      · simp
    · intro hnot
      exfalso
      exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rw [← h1, h, z26]
lemma z167 {K : Type*} [CommRing K] {σ : Type*} {p : ℕ} [CharP K p] :
    CharP (MvPolynomial σ K) p :=
  ⟨fun n => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := K)), MvPolynomial.C_eq_zero,
      CharP.cast_eq_zero_iff K p n]⟩
def z10 {K : Type*} [CommRing K] {σ : Type*} (b : ℕ) (f : MvPolynomial σ K) : Prop :=
  ∀ e : σ →₀ ℕ, e.sum (fun _ k => k) ≠ b → f.coeff e = 0
lemma z10.zero {K : Type*} [CommRing K] {σ : Type*} (b : ℕ) :
    z10 b (0 : MvPolynomial σ K) := fun e _ => z26 e
lemma z10.C {K : Type*} [CommRing K] {σ : Type*} (c : K) :
    z10 0 (MvPolynomial.C c : MvPolynomial σ K) := by
  intro e he
  rw [MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0; simp at he
  · rfl
lemma z10.X {K : Type*} [CommRing K] {σ : Type*} (i : σ) :
    z10 1 (MvPolynomial.X i : MvPolynomial σ K) := by
  intro e he
  rw [MvPolynomial.coeff_X]
  split_ifs with h1
  · subst h1; simp at he
  · rfl
lemma z10.add {K : Type*} [CommRing K] {σ : Type*} {b : ℕ}
    {f g : MvPolynomial σ K} (hf : z10 b f) (hg : z10 b g) :
    z10 b (f + g) := fun e he => by
  rw [z101, hf e he, hg e he, add_zero]
lemma z10.smul {K : Type*} [CommRing K] {σ : Type*} {b : ℕ}
    (c : K) {f : MvPolynomial σ K} (hf : z10 b f) :
    z10 b (c • f) := fun e he => by
  rw [MvPolynomial.coeff_smul, hf e he, smul_zero]
lemma z10.mul {K : Type*} [CommRing K] {σ : Type*} {a b : ℕ}
    {f g : MvPolynomial σ K} (hf : z10 a f) (hg : z10 b g) :
    z10 (a + b) (f * g) := by
  intro e he
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
    rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  by_cases ha : p.1.sum (fun _ k => k) = a
  · have hb : p.2.sum (fun _ k => k) ≠ b := by omega
    rw [hg p.2 hb, mul_zero]
  · rw [hf p.1 ha, zero_mul]
lemma z232 {K : Type*} [CommRing K] {d b : ℕ}
    {f : MvPolynomial (Fin (d + 1)) K} (hf : z10 b f) :
    z10 b (z9 K d f) := by
  intro e' he'
  rw [z156]
  apply hf
  rwa [z196]
def z108 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) : Prop :=
  ∀ S I e, (x (S, I)).coeff e ≠ 0 → I.card + 2 * (e.sum fun _ k => k) = j
def z75 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) : z0 (MvPolynomial (Fin d) K) m n :=
  fun q =>
    ∑ e ∈ (x q).support.filter (fun e => q.2.card + 2 * (e.sum fun _ k => k) = j),
      MvPolynomial.monomial e ((x q).coeff e)
@[simp] lemma z44 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) (S : Finset (Fin m)) (I : Finset (Fin n))
    (e : Fin d →₀ ℕ) :
    (z75 j x (S, I)).coeff e =
      if I.card + 2 * (e.sum fun _ k => k) = j then (x (S, I)).coeff e else 0 := by
  simp only [z75, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hj : I.card + 2 * (e.sum fun _ k => k) = j
  · rw [if_pos hj]
    by_cases hmem : e ∈ (x (S, I)).support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hmem, hj⟩) hnot
    · have h0 : (x (S, I)).coeff e = 0 := by
        simpa [Finsupp.mem_support_iff] using hmem
      rw [h0]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ e := fun hbe => hmem (hbe ▸ (Finset.mem_filter.mp hb).1)
      simp [hne]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ e := fun hbe => hj (hbe ▸ (Finset.mem_filter.mp hb).2)
    simp [hne]
lemma z197 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z108 j (z75 j x) := by
  intro S I e hne
  rw [z44] at hne
  by_contra h
  exact hne (if_neg h)
lemma z108.jProj_eq {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ}
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z108 j x) :
    z75 j x = x := by
  ext ⟨S, I⟩ e
  rw [z44]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (hx S I e hne)
lemma z207 {K : Type*} [CommRing K] {d m n p : ℕ} {h : ℤ} (j : ℕ)
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z0.z6 p h x) :
    z0.z6 p h (z75 j x) := by
  intro S I hne
  ext e
  rw [z44, hx S I hne, z26, ite_self]
lemma jProj_zero {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) :
    z75 j (0 : z0 (MvPolynomial (Fin d) K) m n) = 0 := by
  ext ⟨S, I⟩ e
  simp
lemma jProj_add {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x y : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (x + y) = z75 j x + z75 j y := by
  ext ⟨S, I⟩ e
  simp only [Pi.add_apply, z101, z44]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]
lemma jProj_neg {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (-x) = -z75 j x := by
  ext ⟨S, I⟩ e
  simp only [Pi.neg_apply, z271, z44]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]
lemma jProj_sub {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x y : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (x - y) = z75 j x - z75 j y := by
  ext ⟨S, I⟩ e
  simp only [Pi.sub_apply, poly_coeff_sub, z44]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]
lemma jProj_sum {K : Type*} [CommRing K] {d m n : ℕ} {ι : Type*} (j : ℕ)
    (s : Finset ι) (f : ι → z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (∑ i ∈ s, f i) = ∑ i ∈ s, z75 j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [jProj_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, jProj_add, ih]
lemma exists_sum_jProj {K : Type*} [CommRing K] {d m n : ℕ}
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    ∃ J : ℕ, x = ∑ j ∈ Finset.range J, z75 j x := by
  let M : ℕ := Finset.univ.sup fun q : Finset (Fin m) × Finset (Fin n) =>
    (x q).support.sup fun e => q.2.card + 2 * (e.sum fun _ k => k)
  refine ⟨M + 1, ?_⟩
  ext ⟨S, I⟩ e
  rw [Finset.sum_apply, MvPolynomial.coeff_sum]
  simp only [z44]
  by_cases h0 : (x (S, I)).coeff e = 0
  · rw [h0]
    symm
    refine Finset.sum_eq_zero fun j _ => by simp
  · have hmem_supp : e ∈ (x (S, I)).support := Finsupp.mem_support_iff.mpr h0
    have hle1 : I.card + 2 * (e.sum fun _ k => k) ≤
        (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ k => k)) :=
      Finset.le_sup (f := fun e' => I.card + 2 * (e'.sum fun _ k => k)) hmem_supp
    have hle2 : (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ k => k)) ≤ M :=
      Finset.le_sup (f := fun q : Finset (Fin m) × Finset (Fin n) =>
        (x q).support.sup fun e' => q.2.card + 2 * (e'.sum fun _ k => k))
        (Finset.mem_univ (S, I))
    have hlt : I.card + 2 * (e.sum fun _ k => k) < M + 1 := Nat.lt_succ_of_le (le_trans hle1 hle2)
    rw [Finset.sum_eq_single (I.card + 2 * (e.sum fun _ k => k))]
    · simp
    · intro b _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot
private lemma z257 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (a : z1 K m) (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.mulA (z1.map MvPolynomial.C a) (z75 j x) =
      z75 j (z0.mulA (z1.map MvPolynomial.C a) x) := by
  ext ⟨S, I⟩ e
  simp only [z0.z35, z1.map_coeff, z44, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul]
  split_ifs with hj
  · rfl
  · simp
private lemma jProj_eps {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.eps i (z75 j x) = z75 (j + 1) (z0.eps i x) := by
  ext ⟨S, I⟩ e
  simp only [z0.eps_apply, z44]
  by_cases hi : i ∈ I
  · rw [if_pos hi, if_pos hi]
    have hsign : ((z0.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((z0.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, z44]
    have hcard : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
    have hiff : (I.erase i).card + 2 * (e.sum fun _ k => k) = j ↔
        I.card + 2 * (e.sum fun _ k => k) = j + 1 := by omega
    by_cases h1 : (I.erase i).card + 2 * (e.sum fun _ k => k) = j
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1), mul_zero]
  · rw [if_neg hi, if_neg hi, z26, ite_self]
private lemma jProj_zero_eps {K : Type*} [CommRing K] {d m n : ℕ} (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 0 (z0.eps i x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [z44, z0.eps_apply, Pi.zero_apply, z26]
  by_cases hi : i ∈ I
  · have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hne : I.card + 2 * (e.sum fun _ k => k) ≠ 0 := by omega
    rw [if_neg hne]
  · rw [if_neg hi, z26, ite_self]
private lemma jProj_iota_succ {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.iota i (z75 (j + 1) x) = z75 j (z0.iota i x) := by
  ext ⟨S, I⟩ e
  simp only [z0.z52, z44]
  by_cases hi : i ∉ I
  · rw [if_pos hi, if_pos hi]
    have hsign : ((z0.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((z0.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, z44]
    have hcard : (insert i I).card = I.card + 1 := Finset.card_insert_of_notMem hi
    have hiff : (insert i I).card + 2 * (e.sum fun _ k => k) = j + 1 ↔
        I.card + 2 * (e.sum fun _ k => k) = j := by omega
    by_cases h1 : (insert i I).card + 2 * (e.sum fun _ k => k) = j + 1
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1), mul_zero]
  · rw [if_neg hi, if_neg hi, z26, ite_self]
private lemma iota_jProj_zero {K : Type*} [CommRing K] {d m n : ℕ} (i : Fin n)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.iota i (z75 0 x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [z0.z52, Pi.zero_apply, z26]
  by_cases hi : i ∉ I
  · rw [if_pos hi]
    have hsign : ((z0.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((z0.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, z44]
    have hpos : 0 < (insert i I).card := Finset.card_pos.mpr ⟨i, Finset.mem_insert_self i I⟩
    have hne : (insert i I).card + 2 * (e.sum fun _ k => k) ≠ 0 := by omega
    rw [if_neg hne, mul_zero]
  · rw [if_neg hi, z26]
lemma z151 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    {l : MvPolynomial (Fin d) K} (hl : z10 1 l)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    l • z75 j x = z75 (j + 2) (l • x) := by
  ext ⟨S, I⟩ e
  simp only [Pi.smul_apply, smul_eq_mul, z44, MvPolynomial.coeff_mul]
  by_cases hj : I.card + 2 * (e.sum fun _ k => k) = j + 2
  · rw [if_pos hj]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ k => k) = 1
    · have hj2 : I.card + 2 * (p.2.sum fun _ k => k) = j := by omega
      rw [if_pos hj2]
    · rw [hl p.1 h1, zero_mul, zero_mul]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ k => k) = 1
    · have hj2 : I.card + 2 * (p.2.sum fun _ k => k) ≠ j := by omega
      rw [if_neg hj2, mul_zero]
    · rw [hl p.1 h1, zero_mul]
lemma z136 {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ} (hj : j < 2)
    {l : MvPolynomial (Fin d) K} (hl : z10 1 l)
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 j (l • x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [z44, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, z26]
  split_ifs with he
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    have hne1 : p.1.sum (fun _ k => k) ≠ 1 := by omega
    rw [hl p.1 hne1, zero_mul]
  · rfl
lemma z108.smul_homog1 {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ}
    {l : MvPolynomial (Fin d) K} (hl : z10 1 l)
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z108 j x) :
    z108 (j + 2) (l • x) := by
  rw [← hx.jProj_eq, z151 j hl x]
  exact z197 (j + 2) (l • x)
lemma z125 {K : Type*} [CommRing K] {d m n p : ℕ} (j : ℕ)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ (z75 j x) =
      z75 (j + 1) (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [z0.z21, z0.z21, jProj_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jProj_add]
  have h1 : z0.mulA (z1.z3 (fun a => MvPolynomial.C (u i a)))
      (z0.eps i (z75 j x)) =
      z75 (j + 1) (z0.mulA (z1.z3 (fun a => MvPolynomial.C (u i a)))
        (z0.eps i x)) := by
    rw [← z1.z92 MvPolynomial.C (u i), jProj_eps, z257]
  have h2 : τ i • z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u i a))) ^ (p - 1))
      (z0.iota i (z75 j x)) =
      z75 (j + 1) (τ i • z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u i a))) ^ (p - 1))
        (z0.iota i x)) := by
    cases j with
    | zero =>
      rw [iota_jProj_zero, z0.z25, smul_zero,
        z136 (by omega : 0 + 1 < 2) (hτ i)]
    | succ k =>
      rw [← z1.z92 MvPolynomial.C (u i), ← map_pow,
        jProj_iota_succ, z257, z151 k (hτ i)]
  rw [h1, h2]
lemma z256 {K : Type*} [CommRing K] {d m n p : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    (x : z0 (MvPolynomial (Fin d) K) m n) :
    z75 0 (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ x) = 0 := by
  rw [z0.z21, jProj_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [jProj_add, ← z1.z92 MvPolynomial.C (u i), ← z257,
    jProj_zero_eps, z0.z25, zero_add,
    z136 (by omega : 0 < 2) (hτ i)]
lemma z108.z2 {K : Type*} [CommRing K] {d m n p j : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    {x : z0 (MvPolynomial (Fin d) K) m n} (hx : z108 j x) :
    z108 (j + 1) (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [← hx.jProj_eq, z125 j u τ hτ x]
  exact z197 (j + 1) _
lemma z297 {K : Type*} [CommRing K] {d m n j : ℕ}
    {x : z0 (MvPolynomial (Fin (d + 1)) K) m n} (hx : z108 j x) :
    z108 j (z0.z19 (z9 K d) x) := by
  intro S I e' hne
  simp only [z0.z56, z156] at hne
  have h1 := hx S I (Finsupp.mapDomain Fin.succ e') hne
  rwa [z196] at h1
lemma jProj_isBoundary {K : Type*} [CommRing K] {d m n p : ℕ} (j : ℕ)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    {h : ℤ} {x : z0 (MvPolynomial (Fin d) K) m n}
    (hx : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h x) :
    z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h (z75 j x) := by
  rcases hx with ⟨y, hy_wt, rfl⟩
  cases j with
  | zero =>
    rw [z256 u τ hτ y]
    exact z5.zero
  | succ k =>
    exact ⟨z75 k y, z207 k hy_wt, z125 k u τ hτ y⟩
lemma z141 {K : Type*} [CommRing K] {d m n p : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, z10 1 (τ i))
    {h : ℤ} {z : z0 (MvPolynomial (Fin d) K) m n}
    (hz : z28 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h z)
    (hnb : ¬ z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h z) :
    ∃ j : ℕ,
      let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
      let z' := z75 j z
      z28 p D h z' ∧
      z108 j z' ∧
      ¬ z5 p D h z' ∧
      ∀ l : MvPolynomial (Fin d) K, z10 1 l →
        z5 p D h (l • z) → z5 p D h (l • z') := by
  let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
  obtain ⟨J, hsum⟩ := exists_sum_jProj z
  have hex : ∃ j ∈ Finset.range J, ¬ z5 p D h (z75 j z) := by
    by_contra hall
    push_neg at hall
    apply hnb
    rw [hsum]
    exact z5.sum (Finset.range J) (fun j => z75 j z) hall
  rcases hex with ⟨j, _, hj_nb⟩
  refine ⟨j, ?_, z197 j z, hj_nb, ?_⟩
  · refine ⟨z207 j hz.1, ?_⟩
    show D (z75 j z) = 0
    rw [z125 j u τ hτ z, hz.2, jProj_zero]
  · intro l hl hlb
    show z5 p D h (l • z75 j z)
    rw [z151 j hl z]
    exact jProj_isBoundary (j + 2) u τ hτ hlb
lemma z185 {K : Type*} [CommRing K] {d m n p jw : ℕ}
    [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin (d + 1)) K)
    (hτ : ∀ i, z10 1 (τ i))
    {b : ℤ} {w : z0 (MvPolynomial (Fin (d + 1)) K) m n}
    (hjw : z108 jw w)
    (hvan : z8 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) (b - (p : ℤ)))
    (hlw : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b
      ((MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w)) :
    let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
    let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a)) (fun i => z9 K d (τ i))
    ∃ z : z0 (MvPolynomial (Fin (d + 1)) K) m n,
      z0.z6 p (b - (p : ℤ)) z ∧
      z108 (jw + 1) z ∧
      D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w ∧
      z28 p D' (b - (p : ℤ)) (z0.z19 (z9 K d) z) ∧
      z108 (jw + 1) (z0.z19 (z9 K d) z) ∧
      ∀ r : MvPolynomial (Fin (d + 1)) K,
        z5 p D' (b - (p : ℤ)) (z9 K d r • z0.z19 (z9 K d) z) ↔
          z5 p D b (r • w) := by
  let _ : CharP (MvPolynomial (Fin (d + 1)) K) p := z167
  let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
  let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a)) (fun i => z9 K d (τ i))
  rcases hlw with ⟨z₀, hz₀_wt, hDz₀⟩
  let z := z75 (jw + 1) z₀
  have hz_wt : z0.z6 p (b - (p : ℤ)) z := z207 (jw + 1) hz₀_wt
  have hz_j : z108 (jw + 1) z := z197 (jw + 1) z₀
  have hDz : D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w := by
    show D (z75 (jw + 1) z₀) = _
    rw [z125 (jw + 1) u τ hτ z₀, hDz₀]
    exact (hjw.smul_homog1 (z10.X (0 : Fin (d + 1)))).jProj_eq
  have hcomm : ∀ x, z0.z19 (z9 K d) (D x) = D' (z0.z19 (z9 K d) x) := by
    intro x
    have h1 := z0.z31 (z9 K d) p
      (fun i a => MvPolynomial.C (u i a)) τ x
    simpa only [z180] using h1
  have hann := z168
    (z9 K d) (z59 K d)
    (MvPolynomial.X (0 : Fin (d + 1))) (z96 (0 : Fin (d + 1)))
    (z109 K d)
    D D'
    (fun h' x hx => z0.z49 hp.one_le _ _ hx)
    (fun x => z0.z83 hp _ _ x)
    hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hz_j, hDz, hann.1, z297 hz_j, hann.2⟩
lemma z220 {K : Type*} [CommRing K] {m n j : ℕ}
    {x : z0 (MvPolynomial (Fin 0) K) m n} (hj : z108 j x) (hx : x ≠ 0) :
    j ≤ n ∧ ∀ S I, x (S, I) ≠ 0 → I.card = j := by
  have hcard : ∀ S I, x (S, I) ≠ 0 → I.card = j := by
    intro S I hSI
    have hex : ∃ e : Fin 0 →₀ ℕ, (x (S, I)).coeff e ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hSI
      ext e
      rw [hall e, z26]
    rcases hex with ⟨e, he⟩
    have he0 : e = 0 := Finsupp.ext fun i => i.elim0
    have h1 := hj S I e he
    rw [he0, Finsupp.sum_zero_index, mul_zero, add_zero] at h1
    exact h1
  refine ⟨?_, hcard⟩
  have hex : ∃ q : Finset (Fin m) × Finset (Fin n), x q ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext hall)
  rcases hex with ⟨⟨S, I⟩, hSI⟩
  rw [← hcard S I hSI]
  exact Finset.card_le_univ I |>.trans (by simp)
lemma z258 {K : Type*} [CommRing K] {m n p : ℕ} {h : ℤ}
    {x : z0 (MvPolynomial (Fin 0) K) m n}
    (hj : z108 n x) (hw : z0.z6 p h x) (hx : x ≠ 0) :
    ((p : ℤ) - 2) * (n : ℤ) ≤ h := by
  have hex : ∃ q : Finset (Fin m) × Finset (Fin n), x q ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext hall)
  rcases hex with ⟨⟨S, I⟩, hSI⟩
  have hI : I.card = n := (z220 hj hx).2 S I hSI
  have hwt : z0.z18 p S I = h := by
    by_contra hne
    exact hSI (hw S I hne)
  rw [← hwt, z0.z18, hI]
  linarith [Nat.cast_nonneg (α := ℤ) S.card]
end PolyGrading
section Lemma4
structure z4 (R : Type*) [CommRing R] where
  bound : ℕ
  idx : ℕ → Type
  [fin : ∀ i, Fintype (idx i)]
  [dec : ∀ i, DecidableEq (idx i)]
  idx_empty : ∀ i > bound, IsEmpty (idx i)
  d : ∀ i, Matrix (idx (i + 1)) (idx i) R
  d_sq : ∀ i, d (i + 1) * d i = 0
instance {R : Type*} [CommRing R] (C : z4 R) (i : ℕ) : Fintype (C.idx i) := C.fin i
instance {R : Type*} [CommRing R] (C : z4 R) (i : ℕ) : DecidableEq (C.idx i) := C.dec i
namespace z4
section BasicComplex
variable {R S : Type*} [CommRing R] [CommRing S]
private lemma matrix_map_mul {α β γ : Type*} [Fintype β]
    (φ : R →+* S) (A : Matrix α β R) (B : Matrix β γ R) :
    A.map φ * B.map φ = (A * B).map φ := by
  ext r c
  simp [Matrix.mul_apply, map_sum, map_mul]
private lemma z217 {α β : Type*} [Fintype β]
    (φ : R →+* S) (A : Matrix α β R) (v : β → R) :
    A.map φ *ᵥ (fun b => φ (v b)) = fun a => φ ((A *ᵥ v) a) := by
  ext a
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
def map (φ : R →+* S) (C : z4 R) : z4 S where
  bound := C.bound
  idx := C.idx
  fin := C.fin
  dec := C.dec
  idx_empty := C.idx_empty
  d i := (C.d i).map φ
  d_sq i := by
    rw [matrix_map_mul, C.d_sq i]
    ext r c; simp
def IsBdry (C : z4 R) : (k : ℕ) → (C.idx k → R) → Prop
  | 0, x => x = 0
  | k + 1, x => ∃ y : C.idx k → R, C.d k *ᵥ y = x
def z45 (C : z4 R) (k : ℕ) : Prop :=
  ∃ x : C.idx k → R, C.d k *ᵥ x = 0 ∧ ¬ C.IsBdry k x
lemma z279 (C : z4 R) (k : ℕ) : C.IsBdry k 0 := by
  cases k with
  | zero => rfl
  | succ k => exact ⟨0, Matrix.mulVec_zero _⟩
lemma isBdry_add (C : z4 R) {k : ℕ} {x y : C.idx k → R}
    (hx : C.IsBdry k x) (hy : C.IsBdry k y) : C.IsBdry k (x + y) := by
  cases k with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    simp [IsBdry, hx, hy]
  | succ k =>
    rcases hx with ⟨ux, rfl⟩
    rcases hy with ⟨uy, rfl⟩
    exact ⟨ux + uy, Matrix.mulVec_add _ ux uy⟩
def totalRank (C : z4 R) : ℕ :=
  ∑ i ∈ Finset.range (C.bound + 1), Fintype.card (C.idx i)
lemma z280 {C₁ C₂ : z4 R}
    (hidx : C₁.idx = C₂.idx)
    (hd : ∀ i r c, C₁.d i (hidx ▸ r) (hidx ▸ c) = C₂.d i r c)
    {k : ℕ} :
    C₁.z45 k ↔ C₂.z45 k := by
  cases C₁ with
  | @mk b1 idx1 fin1 dec1 e1 d1 sq1 =>
  cases C₂ with
  | @mk b2 idx2 fin2 dec2 e2 d2 sq2 =>
  dsimp only at hidx hd
  subst hidx
  have hfin : fin1 = fin2 := funext fun i => Subsingleton.elim _ _
  subst hfin
  have hdec : dec1 = dec2 := funext fun i => Subsingleton.elim _ _
  subst hdec
  have hd' : ∀ i, d1 i = d2 i := fun i => by ext r c; exact hd i r c
  have hmul : ∀ i (v : idx1 i → R), d1 i *ᵥ v = d2 i *ᵥ v := fun i v => by rw [hd' i]
  have hbdry : ∀ (k : ℕ) (x : idx1 k → R),
      IsBdry ⟨b1, idx1, e1, d1, sq1⟩ k x ↔ IsBdry ⟨b2, idx1, e2, d2, sq2⟩ k x := by
    intro k x
    cases k with
    | zero => rfl
    | succ k => simp only [IsBdry, hmul]
  simp only [z45, hmul, hbdry]
end BasicComplex
section SchurElim
variable {R : Type*} [CommRing R]
def elimKeep (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    (i : ℕ) (x : idx i) : Prop :=
  (∀ h : i = i₀, h ▸ x ≠ b₀) ∧ (∀ h : i = i₀ + 1, h ▸ x ≠ a₀)
abbrev elimIdx (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (i : ℕ) : Type :=
  { x : C.idx i // elimKeep C.idx i₀ a₀ b₀ i x }
lemma z157 (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀) (x : idx i₀) :
    elimKeep idx i₀ a₀ b₀ i₀ x ↔ x ≠ b₀ := by
  constructor
  · intro h; exact h.1 rfl
  · intro hx
    refine ⟨fun h => ?_, fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_self i₀))⟩
    cases h; exact hx
lemma z99 (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    (x : idx (i₀ + 1)) :
    elimKeep idx i₀ a₀ b₀ (i₀ + 1) x ↔ x ≠ a₀ := by
  constructor
  · intro h; exact h.2 rfl
  · intro hx
    refine ⟨fun h => absurd h (Nat.succ_ne_self i₀), fun h => ?_⟩
    cases h; exact hx
lemma z162 (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    {i : ℕ} (h1 : i ≠ i₀) (h2 : i ≠ i₀ + 1) (x : idx i) :
    elimKeep idx i₀ a₀ b₀ i x :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩
private lemma z50 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (f : C.idx i₀ → R) :
    ∑ x : C.idx i₀, f x = f b₀ + ∑ x : elimIdx C i₀ a₀ b₀ i₀, f x.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b₀)]
  congr 1
  refine Finset.sum_bij
    (fun x hx => ⟨x, (z157 C.idx i₀ a₀ b₀ x).mpr (Finset.mem_erase.mp hx).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨(z157 C.idx i₀ a₀ b₀ x.1).mp x.2,
      Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)
private lemma z57 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (f : C.idx (i₀ + 1) → R) :
    ∑ x : C.idx (i₀ + 1), f x = f a₀ + ∑ x : elimIdx C i₀ a₀ b₀ (i₀ + 1), f x.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
  congr 1
  refine Finset.sum_bij
    (fun x hx => ⟨x, (z99 C.idx i₀ a₀ b₀ x).mpr (Finset.mem_erase.mp hx).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨(z99 C.idx i₀ a₀ b₀ x.1).mp x.2,
      Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)
private lemma z138 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) {i : ℕ} (h1 : i ≠ i₀) (h2 : i ≠ i₀ + 1)
    (f : C.idx i → R) :
    ∑ x : elimIdx C i₀ a₀ b₀ i, f x.1 = ∑ x : C.idx i, f x := by
  refine Finset.sum_nbij' (fun x => x.1)
    (fun x => ⟨x, z162 C.idx i₀ a₀ b₀ h1 h2 x⟩) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
def elimDiff (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (i : ℕ) :
    Matrix (elimIdx C i₀ a₀ b₀ (i + 1)) (elimIdx C i₀ a₀ b₀ i) R :=
  fun r c =>
    if h : i = i₀ then
      let r' : C.idx (i₀ + 1) := (congrArg (· + 1) h) ▸ r.1
      let c' : C.idx i₀ := h ▸ c.1
      C.d i₀ r' c' - C.d i₀ r' b₀ * (↑u⁻¹ : R) * C.d i₀ a₀ c'
    else
      C.d i r.1 c.1
lemma z158 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (r : elimIdx C i₀ a₀ b₀ (i₀ + 1)) (c : elimIdx C i₀ a₀ b₀ i₀) :
    elimDiff C i₀ a₀ b₀ u i₀ r c =
      C.d i₀ r.1 c.1 - C.d i₀ r.1 b₀ * (↑u⁻¹ : R) * C.d i₀ a₀ c.1 := by
  simp [elimDiff]
lemma z70 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) {i : ℕ} (hi : i ≠ i₀)
    (r : elimIdx C i₀ a₀ b₀ (i + 1)) (c : elimIdx C i₀ a₀ b₀ i) :
    elimDiff C i₀ a₀ b₀ u i r c = C.d i r.1 c.1 := by
  simp [elimDiff, hi]
def elim (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) : z4 R where
  bound := C.bound
  idx i := elimIdx C i₀ a₀ b₀ i
  fin i := inferInstance
  dec i := inferInstance
  idx_empty i hi := ⟨fun x => (C.idx_empty i hi).false x.1⟩
  d := elimDiff C i₀ a₀ b₀ u
  d_sq i := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases h1 : i = i₀
    · subst h1
      have hne : i + 1 ≠ i := Nat.succ_ne_self i
      have hsq1 : (C.d (i + 1) * C.d i) r.1 c.1 = 0 := by
        rw [C.d_sq i]; rfl
      have hsq2 : (C.d (i + 1) * C.d i) r.1 b₀ = 0 := by
        rw [C.d_sq i]; rfl
      rw [Matrix.mul_apply, z57 C i a₀ b₀] at hsq1 hsq2
      rw [hu] at hsq2
      have hterm : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          elimDiff C i a₀ b₀ u (i + 1) r a * elimDiff C i a₀ b₀ u i a c =
          (∑ a : elimIdx C i a₀ b₀ (i + 1), C.d (i + 1) r.1 a.1 * C.d i a.1 c.1) -
          (∑ a : elimIdx C i a₀ b₀ (i + 1), C.d (i + 1) r.1 a.1 * C.d i a.1 b₀) *
            ((↑u⁻¹ : R) * C.d i a₀ c.1) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [z70 C i a₀ b₀ u hne, z158]
        ring
      rw [hterm]
      have hsum1 : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          C.d (i + 1) r.1 a.1 * C.d i a.1 c.1 = -(C.d (i + 1) r.1 a₀ * C.d i a₀ c.1) :=
        eq_neg_of_add_eq_zero_right hsq1
      have hsum2 : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          C.d (i + 1) r.1 a.1 * C.d i a.1 b₀ = -(C.d (i + 1) r.1 a₀ * (u : R)) :=
        eq_neg_of_add_eq_zero_right hsq2
      rw [hsum1, hsum2]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc -(C.d (i + 1) r.1 a₀ * C.d i a₀ c.1) -
            -(C.d (i + 1) r.1 a₀ * (u : R)) * ((↑u⁻¹ : R) * C.d i a₀ c.1)
          = C.d (i + 1) r.1 a₀ * (((u : R) * (↑u⁻¹ : R)) * C.d i a₀ c.1 - C.d i a₀ c.1) := by ring
        _ = 0 := by rw [huinv, one_mul, sub_self, mul_zero]
    · by_cases h2 : i + 1 = i₀
      · subst h2
        have hsq1 : (C.d (i + 1) * C.d i) r.1 c.1 = 0 := by
          rw [C.d_sq i]; rfl
        have hsq2 : (C.d (i + 1) * C.d i) a₀ c.1 = 0 := by
          rw [C.d_sq i]; rfl
        rw [Matrix.mul_apply, z50 C (i + 1) a₀ b₀] at hsq1 hsq2
        rw [hu] at hsq2
        have hterm : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            elimDiff C (i + 1) a₀ b₀ u (i + 1) r b * elimDiff C (i + 1) a₀ b₀ u i b c =
            (∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1), C.d (i + 1) r.1 b.1 * C.d i b.1 c.1) -
            (C.d (i + 1) r.1 b₀ * (↑u⁻¹ : R)) *
              (∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1), C.d (i + 1) a₀ b.1 * C.d i b.1 c.1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [z158, z70 C (i + 1) a₀ b₀ u h1]
          ring
        rw [hterm]
        have hsum1 : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            C.d (i + 1) r.1 b.1 * C.d i b.1 c.1 = -(C.d (i + 1) r.1 b₀ * C.d i b₀ c.1) :=
          eq_neg_of_add_eq_zero_right hsq1
        have hsum2 : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            C.d (i + 1) a₀ b.1 * C.d i b.1 c.1 = -((u : R) * C.d i b₀ c.1) :=
          eq_neg_of_add_eq_zero_right hsq2
        rw [hsum1, hsum2]
        have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
        calc -(C.d (i + 1) r.1 b₀ * C.d i b₀ c.1) -
              C.d (i + 1) r.1 b₀ * (↑u⁻¹ : R) * -((u : R) * C.d i b₀ c.1)
            = C.d (i + 1) r.1 b₀ * (((↑u⁻¹ : R) * (u : R)) * C.d i b₀ c.1 - C.d i b₀ c.1) := by ring
          _ = 0 := by rw [huinv, one_mul, sub_self, mul_zero]
      · have h3 : i + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
        have hsum : ∑ b : elimIdx C i₀ a₀ b₀ (i + 1),
            elimDiff C i₀ a₀ b₀ u (i + 1) r b * elimDiff C i₀ a₀ b₀ u i b c =
            ∑ b : C.idx (i + 1), C.d (i + 1) r.1 b * C.d i b c.1 := by
          trans (∑ b : elimIdx C i₀ a₀ b₀ (i + 1), C.d (i + 1) r.1 b.1 * C.d i b.1 c.1)
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [z70 C i₀ a₀ b₀ u h2, z70 C i₀ a₀ b₀ u h1]
          · exact z138 C i₀ a₀ b₀ h2 h3 (fun b => C.d (i + 1) r.1 b * C.d i b c.1)
        rw [hsum, ← Matrix.mul_apply, C.d_sq i]
        rfl
lemma elim_totalRank_lt (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) :
    (C.elim i₀ a₀ b₀ u hu).totalRank < C.totalRank := by
  have hi0_le : i₀ + 1 ≤ C.bound := by
    by_contra hgt
    push_neg at hgt
    exact (C.idx_empty (i₀ + 1) hgt).false a₀
  have hmem : i₀ ∈ Finset.range (C.bound + 1) := Finset.mem_range.mpr (by omega)
  have hle : ∀ i ∈ Finset.range (C.bound + 1),
      Fintype.card ((C.elim i₀ a₀ b₀ u hu).idx i) ≤ Fintype.card (C.idx i) := fun i _ =>
    Fintype.card_subtype_le _
  have hlt : Fintype.card ((C.elim i₀ a₀ b₀ u hu).idx i₀) < Fintype.card (C.idx i₀) := by
    apply Fintype.card_subtype_lt
    intro hkeep
    exact (z157 C.idx i₀ a₀ b₀ b₀).mp hkeep rfl
  exact Finset.sum_lt_sum hle ⟨i₀, hmem, hlt⟩
def elimF (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (k : ℕ) (v : C.idx k → R) :
    elimIdx C i₀ a₀ b₀ k → R :=
  fun r =>
    if h : k = i₀ + 1 then
      v r.1 - C.d i₀ (h ▸ r.1) b₀ * (↑u⁻¹ : R) * v (h.symm ▸ a₀)
    else
      v r.1
def elimG (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    C.idx k → R :=
  fun x =>
    if hk : elimKeep C.idx i₀ a₀ b₀ k x then
      w ⟨x, hk⟩
    else if h : k = i₀ then
      -(↑u⁻¹ : R) * ∑ c : elimIdx C i₀ a₀ b₀ i₀, C.d i₀ a₀ c.1 * w (h.symm ▸ c)
    else
      0
private lemma z100 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (v : C.idx (i₀ + 1) → R) (r : elimIdx C i₀ a₀ b₀ (i₀ + 1)) :
    elimF C i₀ a₀ b₀ u (i₀ + 1) v r =
      v r.1 - C.d i₀ r.1 b₀ * (↑u⁻¹ : R) * v a₀ := by
  simp [elimF]
private lemma z94 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    {k : ℕ} (hk : k ≠ i₀ + 1) (v : C.idx k → R) (r : elimIdx C i₀ a₀ b₀ k) :
    elimF C i₀ a₀ b₀ u k v r = v r.1 := by
  simp [elimF, hk]
private lemma z77 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R)
    (x : C.idx k) (hx : elimKeep C.idx i₀ a₀ b₀ k x) :
    elimG C i₀ a₀ b₀ u k w x = w ⟨x, hx⟩ := by
  simp [elimG, hx]
private lemma elimG_b0 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (w : elimIdx C i₀ a₀ b₀ i₀ → R) :
    elimG C i₀ a₀ b₀ u i₀ w b₀ =
      -(↑u⁻¹ : R) * ∑ c : elimIdx C i₀ a₀ b₀ i₀, C.d i₀ a₀ c.1 * w c := by
  have hnot : ¬ elimKeep C.idx i₀ a₀ b₀ i₀ b₀ := fun h => (z157 C.idx i₀ a₀ b₀ b₀).mp h rfl
  simp [elimG, hnot]
private lemma elimG_a0 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (w : elimIdx C i₀ a₀ b₀ (i₀ + 1) → R) :
    elimG C i₀ a₀ b₀ u (i₀ + 1) w a₀ = 0 := by
  have hnot : ¬ elimKeep C.idx i₀ a₀ b₀ (i₀ + 1) a₀ :=
    fun h => (z99 C.idx i₀ a₀ b₀ a₀).mp h rfl
  simp [elimG, hnot]
private lemma elimF_zero (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (k : ℕ) :
    elimF C i₀ a₀ b₀ u k 0 = 0 := by
  ext r
  by_cases h : k = i₀ + 1
  · subst h; simp [z100]
  · simp [z94 C i₀ a₀ b₀ u h]
private lemma elimG_zero (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (k : ℕ) :
    elimG C i₀ a₀ b₀ u k 0 = 0 := by
  ext x
  simp only [elimG, Pi.zero_apply]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · rfl
private lemma elimF_elimG (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    elimF C i₀ a₀ b₀ u k (elimG C i₀ a₀ b₀ u k w) = w := by
  ext r
  by_cases h : k = i₀ + 1
  · subst h
    rw [z100, z77 _ _ _ _ _ _ _ r.1 r.2, elimG_a0, mul_zero, sub_zero]
  · rw [z94 _ _ _ _ _ h, z77 _ _ _ _ _ _ _ r.1 r.2]
private lemma elimF_comm (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    (k : ℕ) (v : C.idx k → R) :
    elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k v =
      elimF C i₀ a₀ b₀ u (k + 1) (C.d k *ᵥ v) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases h1 : k = i₀
  · subst h1
    rw [z100, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      z50 C k a₀ b₀, z50 C k a₀ b₀, hu]
    have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
    have hsum : ∑ c : elimIdx C k a₀ b₀ k,
        elimDiff C k a₀ b₀ u k r c * elimF C k a₀ b₀ u k v c =
        (∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
        C.d k r.1 b₀ * (↑u⁻¹ : R) *
          (∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [z158, z94 _ _ _ _ _ hne]
      ring
    rw [hsum]
    have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
    calc (∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            (∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1)
        = (C.d k r.1 b₀ * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            ((u : R) * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) +
          C.d k r.1 b₀ * (((↑u⁻¹ : R) * (u : R)) * v b₀ - v b₀) := by ring
      _ = (C.d k r.1 b₀ * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            ((u : R) * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) := by
          rw [huinv, one_mul, sub_self, mul_zero, add_zero]
  · by_cases h2 : k = i₀ + 1
    · subst h2
      have hne1 : i₀ + 1 ≠ i₀ := Nat.succ_ne_self i₀
      have hne2 : i₀ + 1 + 1 ≠ i₀ + 1 := Nat.succ_ne_self (i₀ + 1)
      rw [z94 _ _ _ _ _ hne2, Matrix.mulVec, dotProduct,
        z57 C i₀ a₀ b₀]
      have hsq : (C.d (i₀ + 1) * C.d i₀) r.1 b₀ = 0 := by rw [C.d_sq i₀]; rfl
      rw [Matrix.mul_apply, z57 C i₀ a₀ b₀, hu] at hsq
      have hsum_sq : ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1),
          C.d (i₀ + 1) r.1 a.1 * C.d i₀ a.1 b₀ = -(C.d (i₀ + 1) r.1 a₀ * (u : R)) :=
        eq_neg_of_add_eq_zero_right hsq
      have hterm : ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1),
          elimDiff C i₀ a₀ b₀ u (i₀ + 1) r a * elimF C i₀ a₀ b₀ u (i₀ + 1) v a =
          (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1) -
          (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * C.d i₀ a.1 b₀) *
            ((↑u⁻¹ : R) * v a₀) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [z70 C i₀ a₀ b₀ u hne1, z100]
        ring
      rw [hterm, hsum_sq]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1) -
            -(C.d (i₀ + 1) r.1 a₀ * (u : R)) * ((↑u⁻¹ : R) * v a₀)
          = C.d (i₀ + 1) r.1 a₀ * (((u : R) * (↑u⁻¹ : R)) * v a₀) +
            ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1 := by ring
        _ = C.d (i₀ + 1) r.1 a₀ * v a₀ +
            ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1 := by
            rw [huinv, one_mul]
    · have hne_succ : k + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
      rw [z94 _ _ _ _ _ hne_succ, Matrix.mulVec, dotProduct]
      trans (∑ c : elimIdx C i₀ a₀ b₀ k, C.d k r.1 c.1 * v c.1)
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [z70 C i₀ a₀ b₀ u h1, z94 _ _ _ _ _ h2]
      · exact z138 C i₀ a₀ b₀ h1 h2 (fun c => C.d k r.1 c * v c)
private lemma elimG_comm (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    C.d k *ᵥ elimG C i₀ a₀ b₀ u k w =
      elimG C i₀ a₀ b₀ u (k + 1) (elimDiff C i₀ a₀ b₀ u k *ᵥ w) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases h1 : k = i₀
  · subst h1
    rw [z50 C k a₀ b₀, elimG_b0]
    have hsum : ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * elimG C k a₀ b₀ u k w c.1 =
        ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c := by
      refine Finset.sum_congr rfl fun c _ => by rw [z77 _ _ _ _ _ _ _ c.1 c.2]
    rw [hsum]
    by_cases hra : r = a₀
    · rcases hra with rfl
      rw [elimG_a0, hu]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc (u : R) * (-(↑u⁻¹ : R) * ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c) +
            ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c
          = (1 - (u : R) * (↑u⁻¹ : R)) *
            ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c := by ring
        _ = 0 := by rw [huinv, sub_self, zero_mul]
    · have hkeep : elimKeep C.idx k a₀ b₀ (k + 1) r := (z99 C.idx k a₀ b₀ r).mpr hra
      rw [z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
      calc C.d k r b₀ * (-(↑u⁻¹ : R) * ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * w c) +
            ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c
          = (∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c) -
            (∑ c : elimIdx C k a₀ b₀ k, C.d k r b₀ * (↑u⁻¹ : R) * C.d k a₀ c.1 * w c) := by
            have : ∀ c : elimIdx C k a₀ b₀ k,
                C.d k r b₀ * (↑u⁻¹ : R) * C.d k a₀ c.1 * w c =
                (C.d k r b₀ * (↑u⁻¹ : R)) * (C.d k a₀ c.1 * w c) := fun _ => by ring
            simp_rw [this, ← Finset.mul_sum]
            ring
        _ = ∑ c : elimIdx C k a₀ b₀ k,
            elimDiff C k a₀ b₀ u k ⟨r, hkeep⟩ c * w c := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [z158]
            ring
  · by_cases h2 : k = i₀ + 1
    · subst h2
      have hne1 : i₀ + 1 ≠ i₀ := Nat.succ_ne_self i₀
      have hkeep : elimKeep C.idx i₀ a₀ b₀ (i₀ + 1 + 1) r :=
        z162 C.idx i₀ a₀ b₀ (by omega) (by omega) r
      rw [z57 C i₀ a₀ b₀, elimG_a0, mul_zero, zero_add,
        z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [z77 _ _ _ _ _ _ _ a.1 a.2, z70 C i₀ a₀ b₀ u hne1]
    · have hsum_lhs : ∑ c : C.idx k, C.d k r c * elimG C i₀ a₀ b₀ u k w c =
          ∑ c : elimIdx C i₀ a₀ b₀ k, C.d k r c.1 * w c := by
        rw [← z138 C i₀ a₀ b₀ h1 h2]
        refine Finset.sum_congr rfl fun c _ => by rw [z77 _ _ _ _ _ _ _ c.1 c.2]
      rw [hsum_lhs]
      by_cases h3 : k + 1 = i₀
      · subst h3
        by_cases hrb : r = b₀
        · rcases hrb with rfl
          rw [elimG_b0]
          have hrhs : -(↑u⁻¹ : R) *
              ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
                C.d (k + 1) a₀ c'.1 * (elimDiff C (k + 1) a₀ r u k *ᵥ w) c' =
              ∑ c : elimIdx C (k + 1) a₀ r k,
                (-(↑u⁻¹ : R) * ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
                  C.d (k + 1) a₀ c'.1 * C.d k c'.1 c.1) * w c := by
            simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [z70 C (k + 1) a₀ r u h1]
            ring
          rw [hrhs]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hsq : (C.d (k + 1) * C.d k) a₀ c.1 = 0 := by rw [C.d_sq k]; rfl
          rw [Matrix.mul_apply, z50 C (k + 1) a₀ r, hu] at hsq
          have hsum_sq : ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
              C.d (k + 1) a₀ c'.1 * C.d k c'.1 c.1 = -((u : R) * C.d k r c.1) :=
            eq_neg_of_add_eq_zero_right hsq
          rw [hsum_sq]
          have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
          calc C.d k r c.1 * w c
              = ((↑u⁻¹ : R) * (u : R)) * C.d k r c.1 * w c := by rw [huinv, one_mul]
            _ = (-(↑u⁻¹ : R) * -((u : R) * C.d k r c.1)) * w c := by ring
        · have hkeep : elimKeep C.idx (k + 1) a₀ b₀ (k + 1) r :=
            (z157 C.idx (k + 1) a₀ b₀ r).mpr hrb
          rw [z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [z70 C (k + 1) a₀ b₀ u h1]
      · have hne_succ : k + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
        have hkeep : elimKeep C.idx i₀ a₀ b₀ (k + 1) r :=
          z162 C.idx i₀ a₀ b₀ h3 hne_succ r
        rw [z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [z70 C i₀ a₀ b₀ u h1]
private lemma z224 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    {k : ℕ} {v : C.idx k → R} (hv : C.d k *ᵥ v = 0) :
    C.IsBdry k (v - elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k v)) := by
  by_cases h1 : k = i₀
  · subst h1
    have heq : v - elimG C k a₀ b₀ u k (elimF C k a₀ b₀ u k v) = 0 := by
      ext x
      rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
      by_cases hxb : x = b₀
      · rcases hxb with rfl
        rw [elimG_b0]
        have h0 : (C.d k *ᵥ v) a₀ = 0 := by rw [hv]; rfl
        rw [Matrix.mulVec, dotProduct, z50 C k a₀ x, hu] at h0
        have hsum_v : ∑ c : elimIdx C k a₀ x k,
            C.d k a₀ c.1 * elimF C k a₀ x u k v c = -((u : R) * v x) := by
          trans (∑ c : elimIdx C k a₀ x k, C.d k a₀ c.1 * v c.1)
          · refine Finset.sum_congr rfl fun c _ => by rw [z94 _ _ _ _ _ hne]
          · exact eq_neg_of_add_eq_zero_right h0
        rw [hsum_v]
        have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
        calc v x = ((↑u⁻¹ : R) * (u : R)) * v x := by rw [huinv, one_mul]
          _ = -(↑u⁻¹ : R) * -((u : R) * v x) := by ring
      · have hkeep : elimKeep C.idx k a₀ b₀ k x := (z157 C.idx k a₀ b₀ x).mpr hxb
        rw [z77 _ _ _ _ _ _ _ x hkeep, z94 _ _ _ _ _ hne]
    rw [heq]
    exact C.z279 k
  · by_cases h2 : k = i₀ + 1
    · subst h2
      let y : C.idx i₀ → R := fun b => if b = b₀ then (↑u⁻¹ : R) * v a₀ else 0
      refine ⟨y, ?_⟩
      ext a
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b₀]
      · simp only [y, if_pos rfl, Pi.sub_apply]
        by_cases haa : a = a₀
        · rcases haa with rfl
          rw [elimG_a0, sub_zero, hu, ← mul_assoc, Units.mul_inv, one_mul]
        · have hkeep : elimKeep C.idx i₀ a₀ b₀ (i₀ + 1) a :=
            (z99 C.idx i₀ a₀ b₀ a).mpr haa
          rw [z77 _ _ _ _ _ _ _ a hkeep, z100]
          ring
      · intro b _ hb; simp [y, hb]
      · intro hnot; exact absurd (Finset.mem_univ b₀) hnot
    · have heq : v - elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k v) = 0 := by
        ext x
        have hkeep : elimKeep C.idx i₀ a₀ b₀ k x := z162 C.idx i₀ a₀ b₀ h1 h2 x
        rw [Pi.sub_apply, Pi.zero_apply, z77 _ _ _ _ _ _ _ x hkeep,
          z94 _ _ _ _ _ h2, sub_self]
      rw [heq]
      exact C.z279 k
lemma z177 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) (k : ℕ) :
    C.z45 k ↔ (C.elim i₀ a₀ b₀ u hu).z45 k := by
  constructor
  · rintro ⟨x, hx_cyc, hx_nb⟩
    refine ⟨elimF C i₀ a₀ b₀ u k x, ?_, ?_⟩
    · change elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k x = 0
      rw [elimF_comm C i₀ a₀ b₀ u hu, hx_cyc, elimF_zero]
    · intro hbdry'
      apply hx_nb
      have hsub := z224 C i₀ a₀ b₀ u hu hx_cyc
      have hgf : C.IsBdry k (elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k x)) := by
        cases k with
        | zero =>
          change elimF C i₀ a₀ b₀ u 0 x = 0 at hbdry'
          change elimG C i₀ a₀ b₀ u 0 (elimF C i₀ a₀ b₀ u 0 x) = 0
          rw [hbdry', elimG_zero]
        | succ k =>
          rcases hbdry' with ⟨y', hy'⟩
          let y'' : elimIdx C i₀ a₀ b₀ k → R := y'
          have hy'' : elimDiff C i₀ a₀ b₀ u k *ᵥ y'' = elimF C i₀ a₀ b₀ u (k + 1) x := hy'
          refine ⟨elimG C i₀ a₀ b₀ u k y'', ?_⟩
          rw [elimG_comm C i₀ a₀ b₀ u hu k y'', hy'']
      have hadd := C.isBdry_add hsub hgf
      simpa [sub_add_cancel] using hadd
  · rintro ⟨x', hx'_cyc, hx'_nb⟩
    let x'' : elimIdx C i₀ a₀ b₀ k → R := x'
    have hx''_cyc : elimDiff C i₀ a₀ b₀ u k *ᵥ x'' = 0 := hx'_cyc
    refine ⟨elimG C i₀ a₀ b₀ u k x'', ?_, ?_⟩
    · rw [elimG_comm C i₀ a₀ b₀ u hu k x'', hx''_cyc, elimG_zero]
    · intro hbdry
      apply hx'_nb
      cases k with
      | zero =>
        change elimG C i₀ a₀ b₀ u 0 x'' = 0 at hbdry
        change x'' = 0
        rw [← elimF_elimG C i₀ a₀ b₀ u 0 x'', hbdry, elimF_zero]
      | succ k =>
        rcases hbdry with ⟨y, hy⟩
        refine ⟨elimF C i₀ a₀ b₀ u k y, ?_⟩
        change elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k y = x''
        rw [elimF_comm C i₀ a₀ b₀ u hu k y, hy, elimF_elimG]
lemma z223 {S : Type*} [CommRing S] (φ : R →+* S)
    (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) (k : ℕ) :
    ((C.elim i₀ a₀ b₀ u hu).map φ).z45 k ↔
      ((C.map φ).elim i₀ a₀ b₀ (Units.map φ.toMonoidHom u)
        (by change φ (C.d i₀ a₀ b₀) = φ (u : R); rw [hu])).z45 k := by
  refine z280 (R := S)
    (C₁ := (C.elim i₀ a₀ b₀ u hu).map φ)
    (C₂ := (C.map φ).elim i₀ a₀ b₀ (Units.map φ.toMonoidHom u)
      (by change φ (C.d i₀ a₀ b₀) = φ (u : R); rw [hu]))
    rfl ?_
  intro i r c
  let r' : elimIdx C i₀ a₀ b₀ (i + 1) := r
  let c' : elimIdx C i₀ a₀ b₀ i := c
  let r'' : elimIdx (C.map φ) i₀ a₀ b₀ (i + 1) := r
  let c'' : elimIdx (C.map φ) i₀ a₀ b₀ i := c
  change φ (elimDiff C i₀ a₀ b₀ u i r' c') =
    elimDiff (C.map φ) i₀ a₀ b₀ (Units.map φ.toMonoidHom u) i r'' c''
  by_cases hi : i = i₀
  · subst hi
    rw [z158 C i a₀ b₀ u r' c',
        z158 (C.map φ) i a₀ b₀ (Units.map φ.toMonoidHom u) r'' c'',
        map_sub, map_mul, map_mul]
    rfl
  · rw [z70 C i₀ a₀ b₀ u hi r' c',
        z70 (C.map φ) i₀ a₀ b₀ (Units.map φ.toMonoidHom u) hi r'' c'']
    rfl
end SchurElim
end z4
theorem lemma4_local {R : Type*} [CommRing R] [IsLocalRing R]
    (C : z4 R) (k : ℕ)
    (hC : C.z45 k) :
    (C.map (IsLocalRing.residue R)).z45 k := by
  suffices ∀ N : ℕ, ∀ C : z4 R, C.totalRank = N →
      C.z45 k → (C.map (IsLocalRing.residue R)).z45 k from
    this C.totalRank C rfl hC
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro C hN hH
    by_cases hunit : ∃ (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀), IsUnit (C.d i₀ a₀ b₀)
    · rcases hunit with ⟨i₀, a₀, b₀, u, hu⟩
      let C' := C.elim i₀ a₀ b₀ u hu.symm
      have hlt : C'.totalRank < N := hN ▸ C.elim_totalRank_lt i₀ a₀ b₀ u hu.symm
      have hH' : C'.z45 k := (C.z177 i₀ a₀ b₀ u hu.symm k).mp hH
      have hres' : (C'.map (IsLocalRing.residue R)).z45 k :=
        ih C'.totalRank hlt C' rfl hH'
      have hu' : (C.map (IsLocalRing.residue R)).d i₀ a₀ b₀ =
          ((Units.map (IsLocalRing.residue R).toMonoidHom u :
            (IsLocalRing.ResidueField R)ˣ) : IsLocalRing.ResidueField R) := by
        change IsLocalRing.residue R (C.d i₀ a₀ b₀) = IsLocalRing.residue R (u : R)
        rw [hu.symm]
      have hres_elim : ((C.map (IsLocalRing.residue R)).elim i₀ a₀ b₀
          (Units.map (IsLocalRing.residue R).toMonoidHom u) hu').z45 k :=
        (C.z223 (IsLocalRing.residue R) i₀ a₀ b₀ u hu.symm k).mp hres'
      exact ((C.map (IsLocalRing.residue R)).z177 i₀ a₀ b₀
        (Units.map (IsLocalRing.residue R).toMonoidHom u) hu' k).mpr hres_elim
    · push_neg at hunit
      have hd0 : ∀ i, (C.map (IsLocalRing.residue R)).d i = 0 := by
        intro i
        ext a b
        change IsLocalRing.residue R (C.d i a b) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        by_contra hnot
        exact hunit i a b (IsLocalRing.notMem_maximalIdeal.mp hnot)
      rcases hH with ⟨x, _, hx_nb⟩
      have hxne : x ≠ 0 := fun h0 => hx_nb (h0 ▸ C.z279 k)
      have hex : ∃ c₀ : C.idx k, x c₀ ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hxne (funext hall)
      rcases hex with ⟨c₀, _⟩
      let c₀' : (C.map (IsLocalRing.residue R)).idx k := c₀
      let e : (C.map (IsLocalRing.residue R)).idx k → IsLocalRing.ResidueField R :=
        fun c => if c = c₀' then 1 else 0
      refine ⟨e, ?_, ?_⟩
      · rw [hd0 k, Matrix.zero_mulVec]
      · intro hbdry
        have he1 : e c₀' = 1 := if_pos rfl
        cases k with
        | zero =>
          change e = 0 at hbdry
          have h0 : e c₀' = 0 := congrFun hbdry c₀'
          exact one_ne_zero (he1.symm.trans h0)
        | succ k =>
          rcases hbdry with ⟨y, hy⟩
          rw [hd0 k, Matrix.zero_mulVec] at hy
          have h0 : e c₀' = 0 := (congrFun hy c₀').symm
          exact one_ne_zero (he1.symm.trans h0)
lemma z189 {R : Type*} [CommRing R] (J : Ideal R) (f : R)
    (hf : ∀ k : ℕ, f ^ k ∉ J) :
    ∃ P : Ideal R, P.IsPrime ∧ J ≤ P ∧ f ∉ P := by
  have hdisj : Disjoint (J : Set R) (Submonoid.powers f : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxJ ⟨k, rfl⟩
    exact hf k hxJ
  obtain ⟨P, hP, hJP, hPdisj⟩ := Ideal.exists_le_prime_disjoint J (Submonoid.powers f) hdisj
  refine ⟨P, hP, hJP, ?_⟩
  intro hfP
  exact Set.disjoint_left.mp hPdisj hfP ⟨1, pow_one f⟩
section KoszulBridge
private def z72 {R : Type*} [CommRing R] {m n : ℕ}
    (q : Finset (Fin m) × Finset (Fin n)) : z0 R m n :=
  fun q' => if q' = q then 1 else 0
private lemma z291 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n : ℕ} (q : Finset (Fin m) × Finset (Fin n)) :
    z0.z19 φ (z72 q) = z72 q := by
  ext q'
  simp only [z0.z56, z72]
  split_ifs <;> simp
private abbrev strandIdx (m n p r i : ℕ) : Type :=
  { q : Finset (Fin m) × Finset (Fin n) //
      z0.z18 p q.1 q.2 = (r : ℤ) + (i : ℤ) * (p : ℤ) }
private def z29 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) : z0 R m n :=
  fun q =>
    if hq : z0.z18 p q.1 q.2 = (r : ℤ) + (i : ℤ) * (p : ℤ) then
      v ⟨q, hq⟩
    else 0
private def z66 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (x : z0 R m n) : strandIdx m n p r i → R :=
  fun q => x q.1
private lemma z116 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    z0.z6 p ((r : ℤ) + (i : ℤ) * (p : ℤ)) (z29 p r i v) := by
  intro S I hne
  simp [z29, hne]
private lemma z58 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    z66 p r i (z29 p r i v) = v := by
  ext ⟨q, hq⟩
  simp [z66, z29, hq]
private lemma z105 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    {x : z0 R m n} (hx : z0.z6 p ((r : ℤ) + (i : ℤ) * (p : ℤ)) x) :
    z29 p r i (z66 p r i x) = x := by
  ext ⟨S, I⟩
  simp only [z29, z66]
  split_ifs with hq
  · rfl
  · exact (hx S I hq).symm
private lemma z300 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    z29 p r i v = ∑ q : strandIdx m n p r i, v q • z72 q.1 := by
  ext q'
  rw [Finset.sum_apply]
  simp only [z29, Pi.smul_apply, smul_eq_mul, z72]
  by_cases hq' : z0.z18 p q'.1 q'.2 = (r : ℤ) + (i : ℤ) * (p : ℤ)
  · rw [dif_pos hq']
    rw [Finset.sum_eq_single (⟨q', hq'⟩ : strandIdx m n p r i)]
    · simp
    · intro b _ hne
      have hval : q' ≠ b.1 := fun h => hne (Subtype.ext h.symm)
      simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hq']
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hval : q' ≠ b.1 := fun h => hq' (h ▸ b.2)
    simp [hval]
private def z15 {R : Type*} [CommRing R] {m n : ℕ}
    (p r : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ) :
    Matrix (strandIdx m n p r (i + 1)) (strandIdx m n p r i) R :=
  fun q₁ q₂ => z0.z2 p u τ (z72 q₂.1) q₁.1
private lemma z37 {R : Type*} [CommRing R] {m n p r : ℕ}
    (hp : 1 ≤ p) (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ)
    (v : strandIdx m n p r i → R) :
    z29 p r (i + 1) (z15 p r u τ i *ᵥ v) =
      z0.z2 p u τ (z29 p r i v) := by
  have hwt : z0.z6 p ((r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p : ℤ))
      (z0.z2 p u τ (z29 p r i v)) := by
    have h1 := z0.z49 hp u τ (z116 p r i v)
    have heq : (r : ℤ) + (i : ℤ) * (p : ℤ) + (p : ℤ) = (r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p : ℤ) := by
      push_cast; ring
    rwa [heq] at h1
  rw [← z105 p r (i + 1) hwt]
  congr 1
  ext q₁
  rw [Matrix.mulVec, dotProduct, z66, z300 p r i v, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl
private def z187 {R : Type*} [CommRing R] {m n p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : 2 < p) (r : ℕ)
    (u : Fin n → Fin m → R) (τ : Fin n → R) : z4 R where
  bound := 2 * m + p * n
  idx i := strandIdx m n p r i
  fin i := inferInstance
  dec i := inferInstance
  idx_empty i hi := ⟨fun ⟨⟨S, I⟩, hwt⟩ => by
    dsimp only at hwt
    unfold z0.z18 at hwt
    have hS : S.card ≤ m := Finset.card_le_univ S |>.trans (by simp)
    have hI : I.card ≤ n := Finset.card_le_univ I |>.trans (by simp)
    have h1 : (p : ℤ) * (I.card : ℤ) ≤ (p : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hI) (Int.natCast_nonneg p)
    have h2 : ((p : ℤ) - 2) * (I.card : ℤ) ≤ (p : ℤ) * (I.card : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg I.card)
    have h3 : (i : ℤ) ≤ (i : ℤ) * (p : ℤ) := by nlinarith
    have h4 : (2 * m + p * n : ℕ) < i := hi
    have h5 : (2 : ℤ) * (m : ℤ) + (p : ℤ) * (n : ℤ) < (i : ℤ) := by
      exact_mod_cast h4
    omega⟩
  d i := z15 p r u τ i
  d_sq i := by
    ext q₀ q₂
    rw [Matrix.mul_apply, Matrix.zero_apply]
    let v : strandIdx m n p r i → R := fun q => if q = q₂ then 1 else 0
    have hemb : z29 p r i v = z72 q₂.1 := by
      ext q'
      simp only [z29, z72, v]
      by_cases hq' : q' = q₂.1
      · subst hq'
        rw [dif_pos q₂.2, if_pos rfl, if_pos rfl]
      · rw [if_neg hq']
        split_ifs with hw hsub
        · exact absurd (congrArg Subtype.val hsub) hq'
        · rfl
        · rfl
    have h0 : z0.z2 p u τ (z0.z2 p u τ (z29 p r i v)) = 0 :=
      z0.z83 hp u τ _
    rw [← z37 hp.one_le u τ i v,
        ← z37 hp.one_le u τ (i + 1)] at h0
    have h0' := congrFun (congrArg (z66 p r (i + 2)) h0) q₀
    rw [z58, z66] at h0'
    change (z15 p r u τ (i + 1) *ᵥ (z15 p r u τ i *ᵥ v)) q₀ = 0 at h0'
    rw [Matrix.mulVec_mulVec] at h0'
    rw [← h0', Matrix.mulVec, dotProduct, Finset.sum_eq_single q₂]
    · simp [v, Matrix.mul_apply]
    · intro b _ hne; simp [v, hne]
    · intro hnot; exact absurd (Finset.mem_univ q₂) hnot
private lemma z205 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n p : ℕ} [CharP R p] (hp : p.Prime) (hp2 : 2 < p) (r : ℕ)
    (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ) :
    ((z187 hp hp2 r u τ).map φ).d i =
      z15 p r (fun j a => φ (u j a)) (fun j => φ (τ j)) i := by
  ext q₁ q₂
  change φ (z0.z2 p u τ (z72 q₂.1) q₁.1) =
    z0.z2 p (fun j a => φ (u j a)) (fun j => φ (τ j)) (z72 q₂.1) q₁.1
  have h1 := congrFun (z0.z31 φ p u τ (z72 q₂.1)) q₁.1
  simpa only [z0.z56, z291] using h1
private lemma elemWeight_nonneg {m n p : ℕ} (hp2 : 2 < p)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    0 ≤ z0.z18 p S I := by
  unfold z0.z18
  have h1 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
  nlinarith [Nat.cast_nonneg (α := ℤ) S.card, Nat.cast_nonneg (α := ℤ) I.card]
private lemma z143 {R : Type*} [CommRing R] {m n p : ℕ} (hp2 : 2 < p)
    {h : ℤ} (hneg : h < 0) {x : z0 R m n} (hx : z0.z6 p h x) :
    x = 0 := by
  ext ⟨S, I⟩
  exact hx S I (ne_of_gt (lt_of_lt_of_le hneg (elemWeight_nonneg hp2 S I)))
end KoszulBridge
theorem z292 {R : Type*} [CommRing R] {m n p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → R) (τ : Fin n → R)
    (h : ℤ) (z : z0 R m n)
    (hz : z28 p (z0.z2 p u τ) h z)
    (P : Ideal R) [P.IsPrime]
    (hAnn : z265 p (z0.z2 p u τ) h z ≤ P) :
    let ψ : R →+* IsLocalRing.ResidueField (Localization.AtPrime P) :=
      (IsLocalRing.residue (Localization.AtPrime P)).comp (algebraMap R (Localization.AtPrime P))
    z55 p
      (z0.z2 p (fun i a => ψ (u i a)) (fun i => ψ (τ i))) h := by
  intro ψ
  have hh_nonneg : 0 ≤ h := by
    by_contra hlt
    push_neg at hlt
    have hz0 : z = 0 := z143 hp2 hlt hz.1
    have h1mem : (1 : R) ∈ P := by
      apply hAnn
      rw [z195, one_smul, hz0]
      exact z5.zero
    exact (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h1mem isUnit_one)
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = h.toNat % p := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : ℕ, k₀ = h.toNat / p := ⟨_, rfl⟩
  have hr_lt : r < p := hr_def ▸ Nat.mod_lt _ hp.pos
  have hh_eq : h = (r : ℤ) + (k₀ : ℤ) * (p : ℤ) := by
    have hdiv : r + k₀ * p = h.toNat := by
      rw [hr_def, hk₀_def]
      have := Nat.div_add_mod h.toNat p
      linarith
    have hto : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh_nonneg
    have hdivZ : (r : ℤ) + (k₀ : ℤ) * (p : ℤ) = (h.toNat : ℤ) := by exact_mod_cast hdiv
    linarith
  let C : z4 R := z187 hp hp2 r u τ
  let ι : R →+* Localization.AtPrime P := algebraMap R (Localization.AtPrime P)
  let C_loc : z4 (Localization.AtPrime P) := C.map ι
  have hloc : C_loc.z45 k₀ := by
    let x₀ : strandIdx m n p r k₀ → R := z66 p r k₀ z
    have hz_wt : z0.z6 p ((r : ℤ) + (k₀ : ℤ) * (p : ℤ)) z := hh_eq ▸ hz.1
    have hx₀_emb : z29 p r k₀ x₀ = z := z105 p r k₀ hz_wt
    have hx₀_cyc : z15 p r u τ k₀ *ᵥ x₀ = 0 := by
      have h1 := z37 hp.one_le u τ k₀ x₀
      rw [hx₀_emb, hz.2] at h1
      have h2 := congrArg (z66 p r (k₀ + 1)) h1
      rw [z58] at h2
      exact h2
    let x_loc : strandIdx m n p r k₀ → Localization.AtPrime P := fun q => ι (x₀ q)
    refine ⟨x_loc, ?_, ?_⟩
    · change (z15 p r u τ k₀).map ι *ᵥ (fun q => ι (x₀ q)) = 0
      rw [z4.z217, hx₀_cyc]
      ext q; simp
    · intro hbdry
      cases k₀ with
      | zero =>
        change x_loc = 0 at hbdry
        have hzero : ∀ q : strandIdx m n p r 0, ∃ s : P.primeCompl, (s : R) * x₀ q = 0 := by
          intro q
          have hq : ι (x₀ q) = 0 := congrFun hbdry q
          exact (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp hq
        let sq : strandIdx m n p r 0 → P.primeCompl := fun q => Classical.choose (hzero q)
        have hsq : ∀ q, (sq q : R) * x₀ q = 0 := fun q => Classical.choose_spec (hzero q)
        let s : P.primeCompl := ∏ q : strandIdx m n p r 0, sq q
        have hsz : (s : R) • z = 0 := by
          rw [← hx₀_emb]
          ext q'
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, z29]
          split_ifs with hq'
          · let q : strandIdx m n p r 0 := ⟨q', hq'⟩
            have hmem : q ∈ (Finset.univ : Finset (strandIdx m n p r 0)) := Finset.mem_univ q
            have hprod : (s : R) =
                (sq q : R) * ∏ q'' ∈ Finset.univ.erase q, (sq q'' : R) := by
              change P.primeCompl.subtype (∏ q'' : strandIdx m n p r 0, sq q'') = _
              rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
              rfl
            rw [hprod, mul_right_comm, hsq q, zero_mul]
          · rw [mul_zero]
        have hsmem : (s : R) ∈ P := by
          apply hAnn
          rw [z195, hsz]
          exact z5.zero
        exact s.2 hsmem
      | succ k =>
        rcases hbdry with ⟨y_loc_raw, hy_loc_raw⟩
        let y_loc : strandIdx m n p r k → Localization.AtPrime P := y_loc_raw
        have hy_loc : (z15 p r u τ k).map ι *ᵥ y_loc = x_loc := hy_loc_raw
        have hsurj : ∀ q : strandIdx m n p r k,
            ∃ p_q : R × P.primeCompl, y_loc q * ι p_q.2 = ι p_q.1 :=
          fun q => IsLocalization.surj P.primeCompl (y_loc q)
        let num : strandIdx m n p r k → R := fun q => (Classical.choose (hsurj q)).1
        let den : strandIdx m n p r k → P.primeCompl := fun q => (Classical.choose (hsurj q)).2
        have hspec : ∀ q, y_loc q * ι (den q) = ι (num q) :=
          fun q => Classical.choose_spec (hsurj q)
        let t : P.primeCompl := ∏ q : strandIdx m n p r k, den q
        let y_R : strandIdx m n p r k → R := fun q =>
          num q * ∏ q' ∈ Finset.univ.erase q, (den q' : R)
        have hy_R_map : ∀ q, ι (y_R q) = ι (t : R) * y_loc q := by
          intro q
          have hmem : q ∈ (Finset.univ : Finset (strandIdx m n p r k)) := Finset.mem_univ q
          have ht : (t : R) = (den q : R) * ∏ q' ∈ Finset.univ.erase q, (den q' : R) := by
            change P.primeCompl.subtype (∏ q' : strandIdx m n p r k, den q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          simp only [y_R, map_mul, ht]
          calc ι (num q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R))
              = (y_loc q * ι (den q)) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) := by
                rw [hspec q]
            _ = ι (den q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) * y_loc q := by ring
        have hdiff_zero : ∀ q₁ : strandIdx m n p r (k + 1),
            ∃ s_q : P.primeCompl,
              (s_q : R) * ((z15 p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
          intro q₁
          apply (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp
          rw [map_sub, map_mul]
          have h1 : ι ((z15 p r u τ k *ᵥ y_R) q₁) =
              ((z15 p r u τ k).map ι *ᵥ (fun q => ι (y_R q))) q₁ := by
            rw [z4.z217]
          rw [h1]
          have h2 : (fun q => ι (y_R q)) = ι (t : R) • y_loc := by
            ext q; exact hy_R_map q
          rw [h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have h3 : ((z15 p r u τ k).map ι *ᵥ y_loc) q₁ = x_loc q₁ :=
            congrFun hy_loc q₁
          rw [h3]
          exact sub_self _
        let sq : strandIdx m n p r (k + 1) → P.primeCompl :=
          fun q₁ => Classical.choose (hdiff_zero q₁)
        have hsq : ∀ q₁, (sq q₁ : R) *
            ((z15 p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 :=
          fun q₁ => Classical.choose_spec (hdiff_zero q₁)
        let s : P.primeCompl := ∏ q₁ : strandIdx m n p r (k + 1), sq q₁
        have hsy : z15 p r u τ k *ᵥ ((s : R) • y_R) =
            ((s * t : P.primeCompl) : R) • x₀ := by
          ext q₁
          rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              Submonoid.coe_mul]
          have hmem : q₁ ∈ (Finset.univ : Finset (strandIdx m n p r (k + 1))) := Finset.mem_univ q₁
          have hs : (s : R) = (sq q₁ : R) * ∏ q' ∈ Finset.univ.erase q₁, (sq q' : R) := by
            change P.primeCompl.subtype (∏ q' : strandIdx m n p r (k + 1), sq q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          have heq0 : (s : R) *
              ((z15 p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
            rw [hs, mul_right_comm, hsq q₁, zero_mul]
          rw [mul_sub, sub_eq_zero] at heq0
          rw [heq0, mul_assoc]
        have hbdry_R : z5 p (z0.z2 p u τ) h
            (((s * t : P.primeCompl) : R) • z) := by
          refine ⟨z29 p r k ((s : R) • y_R), ?_, ?_⟩
          · have hw := z116 p r k ((s : R) • y_R)
            have heq : (r : ℤ) + (k : ℤ) * (p : ℤ) = h - (p : ℤ) := by
              rw [hh_eq]; push_cast; ring
            rwa [heq] at hw
          · rw [← z37 hp.one_le u τ k ((s : R) • y_R), hsy]
            ext q'
            simp only [z29, Pi.smul_apply, smul_eq_mul]
            rw [← hx₀_emb]
            simp only [z29]
            split_ifs <;> simp
        have hst_mem : ((s * t : P.primeCompl) : R) ∈ P := hAnn hbdry_R
        exact (s * t).2 hst_mem
  have hres : (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).z45 k₀ :=
    lemma4_local C_loc k₀ hloc
  have hmap_eq : ∀ i,
      (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d i =
        z15 p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) i := by
    intro i
    have h1 := z205 ψ hp hp2 r u τ i
    rw [← h1]
    ext q₁ q₂
    rfl
  rcases hres with ⟨v_raw, hv_cyc_raw, hv_nb⟩
  let v : strandIdx m n p r k₀ → IsLocalRing.ResidueField (Localization.AtPrime P) := v_raw
  have hv_cyc : z15 p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k₀ *ᵥ v = 0 := by
    rw [← hmap_eq k₀]
    exact hv_cyc_raw
  refine ⟨z29 p r k₀ v, ?_, ?_⟩
  · refine ⟨hh_eq.symm ▸ z116 p r k₀ v, ?_⟩
    rw [← z37 hp.one_le _ _ k₀ v, hv_cyc]
    ext q; simp [z29]
  · rintro ⟨y_res, hy_wt, hDy⟩
    apply hv_nb
    cases k₀ with
    | zero =>
      have hneg : h - (p : ℤ) < 0 := by rw [hh_eq]; simp; omega
      have hy0 : y_res = 0 := z143 hp2 hneg hy_wt
      rw [hy0, map_zero] at hDy
      change v = 0
      have h1 := congrArg (z66 p r 0) hDy.symm
      rw [z58] at h1
      exact h1
    | succ k =>
      have hy_wt' : z0.z6 p ((r : ℤ) + (k : ℤ) * (p : ℤ)) y_res := by
        have heq : h - (p : ℤ) = (r : ℤ) + (k : ℤ) * (p : ℤ) := by
          rw [hh_eq]; push_cast; ring
        rwa [← heq]
      refine ⟨z66 p r k y_res, ?_⟩
      change (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d k *ᵥ
        z66 p r k y_res = v
      rw [hmap_eq k]
      have h1 := z37 hp.one_le
        (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k (z66 p r k y_res)
      rw [z105 p r k hy_wt', hDy] at h1
      have h2 := congrArg (z66 p r (k + 1)) h1
      rw [z58, z58] at h2
      exact h2
end Lemma4

lemma z172 {R : Type*} [CommRing R] {m n m' n' : ℕ} {p : ℕ}
    {D₁ : z0 R m n →ₗ[R] z0 R m n}
    {D₂ : z0 R m' n' →ₗ[R] z0 R m' n'}
    (e : z0 R m n ≃ₗ[R] z0 R m' n')
    (he_wt : ∀ h x, z0.z6 p h x → z0.z6 p h (e x))
    (he_inv_wt : ∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y))
    (hconj : ∀ x, e (D₁ x) = D₂ (e x))
    {h : ℤ} (hvan : z8 p D₂ h) :
    z8 p D₁ h := by
  intro x ⟨hx_wt, hx_cyc⟩
  have hex_cyc : z28 p D₂ h (e x) := by
    refine ⟨he_wt h x hx_wt, ?_⟩
    rw [← hconj x, hx_cyc, map_zero]
  obtain ⟨y, hy_wt, hy_eq⟩ := hvan (e x) hex_cyc
  refine ⟨e.symm y, he_inv_wt (h - (p : ℤ)) y hy_wt, ?_⟩
  apply e.injective
  rw [hconj (e.symm y), e.apply_symm_apply, hy_eq]
section Rescale
variable {K : Type*} [Field K] {s n : ℕ}
def scaleAlg (w : Fin s → K) (a : z1 K s) : z1 K s :=
  ⟨fun T => (∏ i ∈ T, w i) * a.coeff T⟩
@[simp] lemma z161 (w : Fin s → K) (a : z1 K s) (T : Finset (Fin s)) :
    (scaleAlg w a).coeff T = (∏ i ∈ T, w i) * a.coeff T := rfl
lemma scaleAlg_one (w : Fin s → K) : scaleAlg w (1 : z1 K s) = 1 := by
  apply z1.ext; intro T
  simp only [z161, z1.one_coeff]
  split_ifs with hT
  · subst hT; simp
  · simp
lemma scaleAlg_mul (w : Fin s → K) (a b : z1 K s) :
    scaleAlg w (a * b) = scaleAlg w a * scaleAlg w b := by
  apply z1.ext; intro T
  simp only [z161, z1.mul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hprod : ∏ i ∈ T, w i = (∏ i ∈ T \ J, w i) * ∏ i ∈ J, w i :=
    (Finset.prod_sdiff (Finset.mem_powerset.mp hJ)).symm
  rw [hprod]
  ring
lemma scaleAlg_pow (w : Fin s → K) (a : z1 K s) :
    ∀ k : ℕ, scaleAlg w (a ^ k) = (scaleAlg w a) ^ k
  | 0 => by simp [scaleAlg_one]
  | k + 1 => by rw [pow_succ, pow_succ, scaleAlg_mul, scaleAlg_pow w a k]
lemma scaleAlg_linForm (w u : Fin s → K) :
    scaleAlg w (z1.z3 u) = z1.z3 (fun k => w k * u k) := by
  apply z1.ext; intro T
  by_cases hT : T.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hT
    simp
  · rw [z161, z1.z7 u hT,
        z1.z7 _ hT, mul_zero]
def scaleExt (w : Fin s → K) : z0 K s n →ₗ[K] z0 K s n where
  toFun x q := (∏ i ∈ q.1, w i) * x q
  map_add' x y := by ext ⟨T, I⟩; simp [mul_add]
  map_smul' r x := by ext ⟨T, I⟩; simp [mul_left_comm]
@[simp] lemma z160 (w : Fin s → K) (x : z0 K s n)
    (T : Finset (Fin s)) (I : Finset (Fin n)) :
    scaleExt w x (T, I) = (∏ i ∈ T, w i) * x (T, I) := rfl
lemma scaleExt_mulA (w : Fin s → K) (a : z1 K s) (x : z0 K s n) :
    scaleExt w (z0.mulA a x) = z0.mulA (scaleAlg w a) (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [z160, z0.z35, z161, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hprod : ∏ i ∈ T, w i = (∏ i ∈ T \ J, w i) * ∏ i ∈ J, w i :=
    (Finset.prod_sdiff (Finset.mem_powerset.mp hJ)).symm
  rw [hprod]
  ring
lemma scaleExt_eps (w : Fin s → K) (i : Fin n) (x : z0 K s n) :
    scaleExt w (z0.eps i x) = z0.eps i (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [z160, z0.eps_apply]
  split_ifs <;> ring
lemma scaleExt_iota (w : Fin s → K) (i : Fin n) (x : z0 K s n) :
    scaleExt w (z0.iota i x) = z0.iota i (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [z160, z0.z52]
  split_ifs <;> ring
lemma z216 (w : Fin s → K) {p : ℕ} {h : ℤ} {x : z0 K s n}
    (hx : z0.z6 p h x) :
    z0.z6 p h (scaleExt w x) := fun T I hne => by
  simp [hx T I hne]
lemma z287 (w₁ w₂ : Fin s → K) (x : z0 K s n) :
    scaleExt w₁ (scaleExt w₂ x) = scaleExt (fun a => w₁ a * w₂ a) x := by
  ext ⟨T, I⟩
  simp only [z160, Finset.prod_mul_distrib, mul_assoc]
lemma scaleExt_one (x : z0 K s n) :
    scaleExt (fun _ => (1 : K)) x = x := by
  ext ⟨T, I⟩; simp
def scaleExtEquiv (v : Fin s → K) (hv : ∀ a, v a ≠ 0) :
    z0 K s n ≃ₗ[K] z0 K s n :=
  LinearEquiv.ofLinearMap (scaleExt (fun a => (v a)⁻¹)) (scaleExt v)
    (by
      ext x q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, z287]
      have h1 : (fun a => (v a)⁻¹ * v a) = fun _ => (1 : K) := by
        ext a; exact inv_mul_cancel₀ (hv a)
      rw [h1, scaleExt_one])
    (by
      ext x q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, z287]
      have h1 : (fun a => v a * (v a)⁻¹) = fun _ => (1 : K) := by
        ext a; exact mul_inv_cancel₀ (hv a)
      rw [h1, scaleExt_one])
end Rescale
section z65
def sumVar (K : Type*) [CommRing K] (s : ℕ) : z1 K s :=
  z1.z3 (fun _ : Fin s => (1 : K))
structure z65 (K : Type*) [Field K] (p s : ℕ) where
  α : Type
  fin : Fintype α
  dec : DecidableEq α
  len : α → ℕ
  deg : α → ℕ
  gen : α → z1 K s
  len_pos : ∀ q, 1 ≤ len q
  len_le : ∀ q, len q ≤ p
  deg_rel : ∀ q, len q < p → 2 * deg q + len q = s + 1
  gen_homog : ∀ q, (gen q).z14 (deg q)
  nilp : ∀ q, (sumVar K s) ^ (len q) * gen q = 0
  basis : Module.Basis (Σ q : α, Fin (len q)) K (z1 K s)
  basis_apply : ∀ (q : α) (i : Fin (len q)),
    basis ⟨q, i⟩ = (sumVar K s) ^ (i : ℕ) * gen q
instance {K : Type*} [Field K] {p s : ℕ} (D : z65 K p s) : Fintype D.α := D.fin
instance {K : Type*} [Field K] {p s : ℕ} (D : z65 K p s) : DecidableEq D.α := D.dec
private lemma z46 {R : Type*} [CommRing R] {z y : R} (hy : y * y = 0) :
    ∀ k : ℕ, (z + y) ^ k = z ^ k + (k : R) * z ^ (k - 1) * y
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      rw [pow_succ, z46 hy (k + 1)]
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hsub2 : k + 2 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      rw [hsub, hsub2]
      calc (z ^ (k + 1) + ((k + 1 : ℕ) : R) * z ^ k * y) * (z + y)
          = z ^ (k + 1) * z + z ^ (k + 1) * y + ((k + 1 : ℕ) : R) * (z ^ k * z) * y +
              ((k + 1 : ℕ) : R) * z ^ k * (y * y) := by ring
        _ = z ^ (k + 2) + ((k + 2 : ℕ) : R) * z ^ (k + 1) * y := by
              rw [hy, mul_zero, add_zero, ← pow_succ, ← pow_succ]
              push_cast; ring
private def z215 (K : Type*) [Field K] (s : ℕ) :
    z1 K s ≃ₗ[K] (Finset (Fin s) → K) where
  toFun := z1.coeff
  invFun := z1.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
private instance instFiniteDimensionalSqZeroAlg (K : Type*) [Field K] (s : ℕ) :
    FiniteDimensional K (z1 K s) :=
  (z215 K s).symm.finiteDimensional
private lemma z152 (K : Type*) [Field K] (s : ℕ) :
    Module.finrank K (z1 K s) = 2 ^ s := by
  rw [(z215 K s).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_finset, Fintype.card_fin]
private lemma z137 {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V)
    (hspan : ∀ x : V, x ∈ Submodule.span K (Set.range v))
    (hcard : Fintype.card ι = Module.finrank K V) :
    ∃ b : Module.Basis ι K V, ∀ i, b i = v i := by
  let f : (ι → K) →ₗ[K] V :=
    { toFun := fun c => ∑ i : ι, c i • v i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hspan x
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then (1 : K) else 0, ?_⟩
      change ∑ j : ι, (if j = i then (1 : K) else 0) • v j = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · exact ⟨0, map_zero f⟩
    · intro _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩
    · intro r _ _ ⟨c, hc⟩; exact ⟨r • c, by rw [map_smul, hc]⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hnull
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker f := hc
    rw [hker, Submodule.mem_bot] at hmem
    exact fun i => congrFun hmem i
  have htop : (⊤ : Submodule K V) ≤ Submodule.span K (Set.range v) := fun x _ => hspan x
  exact ⟨Module.Basis.mk hli htop, fun i => Module.Basis.mk_apply hli htop i⟩
private def dropLast {s : ℕ} (T : Finset (Fin (s + 1))) : Finset (Fin s) :=
  Finset.univ.filter (fun k : Fin s => k.castSucc ∈ T)
private lemma z91 {s : ℕ} (T : Finset (Fin (s + 1))) (k : Fin s) :
    k ∈ dropLast T ↔ k.castSucc ∈ T := by
  simp [dropLast]
private lemma z171 {s : ℕ} (S : Finset (Fin s)) :
    dropLast (S.map Fin.castSuccEmb) = S := by
  ext k; simp [z91]
private lemma z30 {s : ℕ} {T : Finset (Fin (s + 1))}
    (h : Fin.last s ∉ T) :
    (dropLast T).map Fin.castSuccEmb = T := by
  ext a
  simp only [Finset.mem_map, z91, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro ha
    have hne : a ≠ Fin.last s := fun heq => h (heq ▸ ha)
    refine ⟨a.castPred hne, ?_, Fin.castSucc_castPred a hne⟩
    simpa [Fin.castSucc_castPred a hne] using ha
private lemma z144 {s : ℕ} {T : Finset (Fin (s + 1))}
    (h : Fin.last s ∉ T) :
    (dropLast T).card = T.card := by
  rw [← Finset.card_map Fin.castSuccEmb, z30 h]
private def embAlg {K : Type*} [CommRing K] {s : ℕ} (a : z1 K s) : z1 K (s + 1) :=
  ⟨fun T => if Fin.last s ∈ T then 0 else a.coeff (dropLast T)⟩
private lemma z85 {K : Type*} [CommRing K] {s : ℕ}
    (a : z1 K s) (T : Finset (Fin (s + 1))) :
    (embAlg a).coeff T = if Fin.last s ∈ T then 0 else a.coeff (dropLast T) := rfl
private lemma embAlg_zero {K : Type*} [CommRing K] {s : ℕ} :
    embAlg (0 : z1 K s) = 0 := by
  apply z1.ext; intro T; simp [z85]
private lemma embAlg_one {K : Type*} [CommRing K] {s : ℕ} :
    embAlg (1 : z1 K s) = 1 := by
  apply z1.ext; intro T
  simp only [z85, z1.one_coeff]
  by_cases hlast : Fin.last s ∈ T
  · have hne : T ≠ ∅ := fun h => by subst h; simp at hlast
    simp [hlast, hne]
  · rw [if_neg hlast]
    have hiff : dropLast T = ∅ ↔ T = ∅ := by
      constructor
      · intro h
        rw [← z30 hlast, h, Finset.map_empty]
      · intro h; subst h; simp [dropLast]
    by_cases hT : T = ∅
    · subst hT; simp [dropLast]
    · simp [hT, mt hiff.mp hT]
private lemma embAlg_add {K : Type*} [CommRing K] {s : ℕ} (a b : z1 K s) :
    embAlg (a + b) = embAlg a + embAlg b := by
  apply z1.ext; intro T; simp only [z85, z1.add_coeff]; split_ifs <;> simp
private lemma embAlg_smul {K : Type*} [CommRing K] {s : ℕ} (r : K) (a : z1 K s) :
    embAlg (r • a) = r • embAlg a := by
  apply z1.ext; intro T; simp only [z85, z1.z76]; split_ifs <;> simp
private lemma embAlg_mul {K : Type*} [CommRing K] {s : ℕ} (a b : z1 K s) :
    embAlg (a * b) = embAlg a * embAlg b := by
  apply z1.ext; intro T
  simp only [z85, z1.mul_coeff]
  by_cases hlast : Fin.last s ∈ T
  · rw [if_pos hlast]
    symm
    refine Finset.sum_eq_zero fun J hJ => ?_
    by_cases hJl : Fin.last s ∈ J
    · simp [hJl]
    · have hJs : Fin.last s ∈ T \ J := Finset.mem_sdiff.mpr ⟨hlast, hJl⟩
      simp [hJs]
  · rw [if_neg hlast]
    refine Finset.sum_nbij' (fun I => I.map Fin.castSuccEmb) (fun J => dropLast J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_powerset] at hI ⊢
      rw [← z30 hlast]
      exact Finset.map_subset_map.mpr hI
    · intro J hJ
      rw [Finset.mem_powerset] at hJ ⊢
      intro k hk
      exact (z91 T k).mpr (hJ ((z91 J k).mp hk))
    · intro I _; exact z171 I
    · intro J hJ
      have hJl : Fin.last s ∉ J := fun h => hlast (Finset.mem_powerset.mp hJ h)
      exact z30 hJl
    · intro I hI
      have hIl : Fin.last s ∉ I.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      have hSl : Fin.last s ∉ T \ I.map Fin.castSuccEmb :=
        fun h => hlast (Finset.mem_sdiff.mp h).1
      rw [if_neg hIl, if_neg hSl, z171]
      have hsdiff : dropLast (T \ I.map Fin.castSuccEmb) = dropLast T \ I := by
        ext k; simp [z91]
      rw [hsdiff]
private lemma embAlg_pow {K : Type*} [CommRing K] {s : ℕ} (a : z1 K s) :
    ∀ k : ℕ, embAlg (a ^ k) = (embAlg a) ^ k
  | 0 => by simp [embAlg_one]
  | k + 1 => by rw [pow_succ, pow_succ, embAlg_mul, embAlg_pow a k]
private lemma z124 {K : Type*} [CommRing K] {s e : ℕ} {a : z1 K s}
    (ha : a.z14 e) : (embAlg a).z14 e := by
  intro T hT
  rw [z85]
  split_ifs with hlast
  · rfl
  · apply ha
    rwa [z144 hlast]
private lemma z244 {K : Type*} [CommRing K] (s : ℕ) :
    embAlg (sumVar K s) + z1.var (Fin.last s) = sumVar K (s + 1) := by
  apply z1.ext; intro T
  simp only [z1.add_coeff, z85, z1.var_coeff, sumVar]
  by_cases hcard : T.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [z1.z24]
    by_cases ha : a = Fin.last s
    · subst ha; simp
    · have hnot : Fin.last s ∉ ({a} : Finset (Fin (s + 1))) := by simp [Ne.symm ha]
      have hdrop : dropLast ({a} : Finset (Fin (s + 1))) = {a.castPred ha} := by
        ext k
        simp only [z91, Finset.mem_singleton]
        constructor
        · intro hk
          exact Fin.castSucc_injective s (hk.trans (Fin.castSucc_castPred a ha).symm)
        · rintro rfl
          exact Fin.castSucc_castPred a ha
      rw [if_neg hnot, hdrop, z1.z24]
      have hne : ({a} : Finset (Fin (s + 1))) ≠ {Fin.last s} := by simp [ha]
      simp [hne]
  · rw [z1.z7 _ hcard]
    have hne : T ≠ {Fin.last s} := fun h => hcard (by rw [h, Finset.card_singleton])
    rw [if_neg hne, add_zero]
    split_ifs with hlast
    · rfl
    · apply z1.z7
      rwa [z144 hlast]
private lemma z210 {K : Type*} [CommRing K] {s : ℕ}
    (b : z1 K s) (T : Finset (Fin (s + 1))) :
    (embAlg b * z1.var (Fin.last s)).coeff T =
      if Fin.last s ∈ T then b.coeff (dropLast T) else 0 := by
  rw [z1.mul_coeff]
  by_cases hlast : Fin.last s ∈ T
  · rw [if_pos hlast]
    have hsub : T.erase (Fin.last s) ∈ T.powerset :=
      Finset.mem_powerset.mpr (Finset.erase_subset _ _)
    rw [Finset.sum_eq_single (T.erase (Fin.last s))]
    · have hsdiff : T \ T.erase (Fin.last s) = {Fin.last s} := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨haT, hnot⟩
          by_contra hne
          exact hnot ⟨hne, haT⟩
        · rintro rfl
          exact ⟨hlast, fun h => h.1 rfl⟩
      have hnot : Fin.last s ∉ T.erase (Fin.last s) := Finset.notMem_erase _ _
      have hdrop : dropLast (T.erase (Fin.last s)) = dropLast T := by
        ext k; simp [z91, Fin.castSucc_ne_last]
      rw [z85, if_neg hnot, hdrop, hsdiff, z1.var_coeff, if_pos rfl,
          mul_one]
    · intro J hJ hne
      have hne1 : T \ J ≠ {Fin.last s} := by
        intro heq
        apply hne
        ext a
        simp only [Finset.mem_erase]
        constructor
        · intro haJ
          refine ⟨fun h => ?_, Finset.mem_powerset.mp hJ haJ⟩
          subst h
          have : Fin.last s ∈ T \ J := heq ▸ Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp this).2 haJ
        · rintro ⟨hane, haT⟩
          by_contra haJ
          have : a ∈ T \ J := Finset.mem_sdiff.mpr ⟨haT, haJ⟩
          rw [heq, Finset.mem_singleton] at this
          exact hane this
      rw [z1.var_coeff, if_neg hne1, mul_zero]
    · intro h; exact absurd hsub h
  · rw [if_neg hlast]
    refine Finset.sum_eq_zero fun J _ => ?_
    have hne : T \ J ≠ {Fin.last s} := by
      intro heq
      have : Fin.last s ∈ T \ J := heq ▸ Finset.mem_singleton_self _
      exact hlast (Finset.mem_sdiff.mp this).1
    rw [z1.var_coeff, if_neg hne, mul_zero]
private lemma z247 {K : Type*} [CommRing K] {s : ℕ} (x : z1 K (s + 1)) :
    x = embAlg ⟨fun S => x.coeff (S.map Fin.castSuccEmb)⟩ +
        embAlg ⟨fun S => x.coeff (insert (Fin.last s) (S.map Fin.castSuccEmb))⟩ *
          z1.var (Fin.last s) := by
  apply z1.ext; intro T
  rw [z1.add_coeff, z85, z210]
  by_cases hlast : Fin.last s ∈ T
  · rw [if_pos hlast, if_pos hlast, zero_add]
    have hT : insert (Fin.last s) ((dropLast T).map Fin.castSuccEmb) = T := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_map, z91, Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact hlast
        · exact hk
      · intro ha
        by_cases h : a = Fin.last s
        · exact Or.inl h
        · exact Or.inr ⟨a.castPred h, by simpa [Fin.castSucc_castPred a h] using ha,
            Fin.castSucc_castPred a h⟩
    dsimp only
    rw [hT]
  · rw [if_neg hlast, if_neg hlast, add_zero]
    dsimp only
    rw [z30 hlast]
private def stringDecompZero (K : Type*) [Field K] {p : ℕ} (hp : p.Prime) :
    z65 K p 0 := by
  have hspan : ∀ x : z1 K 0,
      x ∈ Submodule.span K (Set.range (fun _ : Σ _ : Unit, Fin 1 => (1 : z1 K 0))) := by
    intro x
    have hx : x = x.coeff ∅ • (1 : z1 K 0) := by
      apply z1.ext; intro S
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS; simp
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(), ⟨0, Nat.one_pos⟩⟩, rfl⟩)
  have hcard : Fintype.card (Σ _ : Unit, Fin 1) = Module.finrank K (z1 K 0) := by
    rw [z152]; simp
  have hbas := z137 (fun _ : Σ _ : Unit, Fin 1 => (1 : z1 K 0)) hspan hcard
  refine
    { α := Unit
      fin := inferInstance
      dec := inferInstance
      len := fun _ => 1
      deg := fun _ => 0
      gen := fun _ => 1
      len_pos := fun _ => le_rfl
      len_le := fun _ => hp.one_le
      deg_rel := fun _ _ => rfl
      gen_homog := fun _ => z1.z14.one
      nilp := fun _ => by
        apply z1.ext; intro S
        have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst hS
        simp [sumVar, z1.z3]
      basis := Classical.choose hbas
      basis_apply := fun q i => by
        rw [Classical.choose_spec hbas ⟨q, i⟩]
        simp }
private def stringDecompStep {K : Type*} [Field K] {p s : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) (D : z65 K p s) :
    z65 K p (s + 1) := by
  let α' : Type := { x : D.α × Bool // x.2 = false ∨ D.len x.1 ≠ 1 }
  let z : z1 K (s + 1) := embAlg (sumVar K s)
  let y : z1 K (s + 1) := z1.var (Fin.last s)
  let w : z1 K (s + 1) := sumVar K (s + 1)
  have hw : w = z + y := (z244 s).symm
  have hy2 : y * y = 0 := z1.var_mul_self (Fin.last s)
  let len' : α' → ℕ := fun x =>
    if x.1.2 = false then
      if D.len x.1.1 = p then p else D.len x.1.1 + 1
    else
      if D.len x.1.1 = p then p else D.len x.1.1 - 1
  let deg' : α' → ℕ := fun x =>
    if x.1.2 = false then D.deg x.1.1 else D.deg x.1.1 + 1
  let gen' : α' → z1 K (s + 1) := fun x =>
    if x.1.2 = false then
      embAlg (D.gen x.1.1)
    else if D.len x.1.1 = p then
      embAlg (D.gen x.1.1) * y
    else
      z * embAlg (D.gen x.1.1) - ((D.len x.1.1 - 1 : ℕ) : K) • (embAlg (D.gen x.1.1) * y)
  have hlen_pos : ∀ x : α', 1 ≤ len' x := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs
        · exact hp.one_le
        · have := D.len_pos q; omega
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs
        · exact hp.one_le
        · have := D.len_pos q; omega
  have hlen_le : ∀ x : α', len' x ≤ p := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs with hq
        · exact le_rfl
        · have := D.len_le q; omega
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        split_ifs with hq
        · exact le_rfl
        · have := D.len_le q; omega
  have hdeg_rel : ∀ x : α', len' x < p → 2 * deg' x + len' x = (s + 1) + 1 := by
    intro ⟨⟨q, b⟩, hx⟩ hlt
    dsimp only [len', deg'] at hlt ⊢
    cases b with
    | false =>
        simp only [ite_true] at hlt ⊢
        split_ifs at hlt ⊢ with hq
        · omega
        · have hqlt : D.len q < p := by have := D.len_le q; omega
          have := D.deg_rel q hqlt
          omega
    | true =>
        simp only [Bool.true_eq_false, ite_false] at hlt ⊢
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs at hlt ⊢ with hq
        · omega
        · have hqlt : D.len q < p := by have := D.len_le q; omega
          have hrel := D.deg_rel q hqlt
          have hpos := D.len_pos q
          omega
  have hgen_homog : ∀ x : α', (gen' x).z14 (deg' x) := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [gen', deg']
    cases b with
    | false =>
        simp only [ite_true]
        exact z124 (D.gen_homog q)
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hy_hom : y.z14 1 := by
          intro T hT
          simp only [y, z1.var_coeff]
          have hne : T ≠ {Fin.last s} := fun h => hT (by rw [h, Finset.card_singleton])
          simp [hne]
        have hz_hom : z.z14 1 := z124 (z1.z14.z3 _)
        split_ifs with hq
        · exact (z124 (D.gen_homog q)).mul hy_hom
        · have h1 : (z * embAlg (D.gen q)).z14 (D.deg q + 1) := by
            have hmul := hz_hom.mul (z124 (D.gen_homog q))
            simpa [Nat.add_comm] using hmul
          have h2 : (((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y)).z14 (D.deg q + 1) :=
            ((z124 (D.gen_homog q)).mul hy_hom).smul _
          rw [sub_eq_add_neg]
          exact h1.add h2.neg
  have hpow_gen2 : ∀ (q : D.α) (k : ℕ),
      w ^ k * (z * embAlg (D.gen q) - ((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y)) =
        z ^ (k + 1) * embAlg (D.gen q) +
          ((k : K) - ((D.len q - 1 : ℕ) : K)) • (z ^ k * embAlg (D.gen q) * y) := by
    intro q k
    rw [hw, z46 hy2 k]
    cases k with
    | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, zero_add, pow_one,
          neg_smul, sub_eq_add_neg]
    | succ m =>
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub, Algebra.smul_def, Algebra.smul_def, map_sub]
        have h1 : (((m + 1 : ℕ) : z1 K (s + 1))) =
            algebraMap K (z1 K (s + 1)) ((m + 1 : ℕ) : K) :=
          (map_natCast (algebraMap K (z1 K (s + 1))) (m + 1)).symm
        calc (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) *
              (z * embAlg (D.gen q) - algebraMap K _ ((D.len q - 1 : ℕ) : K) * (embAlg (D.gen q) * y))
            = z ^ (m + 1) * z * embAlg (D.gen q) +
              (algebraMap K _ ((m + 1 : ℕ) : K) - algebraMap K _ ((D.len q - 1 : ℕ) : K)) *
                (z ^ (m + 1) * embAlg (D.gen q) * y) -
              algebraMap K _ ((m + 1 : ℕ) : K) * algebraMap K _ ((D.len q - 1 : ℕ) : K) *
                z ^ m * embAlg (D.gen q) * (y * y) := by
                  rw [h1, pow_succ z m]; ring
          _ = z ^ (m + 1 + 1) * embAlg (D.gen q) +
              (algebraMap K _ ((m + 1 : ℕ) : K) - algebraMap K _ ((D.len q - 1 : ℕ) : K)) *
                (z ^ (m + 1) * embAlg (D.gen q) * y) := by
                  rw [hy2, mul_zero, sub_zero, ← pow_succ z (m + 1)]
  have hnilp_z : ∀ q : D.α, z ^ (D.len q) * embAlg (D.gen q) = 0 := by
    intro q
    rw [← embAlg_pow, ← embAlg_mul, D.nilp q, embAlg_zero]
  have hwp : w ^ p = 0 := z1.z68 hp (fun _ : Fin (s + 1) => (1 : K))
  have hnilp : ∀ x : α', w ^ (len' x) * gen' x = 0 := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len', gen']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs with hq
        · rw [hwp, zero_mul]
        · rw [hw, z46 hy2 (D.len q + 1)]
          have hsub : D.len q + 1 - 1 = D.len q := Nat.add_sub_cancel _ 1
          rw [hsub, add_mul, pow_succ', mul_assoc, hnilp_z q, mul_zero, zero_add]
          calc ((D.len q + 1 : ℕ) : z1 K (s + 1)) * z ^ D.len q * y * embAlg (D.gen q)
              = ((D.len q + 1 : ℕ) : z1 K (s + 1)) * y * (z ^ D.len q * embAlg (D.gen q)) := by ring
            _ = 0 := by rw [hnilp_z q, mul_zero]
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs with hq
        · rw [hwp, zero_mul]
        · rw [hpow_gen2 q (D.len q - 1)]
          have hpos := D.len_pos q
          have hadd : D.len q - 1 + 1 = D.len q := by omega
          rw [hadd, hnilp_z q, sub_self, zero_smul, add_zero]
  let vec : (Σ x : α', Fin (len' x)) → z1 K (s + 1) :=
    fun p => w ^ (p.2 : ℕ) * gen' p.1
  let sp : Submodule K (z1 K (s + 1)) := Submodule.span K (Set.range vec)
  have hmem_vec : ∀ (x : α') (i : Fin (len' x)), w ^ (i : ℕ) * gen' x ∈ sp :=
    fun x i => Submodule.subset_span ⟨⟨x, i⟩, rfl⟩
  have hblock : ∀ (q : D.α) (k : Fin (D.len q)),
      z ^ (k : ℕ) * embAlg (D.gen q) ∈ sp ∧ z ^ (k : ℕ) * embAlg (D.gen q) * y ∈ sp := by
    intro q
    let x0 : α' := ⟨(q, false), Or.inl rfl⟩
    by_cases hqp : D.len q = p
    ·
      have hne1 : D.len q ≠ 1 := by omega
      let x1 : α' := ⟨(q, true), Or.inr hne1⟩
      have hlen0 : len' x0 = p := by simp [len', x0, hqp]
      have hlen1 : len' x1 = p := by simp [len', x1, hqp]
      have hgen0 : gen' x0 = embAlg (D.gen q) := by simp [gen', x0]
      have hgen1 : gen' x1 = embAlg (D.gen q) * y := by simp [gen', x1, hqp]
      have hwy : ∀ k : Fin (D.len q), z ^ (k : ℕ) * embAlg (D.gen q) * y ∈ sp := by
        intro k
        have hk : (k : ℕ) < len' x1 := by omega
        have hm := hmem_vec x1 ⟨k, hk⟩
        rw [hgen1, hw, z46 hy2 (k : ℕ)] at hm
        have heq : (z ^ (k : ℕ) + ((k : ℕ) : z1 K (s + 1)) * z ^ ((k : ℕ) - 1) * y) *
            (embAlg (D.gen q) * y) = z ^ (k : ℕ) * embAlg (D.gen q) * y := by
          calc _ = z ^ (k : ℕ) * embAlg (D.gen q) * y +
                ((k : ℕ) : z1 K (s + 1)) * z ^ ((k : ℕ) - 1) * embAlg (D.gen q) * (y * y) := by ring
            _ = z ^ (k : ℕ) * embAlg (D.gen q) * y := by rw [hy2, mul_zero, add_zero]
        rwa [heq] at hm
      intro k
      refine ⟨?_, hwy k⟩
      have hk0 : (k : ℕ) < len' x0 := by omega
      have hm := hmem_vec x0 ⟨k, hk0⟩
      rw [hgen0, hw, z46 hy2 (k : ℕ)] at hm
      cases hk : (k : ℕ) with
      | zero => simpa [hk] using hm
      | succ m =>
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hk, hsub] at hm
          have hmlt : m < D.len q := by omega
          have hmy := hwy ⟨m, hmlt⟩
          have hsmul : ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) ∈ sp :=
            sp.smul_mem _ hmy
          have hdiff := sp.sub_mem hm hsmul
          have heq : (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
              ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) =
              z ^ (m + 1) * embAlg (D.gen q) := by
            rw [Algebra.smul_def, map_natCast]; ring
          rwa [heq] at hdiff
    ·
      have hqlt : D.len q < p := by have := D.len_le q; omega
      have hlen0 : len' x0 = D.len q + 1 := by simp [len', x0, hqp]
      have hgen0 : gen' x0 = embAlg (D.gen q) := by simp [gen', x0]
      have hq_ne0 : ((D.len q : ℕ) : K) ≠ 0 := by
        intro hz
        have hdvd : p ∣ D.len q := (CharP.cast_eq_zero_iff K p (D.len q)).mp hz
        have hpos := D.len_pos q
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      by_cases hq1 : D.len q = 1
      ·
        intro k
        have hk0 : (k : ℕ) = 0 := by omega
        rw [hk0, pow_zero, one_mul]
        have hm0 := hmem_vec x0 ⟨0, by omega⟩
        have hm1 := hmem_vec x0 ⟨1, by omega⟩
        rw [hgen0, pow_zero, one_mul] at hm0
        rw [hgen0, pow_one, hw, add_mul] at hm1
        have hz0 : z * embAlg (D.gen q) = 0 := by
          have := hnilp_z q
          rw [hq1, pow_one] at this
          exact this
        rw [hz0, zero_add, mul_comm y] at hm1
        exact ⟨hm0, hm1⟩
      ·
        let x1 : α' := ⟨(q, true), Or.inr hq1⟩
        have hlen1 : len' x1 = D.len q - 1 := by simp [len', x1, hqp]
        have hgen1 : gen' x1 =
            z * embAlg (D.gen q) - ((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y) := by
          simp [gen', x1, hqp]
        have hwy : ∀ m : ℕ, m < D.len q → z ^ m * embAlg (D.gen q) * y ∈ sp := by
          intro m hm_lt
          by_cases htop : m = D.len q - 1
          ·
            have hm0 := hmem_vec x0 ⟨D.len q, by omega⟩
            rw [hgen0, hw, z46 hy2 (D.len q)] at hm0
            have heq : (z ^ D.len q + ((D.len q : ℕ) : z1 K (s + 1)) * z ^ (D.len q - 1) * y) *
                embAlg (D.gen q) = ((D.len q : ℕ) : K) • (z ^ (D.len q - 1) * embAlg (D.gen q) * y) := by
              rw [add_mul, hnilp_z q, zero_add, Algebra.smul_def, map_natCast]; ring
            rw [heq] at hm0
            have hscaled := sp.smul_mem (((D.len q : ℕ) : K)⁻¹) hm0
            rw [smul_smul, inv_mul_cancel₀ hq_ne0, one_smul] at hscaled
            rwa [htop]
          ·
            have hm1_lt : m + 1 < len' x0 := by omega
            have hm2_lt : m < len' x1 := by omega
            have hu1 := hmem_vec x0 ⟨m + 1, hm1_lt⟩
            have hu2 := hmem_vec x1 ⟨m, hm2_lt⟩
            rw [hgen0, hw, z46 hy2 (m + 1), Nat.add_sub_cancel] at hu1
            rw [hgen1, hpow_gen2 q m] at hu2
            have hdiff := sp.sub_mem hu1 hu2
            have hcoeff : (((m + 1 : ℕ) : K) - ((m : K) - ((D.len q - 1 : ℕ) : K))) =
                ((D.len q : ℕ) : K) := by
              have hpos := D.len_pos q
              rw [Nat.cast_sub hpos]; push_cast; ring
            have heq :
                (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
                (z ^ (m + 1) * embAlg (D.gen q) +
                  ((m : K) - ((D.len q - 1 : ℕ) : K)) • (z ^ m * embAlg (D.gen q) * y)) =
                ((D.len q : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) := by
              rw [← hcoeff]
              simp only [Algebra.smul_def, map_sub, map_natCast]
              ring
            rw [heq] at hdiff
            have hscaled := sp.smul_mem (((D.len q : ℕ) : K)⁻¹) hdiff
            rwa [smul_smul, inv_mul_cancel₀ hq_ne0, one_smul] at hscaled
        intro k
        refine ⟨?_, hwy k k.2⟩
        cases hk : (k : ℕ) with
        | zero =>
            have hm0 := hmem_vec x0 ⟨0, by omega⟩
            simpa [hgen0, hk] using hm0
        | succ m =>
            have hmlt : m < D.len q := by omega
            have hu1 := hmem_vec x0 ⟨m + 1, by omega⟩
            rw [hgen0, hw, z46 hy2 (m + 1), Nat.add_sub_cancel] at hu1
            have hmy := sp.smul_mem ((m + 1 : ℕ) : K) (hwy m hmlt)
            have hdiff := sp.sub_mem hu1 hmy
            have heq : (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
                ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) =
                z ^ (m + 1) * embAlg (D.gen q) := by
              rw [Algebra.smul_def, map_natCast]; ring
            rwa [heq] at hdiff
  have hspan : ∀ a : z1 K (s + 1), a ∈ sp := by
    have hemb_mem : ∀ u : z1 K s, embAlg u ∈ sp ∧ embAlg u * y ∈ sp := by
      intro u
      have hu : u = ∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • D.basis idx :=
        (D.basis.sum_repr u).symm
      rw [hu]
      have hsum1 : embAlg (∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • D.basis idx) =
          ∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • (z ^ (idx.2 : ℕ) * embAlg (D.gen idx.1)) := by
        have hlin : ∀ (t : Finset (Σ q : D.α, Fin (D.len q)))
            (f : (Σ q : D.α, Fin (D.len q)) → z1 K s),
            embAlg (∑ i ∈ t, f i) = ∑ i ∈ t, embAlg (f i) := by
          intro t f
          induction t using Finset.induction_on with
          | empty => simp [embAlg_zero]
          | insert a t ha ih => rw [Finset.sum_insert ha, embAlg_add, ih, Finset.sum_insert ha]
        rw [hlin]
        refine Finset.sum_congr rfl fun ⟨q, k⟩ _ => ?_
        rw [embAlg_smul, D.basis_apply, embAlg_mul, embAlg_pow]
      rw [hsum1]
      refine ⟨Submodule.sum_mem sp fun ⟨q, k⟩ _ => Submodule.smul_mem sp _ (hblock q k).1, ?_⟩
      rw [Finset.sum_mul]
      refine Submodule.sum_mem sp fun ⟨q, k⟩ _ => ?_
      rw [smul_mul_assoc]
      exact Submodule.smul_mem sp _ (hblock q k).2
    intro a
    rw [z247 a]
    exact sp.add_mem (hemb_mem _).1 (hemb_mem _).2
  have hcard : Fintype.card (Σ x : α', Fin (len' x)) = Module.finrank K (z1 K (s + 1)) := by
    rw [Fintype.card_sigma, z152]
    simp only [Fintype.card_fin]
    have hDcard : ∑ q : D.α, D.len q = 2 ^ s := by
      have h1 := Module.finrank_eq_card_basis D.basis
      rw [z152, Fintype.card_sigma] at h1
      simpa using h1.symm
    have hsum : ∑ x : α', len' x = ∑ q : D.α, 2 * D.len q := by
      let g : D.α × Bool → ℕ := fun p =>
        if hp_mem : p.2 = false ∨ D.len p.1 ≠ 1 then len' ⟨p, hp_mem⟩ else 0
      have h0 : ∑ x : α', len' x = ∑ x : α', g x.1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [g]
        rw [dif_pos x.2]
      have h1 : ∑ x : α', len' x = ∑ p : D.α × Bool, g p := by
        rw [h0, ← Finset.sum_subtype (Finset.univ.filter fun p : D.α × Bool => p.2 = false ∨ D.len p.1 ≠ 1)]
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [g]
          split_ifs <;> rfl
        · intro p; simp
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_bool]
      dsimp only [g, len']
      by_cases hqp : D.len q = p
      · have hne1 : D.len q ≠ 1 := by omega
        have hcond : (q, true).2 = false ∨ D.len (q, true).1 ≠ 1 := Or.inr hne1
        rw [dif_pos hcond, dif_pos (Or.inl rfl)]
        simp only [Bool.true_eq_false, ite_false, ite_true, hqp]
        omega
      · by_cases hq1 : D.len q = 1
        · have hnot : ¬((q, true).2 = false ∨ D.len (q, true).1 ≠ 1) := by
            simp [hq1]
          rw [dif_neg hnot, dif_pos (Or.inl rfl)]
          simp only [ite_true]
          rw [if_neg hqp, hq1]
        · have hpos := D.len_pos q
          have hcond : (q, true).2 = false ∨ D.len (q, true).1 ≠ 1 := Or.inr hq1
          rw [dif_pos hcond, dif_pos (Or.inl rfl)]
          simp only [Bool.true_eq_false, ite_false, ite_true, if_neg hqp]
          omega
    rw [hsum, ← Finset.mul_sum, hDcard, pow_succ, mul_comm]
  have hbas := z137 vec hspan hcard
  refine
    { α := α'
      fin := inferInstance
      dec := inferInstance
      len := len'
      deg := deg'
      gen := gen'
      len_pos := hlen_pos
      len_le := hlen_le
      deg_rel := hdeg_rel
      gen_homog := hgen_homog
      nilp := hnilp
      basis := Classical.choose hbas
      basis_apply := fun x i => Classical.choose_spec hbas ⟨x, i⟩ }
def z198 (K : Type*) [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) : ∀ s : ℕ, z65 K p s
  | 0 => stringDecompZero K hp
  | s + 1 => stringDecompStep hp hp2 (z198 K hp hp2 s)
end z65
section Lemma5
variable {K : Type*} [Field K] {p s : ℕ}
private def homogProj (e : ℕ) : z1 K s →ₗ[K] z1 K s where
  toFun a := ⟨fun T => if T.card = e then a.coeff T else 0⟩
  map_add' a b := by apply z1.ext; intro T; simp only [z1.add_coeff]; split_ifs <;> simp
  map_smul' r a := by apply z1.ext; intro T; simp only [z1.z76, RingHom.id_apply]; split_ifs <;> simp
private lemma z268 {e d : ℕ} {a : z1 K s} (ha : a.z14 d) :
    homogProj e a = if d = e then a else 0 := by
  apply z1.ext; intro T
  by_cases hde : d = e
  · subst hde
    rw [if_pos rfl]
    change (if T.card = d then a.coeff T else 0) = a.coeff T
    by_cases hT : T.card = d
    · simp [hT]
    · rw [if_neg hT, ha T hT]
  · rw [if_neg hde]
    change (if T.card = e then a.coeff T else 0) = 0
    split_ifs with hT
    · exact ha T (by omega)
    · rfl
private lemma z74 (SD : z65 K p s) (q : SD.α) (i : Fin (SD.len q)) :
    (SD.basis ⟨q, i⟩).z14 (SD.deg q + (i : ℕ)) := by
  rw [SD.basis_apply, Nat.add_comm]
  have h1 : ((sumVar K s) ^ (i : ℕ)).z14 (i : ℕ) := by
    dsimp only [sumVar]
    simpa [mul_one] using (z1.z14.z3 (fun _ : Fin s => (1 : K))).pow (i : ℕ)
  exact h1.mul (SD.gen_homog q)
private lemma z95 {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι K V) (f : ι → K) (h : ∑ i : ι, f i • B i = 0) (i : ι) :
    f i = 0 :=
  Fintype.linearIndependent_iff.mp B.linearIndependent f h i
private lemma z64 (SD : z65 K p s)
    (a : z1 K s) (d : ℕ) (ha : ∀ T : Finset (Fin s), T.card = d → a.coeff T = 0)
    (q : SD.α) (i : Fin (SD.len q)) (hdeg : SD.deg q + (i : ℕ) = d) :
    SD.basis.repr a ⟨q, i⟩ = 0 := by
  have hproj0 : homogProj d a = 0 := by
    apply z1.ext; intro T
    change (if T.card = d then a.coeff T else 0) = 0
    split_ifs with hT
    · exact ha T hT
    · rfl
  have hsum :
      ∑ idx : Σ q : SD.α, Fin (SD.len q),
        (if SD.deg idx.1 + (idx.2 : ℕ) = d then SD.basis.repr a idx else 0) • SD.basis idx = 0 := by
    rw [← hproj0]
    conv_rhs => rw [← SD.basis.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, z268 (z74 SD idx.1 idx.2)]
    split_ifs <;> simp
  have hc := z95 SD.basis _ hsum ⟨q, i⟩
  simpa [hdeg] using hc
private lemma z106 (SD : z65 K p s)
    (q : SD.α) {k : ℕ} (hk : SD.len q ≤ k) :
    (sumVar K s) ^ k * SD.gen q = 0 := by
  have heq : k = (k - SD.len q) + SD.len q := by omega
  rw [heq, pow_add, mul_assoc, SD.nilp q, mul_zero]
private lemma z219 (I : Finset (Fin 1)) : I = ∅ ∨ I = {0} := by
  by_cases h0 : (0 : Fin 1) ∈ I
  · right
    ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha; simp [h0]
  · left
    ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha; simp [h0]
private theorem lemma5_normalized [CharP K p] (hp : p.Prime) (hp2 : 2 < p)
    (h : ℤ) (hh : h < (s : ℤ)) :
    z8 p (z0.z2 p (fun (_ : Fin 1) => fun _ : Fin s => (1 : K))
      (fun _ => (1 : K))) h := by
  let L : z1 K s := sumVar K s
  let D := z0.z2 p (fun (_ : Fin 1) => fun _ : Fin s => (1 : K)) (fun _ => (1 : K))
  let SD := z198 K hp hp2 s
  let B := SD.basis
  intro x ⟨hx_wt, hx_cyc⟩
  let a : z1 K s := ⟨fun T => x (T, ∅)⟩
  let b : z1 K s := ⟨fun T => x (T, {0})⟩
  have hD_apply : ∀ (u : z0 K s 1) (T : Finset (Fin s)),
      D u (T, ∅) = (L ^ (p - 1) * ⟨fun S => u (S, {0})⟩).coeff T ∧
      D u (T, {0}) = (L * ⟨fun S => u (S, ∅)⟩).coeff T := by
    intro u T
    have hD0 : D u = z0.mulA L (z0.eps 0 u) + z0.mulA (L ^ (p - 1)) (z0.iota 0 u) := by
      dsimp only [D]
      rw [z0.z21]
      simp [L, sumVar]
    rw [hD0]
    have hsign0 : ∀ I : Finset (Fin 1), z0.extSign (0 : Fin 1) I = 1 := by
      intro I
      unfold z0.extSign
      have : I.filter (· < (0 : Fin 1)) = ∅ := by
        ext k; simp
      rw [this, Finset.card_empty, pow_zero]
    have hins0 : insert (0 : Fin 1) ∅ = ({0} : Finset (Fin 1)) := rfl
    constructor
    · simp only [Pi.add_apply, z0.z35, z0.eps_apply, z0.z52,
        Finset.notMem_empty, ite_false, mul_zero, Finset.sum_const_zero, zero_add,
        not_false_eq_true, ite_true, hsign0, Int.cast_one, one_mul, hins0,
        z1.mul_coeff]
    · simp only [Pi.add_apply, z0.z35, z0.eps_apply, z0.z52,
        Finset.mem_singleton_self, ite_true, hsign0, Int.cast_one, one_mul, Finset.erase_singleton,
        not_true_eq_false, ite_false, mul_zero, Finset.sum_const_zero, add_zero,
        z1.mul_coeff]
  have hLa : L * a = 0 := by
    apply z1.ext; intro T
    have := (hD_apply x T).2
    rw [hx_cyc] at this
    exact this.symm
  have hLpb : L ^ (p - 1) * b = 0 := by
    apply z1.ext; intro T
    have := (hD_apply x T).1
    rw [hx_cyc] at this
    exact this.symm
  let c0 := B.repr a
  let c1 := B.repr b
  have hc0_wt : ∀ (q : SD.α) (i : Fin (SD.len q)),
      2 * ((SD.deg q + (i : ℕ) : ℕ) : ℤ) ≠ h → c0 ⟨q, i⟩ = 0 := by
    intro q i hne
    refine z64 SD a (SD.deg q + (i : ℕ)) (fun T hT => ?_) q i rfl
    apply hx_wt T ∅
    unfold z0.z18
    simpa [hT] using hne
  have hc1_wt : ∀ (q : SD.α) (i : Fin (SD.len q)),
      2 * ((SD.deg q + (i : ℕ) : ℕ) : ℤ) + ((p : ℤ) - 2) ≠ h → c1 ⟨q, i⟩ = 0 := by
    intro q i hne
    refine z64 SD b (SD.deg q + (i : ℕ)) (fun T hT => ?_) q i rfl
    apply hx_wt T {0}
    unfold z0.z18
    simpa [hT] using hne
  have hmulL : ∀ (f : (Σ q : SD.α, Fin (SD.len q)) → K),
      L * (∑ idx, f idx • B idx) =
        ∑ idx : Σ q : SD.α, Fin (SD.len q),
          (if hi : 0 < (idx.2 : ℕ) then f ⟨idx.1, ⟨(idx.2 : ℕ) - 1, by omega⟩⟩ else 0) • B idx := by
    intro f
    rw [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hstep : ∀ j : Fin (SD.len q),
        L * (f ⟨q, j⟩ • B ⟨q, j⟩) =
          if hj : (j : ℕ) + 1 < SD.len q then f ⟨q, j⟩ • B ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩ else 0 := by
      intro j
      rw [mul_smul_comm, SD.basis_apply, ← mul_assoc, ← pow_succ']
      split_ifs with hj
      · rw [SD.basis_apply]
      · have hge : SD.len q ≤ (j : ℕ) + 1 := by omega
        rw [z106 SD q hge, smul_zero]
    simp_rw [hstep]
    have hR_split : ∑ i : Fin (SD.len q),
        (if hi : 0 < (i : ℕ) then f ⟨q, ⟨(i : ℕ) - 1, by omega⟩⟩ else 0) • B ⟨q, i⟩ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (SD.len q) => 0 < (i : ℕ)),
        f ⟨q, ⟨(i : ℕ) - 1, by omega⟩⟩ • B ⟨q, i⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hR_split]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (SD.len q) => (j : ℕ) + 1 < SD.len q)]
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin (SD.len q) => ¬((j : ℕ) + 1 < SD.len q)),
        (if hj : (j : ℕ) + 1 < SD.len q then f ⟨q, j⟩ • B ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exact dif_neg (Finset.mem_filter.mp hj).2
    rw [hrest, add_zero]
    refine Finset.sum_nbij'
      (fun j => if hj : (j : ℕ) + 1 < SD.len q then ⟨(j : ℕ) + 1, hj⟩ else ⟨0, by have := SD.len_pos q; omega⟩)
      (fun i => ⟨(i : ℕ) - 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dif_pos hlt]
      simp
    · intro i hi
      have hpos := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dif_pos hlt]
      ext; simp
    · intro i hi
      have hpos := (Finset.mem_filter.mp hi).2
      have hlt : (i : ℕ) - 1 + 1 < SD.len q := by omega
      rw [dif_pos hlt]
      ext; dsimp only; omega
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dif_pos hlt, dif_pos hlt]
      have hfin : (⟨(⟨(j : ℕ) + 1, hlt⟩ : Fin (SD.len q)) - 1, by omega⟩ : Fin (SD.len q)) = j := by
        ext; simp
      rw [hfin]
  have hmulLp : ∀ (f : (Σ q : SD.α, Fin (SD.len q)) → K),
      L ^ (p - 1) * (∑ idx, f idx • B idx) =
        ∑ idx : Σ q : SD.α, Fin (SD.len q),
          (if hq : SD.len idx.1 = p ∧ (idx.2 : ℕ) = p - 1 then
            f ⟨idx.1, ⟨0, by have := SD.len_pos idx.1; omega⟩⟩
          else 0) • B idx := by
    intro f
    rw [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hstep : ∀ j : Fin (SD.len q),
        L ^ (p - 1) * (f ⟨q, j⟩ • B ⟨q, j⟩) =
          if hj : SD.len q = p ∧ (j : ℕ) = 0 then
            f ⟨q, j⟩ • B ⟨q, ⟨p - 1, by omega⟩⟩
          else 0 := by
      intro j
      rw [mul_smul_comm, SD.basis_apply, ← mul_assoc, ← pow_add]
      split_ifs with hj
      · rw [SD.basis_apply]
        congr 1
        simp [hj.2, L]
      · have hge : SD.len q ≤ p - 1 + (j : ℕ) := by
          have hle := SD.len_le q
          by_cases hqp : SD.len q = p
          · have hjne : (j : ℕ) ≠ 0 := fun h => hj ⟨hqp, h⟩
            omega
          · omega
        rw [z106 SD q hge, smul_zero]
    simp_rw [hstep]
    by_cases hqp : SD.len q = p
    · have h0lt : 0 < SD.len q := by omega
      have hplt : p - 1 < SD.len q := by omega
      rw [Finset.sum_eq_single (⟨0, h0lt⟩ : Fin (SD.len q))]
      · rw [dif_pos ⟨hqp, rfl⟩]
        symm
        rw [Finset.sum_eq_single (⟨p - 1, hplt⟩ : Fin (SD.len q))]
        · simp [hqp]
        · intro i _ hne
          have hine : (i : ℕ) ≠ p - 1 := fun h => hne (Fin.ext h)
          simp [hine]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hne
        have hjne : (j : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        exact dif_neg (fun hc => hjne hc.2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro i _; simp [hqp]
      · intro j _; exact dif_neg (fun hc => hqp hc.1)
  have hc0_cyc : ∀ (q : SD.α) (j : Fin (SD.len q)), (j : ℕ) + 1 < SD.len q → c0 ⟨q, j⟩ = 0 := by
    intro q j hj
    have h1 := hmulL (fun idx => c0 idx)
    rw [B.sum_repr a, hLa] at h1
    have h2 := z95 B _ h1.symm ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩
    have hpos : 0 < ((⟨(j : ℕ) + 1, hj⟩ : Fin (SD.len q)) : ℕ) := Nat.succ_pos _
    rw [dif_pos hpos] at h2
    have hfin : (⟨(⟨(j : ℕ) + 1, hj⟩ : Fin (SD.len q)) - 1, by omega⟩ : Fin (SD.len q)) = j := by
      ext; simp
    rwa [hfin] at h2
  have hc1_cyc : ∀ (q : SD.α), SD.len q = p →
      c1 ⟨q, ⟨0, by have := SD.len_pos q; omega⟩⟩ = 0 := by
    intro q hqp
    have h1 := hmulLp (fun idx => c1 idx)
    rw [B.sum_repr b, hLpb] at h1
    have hplt : p - 1 < SD.len q := by omega
    have h2 := z95 B _ h1.symm ⟨q, ⟨p - 1, hplt⟩⟩
    simpa [hqp] using h2
  let d0 : (Σ q : SD.α, Fin (SD.len q)) → K := fun idx =>
    if hj : (idx.2 : ℕ) + 1 < SD.len idx.1 then c1 ⟨idx.1, ⟨(idx.2 : ℕ) + 1, hj⟩⟩ else 0
  let d1 : (Σ q : SD.α, Fin (SD.len q)) → K := fun idx =>
    if hq : SD.len idx.1 = p ∧ (idx.2 : ℕ) = 0 then
      c0 ⟨idx.1, ⟨p - 1, by omega⟩⟩
    else 0
  let y0 : z1 K s := ∑ idx, d0 idx • B idx
  let y1 : z1 K s := ∑ idx, d1 idx • B idx
  let y : z0 K s 1 := fun q => if q.2 = ∅ then y0.coeff q.1 else y1.coeff q.1
  have hLy0 : L * y0 = b := by
    rw [hmulL d0, ← B.sum_repr b]
    refine Finset.sum_congr rfl fun ⟨q, i⟩ _ => ?_
    congr 1
    by_cases hi : 0 < (i : ℕ)
    · rw [dif_pos hi]
      dsimp only [d0]
      have hlt : (i : ℕ) - 1 + 1 < SD.len q := by omega
      rw [dif_pos hlt]
      have hfin : (⟨(i : ℕ) - 1 + 1, hlt⟩ : Fin (SD.len q)) = i := by
        ext; dsimp only; omega
      rw [hfin]
    · rw [dif_neg hi]
      have hi0 : (i : ℕ) = 0 := by omega
      have hieq : i = ⟨0, by have := SD.len_pos q; omega⟩ := Fin.ext hi0
      rw [hieq]
      symm
      by_cases hqp : SD.len q = p
      · exact hc1_cyc q hqp
      · have hqlt : SD.len q < p := by have := SD.len_le q; omega
        have hrel := SD.deg_rel q hqlt
        apply hc1_wt q ⟨0, by have := SD.len_pos q; omega⟩
        omega
  have hLpy1 : L ^ (p - 1) * y1 = a := by
    rw [hmulLp d1, ← B.sum_repr a]
    refine Finset.sum_congr rfl fun ⟨q, i⟩ _ => ?_
    congr 1
    by_cases hqp : SD.len q = p ∧ (i : ℕ) = p - 1
    · rw [dif_pos hqp]
      dsimp only [d1]
      rw [dif_pos ⟨hqp.1, rfl⟩]
      have hfin : (⟨p - 1, by omega⟩ : Fin (SD.len q)) = i := Fin.ext hqp.2.symm
      rw [hfin]
    · rw [dif_neg hqp]
      symm
      by_cases hlt : (i : ℕ) + 1 < SD.len q
      · exact hc0_cyc q i hlt
      · have hitop : (i : ℕ) = SD.len q - 1 := by omega
        have hqlt : SD.len q < p := by
          have hle := SD.len_le q
          by_contra hge
          have hqp' : SD.len q = p := by omega
          exact hqp ⟨hqp', by omega⟩
        have hrel := SD.deg_rel q hqlt
        have hpos := SD.len_pos q
        apply hc0_wt q i
        omega
  refine ⟨y, ?_, ?_⟩
  · intro T I hne
    rcases z219 I with rfl | rfl
    · simp only [y, ite_true, y0, z1.sum_coeff, z1.z76]
      refine Finset.sum_eq_zero fun ⟨q, j⟩ _ => ?_
      by_cases hdeg : SD.deg q + (j : ℕ) = T.card
      · dsimp only [d0]
        split_ifs with hj
        · have hne' : 2 * ((SD.deg q + ((j : ℕ) + 1) : ℕ) : ℤ) + ((p : ℤ) - 2) ≠ h := by
            unfold z0.z18 at hne
            simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hne
            omega
          rw [hc1_wt q ⟨(j : ℕ) + 1, hj⟩ hne', zero_mul]
        · rw [zero_mul]
      · rw [z74 SD q j T (Ne.symm hdeg), mul_zero]
    · have hne_empty : ({0} : Finset (Fin 1)) ≠ ∅ := Finset.singleton_ne_empty 0
      simp only [y, if_neg hne_empty, y1, z1.sum_coeff, z1.z76]
      refine Finset.sum_eq_zero fun ⟨q, j⟩ _ => ?_
      by_cases hdeg : SD.deg q + (j : ℕ) = T.card
      · dsimp only [d1]
        split_ifs with hq
        · have hne' : 2 * ((SD.deg q + (p - 1) : ℕ) : ℤ) ≠ h := by
            unfold z0.z18 at hne
            simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hne
            omega
          rw [hc0_wt q ⟨p - 1, by omega⟩ hne', zero_mul]
        · rw [zero_mul]
      · rw [z74 SD q j T (Ne.symm hdeg), mul_zero]
  · ext ⟨T, I⟩
    rcases z219 I with rfl | rfl
    · have hy1_eq : (⟨fun S => y (S, {0})⟩ : z1 K s) = y1 := by
        apply z1.ext; intro S; simp [y]
      rw [(hD_apply y T).1, hy1_eq, hLpy1]
    · have hy0_eq : (⟨fun S => y (S, ∅)⟩ : z1 K s) = y0 := by
        apply z1.ext; intro S; simp [y]
      rw [(hD_apply y T).2, hy0_eq, hLy0]
theorem z267 {K : Type*} [Field K] {p s : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (v : Fin s → K) (hv : ∀ a : Fin s, v a ≠ 0)
    (h : ℤ) (hh : h < (s : ℤ)) :
    z8 p (z0.z2 p (fun (_ : Fin 1) => v) (fun _ => (1 : K))) h := by
  let e := scaleExtEquiv (n := 1) v hv
  refine z172 e
    (fun h' x hx => z216 (fun a => (v a)⁻¹) hx)
    (fun h' y hy => z216 v hy)
    ?_ (lemma5_normalized hp hp2 h hh)
  intro x
  change scaleExt (fun a => (v a)⁻¹) (z0.z2 p (fun _ : Fin 1 => v) (fun _ => 1) x) =
    z0.z2 p (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => 1)
      (scaleExt (fun a => (v a)⁻¹) x)
  rw [z0.z21, z0.z21]
  have hlin : scaleAlg (fun a => (v a)⁻¹) (z1.z3 v) =
      z1.z3 (fun _ : Fin s => (1 : K)) := by
    rw [scaleAlg_linForm]
    congr 1; ext a; exact inv_mul_cancel₀ (hv a)
  simp only [Fin.sum_univ_one, one_smul, map_add, scaleExt_mulA, scaleExt_eps, scaleExt_iota,
    scaleAlg_pow, hlin]
end Lemma5

section BasisChange
variable {R : Type*} [CommRing R] {m n : ℕ}
def z60 (a b : Fin n → z1 R m) : z0 R m n →ₗ[R] z0 R m n :=
  ∑ k : Fin n, (z0.mulALin (a k) ∘ₗ z0.eps k + z0.mulALin (b k) ∘ₗ z0.iota k)
lemma z84 (a b : Fin n → z1 R m) (x : z0 R m n) :
    z60 a b x = ∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x)) := by
  simp [z60, LinearMap.sum_apply]
lemma z255 (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) :
    z0.z2 p u τ =
      z60 (fun i => z1.z3 (u i))
              (fun i => τ i • (z1.z3 (u i)) ^ (p - 1)) := by
  refine LinearMap.ext fun x => ?_
  rw [z0.z21, z84]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [z0.z102]
def transvOp (i j : Fin n) (c : R) : z0 R m n →ₗ[R] z0 R m n :=
  LinearMap.id + c • (z0.eps i ∘ₗ z0.iota j)
private lemma z117 (i j : Fin n) (c : R) (x : z0 R m n) :
    transvOp i j c x = x + c • z0.eps i (z0.iota j x) := rfl
private lemma z222 {i j : Fin n} (hij : i ≠ j) (x : z0 R m n) :
    z0.eps i (z0.iota j (z0.eps i (z0.iota j x))) = 0 := by
  have h1 : z0.iota j (z0.eps i (z0.iota j x)) =
      -z0.eps i (z0.iota j (z0.iota j x)) := by
    have h := z0.z53 i j (z0.iota j x)
    rw [if_neg hij] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [h1, z0.iota_self, map_zero, neg_zero, map_zero]
private lemma z213 {i j : Fin n} (hij : i ≠ j) (c : R) (x : z0 R m n) :
    transvOp i j c (transvOp i j (-c) x) = x := by
  simp only [z117, map_add, neg_smul, map_neg, map_smul,
    z222 hij, smul_zero, add_zero]
  abel
def transvEquiv {i j : Fin n} (hij : i ≠ j) (c : R) : z0 R m n ≃ₗ[R] z0 R m n :=
  LinearEquiv.ofLinearMap (transvOp i j c) (transvOp i j (-c))
    (LinearMap.ext fun x => z213 hij c x)
    (LinearMap.ext fun x => by
      have h := z213 hij (-c) x
      simpa using h)
private lemma z212 {p : ℕ} {h : ℤ} (i j : Fin n) (c : R)
    {x : z0 R m n} (hx : z0.z6 p h x) :
    z0.z6 p h (transvOp i j c x) := by
  rw [z117]
  refine hx.add ?_
  have h1 := (hx.iota j).eps i
  have heq : h - ((p : ℤ) - 2) + ((p : ℤ) - 2) = h := sub_add_cancel _ _
  rw [heq] at h1
  exact h1.smul c
private lemma z284 (i j : Fin n) (c : R) (g : z1 R m) (x : z0 R m n) :
    transvOp i j c (z0.mulA g x) = z0.mulA g (transvOp i j c x) := by
  simp only [z117, z0.iota_mulA, z0.eps_mulA, z0.z36,
    z0.z89]
private lemma transvOp_conj_eps {i j : Fin n} (hij : i ≠ j) (c : R) (k : Fin n) (x : z0 R m n) :
    transvOp i j c (z0.eps k (transvOp i j (-c) x)) =
      z0.eps k x + if k = j then c • z0.eps i x else 0 := by
  have hcomm : z0.eps i (z0.iota j (z0.eps k x)) -
      z0.eps k (z0.eps i (z0.iota j x)) =
      if k = j then z0.eps i x else 0 := by
    have h1 : z0.iota j (z0.eps k x) = (if k = j then x else 0) - z0.eps k (z0.iota j x) :=
      eq_sub_of_add_eq' (z0.z53 k j x)
    have h2 : z0.eps i (z0.eps k (z0.iota j x)) =
        -z0.eps k (z0.eps i (z0.iota j x)) :=
      eq_neg_of_add_eq_zero_left (z0.z259 i k (z0.iota j x))
    rw [h1, map_sub, h2, sub_neg_eq_add]
    split_ifs <;> simp
  have hquad : z0.eps i (z0.iota j (z0.eps k (z0.eps i (z0.iota j x)))) = 0 := by
    have h1 : z0.iota j (z0.eps k (z0.eps i (z0.iota j x))) =
        (if k = j then z0.eps i (z0.iota j x) else 0) -
          z0.eps k (z0.iota j (z0.eps i (z0.iota j x))) :=
      eq_sub_of_add_eq' (z0.z53 k j _)
    rw [h1, map_sub]
    have h2 : z0.eps i (z0.eps k (z0.iota j (z0.eps i (z0.iota j x)))) = 0 := by
      have ha : z0.eps i (z0.eps k (z0.iota j (z0.eps i (z0.iota j x)))) =
          -z0.eps k (z0.eps i (z0.iota j (z0.eps i (z0.iota j x)))) :=
        eq_neg_of_add_eq_zero_left (z0.z259 i k _)
      rw [ha, z222 hij, map_zero, neg_zero]
    rw [h2, sub_zero]
    split_ifs
    · rw [z0.eps_self]
    · rw [map_zero]
  simp only [z117, map_add, neg_smul, map_neg, map_smul, hquad, smul_zero, add_zero]
  have hstep : z0.eps k x + c • z0.eps i (z0.iota j (z0.eps k x)) +
      -(c • z0.eps k (z0.eps i (z0.iota j x))) =
      z0.eps k x + c • (z0.eps i (z0.iota j (z0.eps k x)) -
        z0.eps k (z0.eps i (z0.iota j x))) := by
    rw [smul_sub]; abel
  rw [hstep, hcomm]
  split_ifs <;> simp
private lemma z285 {i j : Fin n} (hij : i ≠ j) (c : R) (k : Fin n) (x : z0 R m n) :
    transvOp i j c (z0.iota k (transvOp i j (-c) x)) =
      z0.iota k x - if k = i then c • z0.iota j x else 0 := by
  have hcomm : z0.eps i (z0.iota j (z0.iota k x)) -
      z0.iota k (z0.eps i (z0.iota j x)) =
      -(if k = i then z0.iota j x else 0) := by
    have h1 : z0.iota j (z0.iota k x) = -z0.iota k (z0.iota j x) :=
      eq_neg_of_add_eq_zero_left (z0.z139 j k x)
    have h2 : z0.eps i (z0.iota k (z0.iota j x)) =
        (if i = k then z0.iota j x else 0) - z0.iota k (z0.eps i (z0.iota j x)) :=
      eq_sub_of_add_eq (z0.z53 i k (z0.iota j x))
    rw [h1, map_neg, h2]
    by_cases hki : k = i
    · subst hki; simp
    · have hik : ¬i = k := fun h => hki h.symm
      simp [hki, hik]
  have hquad : z0.eps i (z0.iota j (z0.iota k (z0.eps i (z0.iota j x)))) = 0 := by
    have h1 : z0.iota j (z0.iota k (z0.eps i (z0.iota j x))) =
        -z0.iota k (z0.iota j (z0.eps i (z0.iota j x))) :=
      eq_neg_of_add_eq_zero_left (z0.z139 j k _)
    have h2 : z0.iota j (z0.eps i (z0.iota j x)) =
        -z0.eps i (z0.iota j (z0.iota j x)) := by
      have h := z0.z53 i j (z0.iota j x)
      rw [if_neg hij] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [h1, h2, z0.iota_self, map_zero, neg_zero, map_zero, neg_zero, map_zero]
  simp only [z117, map_add, neg_smul, map_neg, map_smul, hquad, smul_zero, add_zero]
  have hstep : z0.iota k x + c • z0.eps i (z0.iota j (z0.iota k x)) +
      -(c • z0.iota k (z0.eps i (z0.iota j x))) =
      z0.iota k x + c • (z0.eps i (z0.iota j (z0.iota k x)) -
        z0.iota k (z0.eps i (z0.iota j x))) := by
    rw [smul_sub]; abel
  rw [hstep, hcomm, smul_neg, sub_eq_add_neg]
  split_ifs <;> simp
private lemma z246 {i j : Fin n} (hij : i ≠ j) (c : R)
    (a b : Fin n → z1 R m) (x : z0 R m n) :
    transvOp i j c (z60 a b (transvOp i j (-c) x)) =
      z60 (fun k => a k + if k = i then c • a j else 0)
              (fun k => b k - if k = j then c • b i else 0) x := by
  rw [z84, z84, map_sum]
  have h1 : ∑ k : Fin n, transvOp i j c (z0.mulA (a k) (z0.eps k (transvOp i j (-c) x)) +
      z0.mulA (b k) (z0.iota k (transvOp i j (-c) x))) =
      (∑ k : Fin n, z0.mulA (a k) (z0.eps k x)) +
      z0.mulA (c • a j) (z0.eps i x) +
      ((∑ k : Fin n, z0.mulA (b k) (z0.iota k x)) -
       z0.mulA (c • b i) (z0.iota j x)) := by
    have hsplit : ∀ k : Fin n,
        transvOp i j c (z0.mulA (a k) (z0.eps k (transvOp i j (-c) x)) +
          z0.mulA (b k) (z0.iota k (transvOp i j (-c) x))) =
        (z0.mulA (a k) (z0.eps k x) +
          if k = j then z0.mulA (c • a j) (z0.eps i x) else 0) +
        (z0.mulA (b k) (z0.iota k x) -
          if k = i then z0.mulA (c • b i) (z0.iota j x) else 0) := by
      intro k
      rw [map_add, z284, z284, transvOp_conj_eps hij, z285 hij,
          z0.z36, sub_eq_add_neg (z0.iota k x), z0.z36]
      congr 1
      · congr 1
        split_ifs with hkj
        · subst hkj; rw [z0.z89, z0.z102]
        · rw [z0.z25]
      · rw [sub_eq_add_neg]
        congr 1
        have hneg : ∀ y : z0 R m n, z0.mulA (b k) (-y) = -z0.mulA (b k) y := fun y => by
          have := z0.z36 (b k) y (-y)
          rw [add_neg_cancel, z0.z25] at this
          exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg]
        congr 1
        split_ifs with hki
        · subst hki; rw [z0.z89, z0.z102]
        · rw [z0.z25]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h1]
  have h2 : ∑ k : Fin n, (z0.mulA (a k + if k = i then c • a j else 0) (z0.eps k x) +
      z0.mulA (b k - if k = j then c • b i else 0) (z0.iota k x)) =
      (∑ k : Fin n, z0.mulA (a k) (z0.eps k x)) +
      z0.mulA (c • a j) (z0.eps i x) +
      ((∑ k : Fin n, z0.mulA (b k) (z0.iota k x)) -
       z0.mulA (c • b i) (z0.iota j x)) := by
    have hsplit : ∀ k : Fin n,
        z0.mulA (a k + if k = i then c • a j else 0) (z0.eps k x) +
          z0.mulA (b k - if k = j then c • b i else 0) (z0.iota k x) =
        (z0.mulA (a k) (z0.eps k x) +
          if k = i then z0.mulA (c • a j) (z0.eps i x) else 0) +
        (z0.mulA (b k) (z0.iota k x) -
          if k = j then z0.mulA (c • b i) (z0.iota j x) else 0) := by
      intro k
      rw [z0.z79, sub_eq_add_neg (b k), z0.z79]
      congr 1
      · congr 1
        split_ifs with hki
        · subst hki; rfl
        · rw [z0.z54]
      · rw [sub_eq_add_neg]
        congr 1
        have hneg : ∀ g : z1 R m, z0.mulA (-g) (z0.iota k x) = -z0.mulA g (z0.iota k x) :=
          fun g => by
            have := z0.z79 g (-g) (z0.iota k x)
            rw [add_neg_cancel, z0.z54] at this
            exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg]
        congr 1
        split_ifs with hkj
        · subst hkj; rfl
        · rw [z0.z54]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h2]
def diagAllOp (D : Fin n → R) : z0 R m n →ₗ[R] z0 R m n where
  toFun x q := (∏ i ∈ q.2, D i) * x q
  map_add' x y := by ext ⟨S, I⟩; simp [mul_add]
  map_smul' r x := by ext ⟨S, I⟩; simp [mul_left_comm]
private lemma z90 (D : Fin n → R) (x : z0 R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    diagAllOp D x (S, I) = (∏ i ∈ I, D i) * x (S, I) := rfl
private lemma z201 {p : ℕ} {h : ℤ} (D : Fin n → R)
    {x : z0 R m n} (hx : z0.z6 p h x) :
    z0.z6 p h (diagAllOp D x) := fun S I hne => by
  simp [z90, hx S I hne]
private lemma z273 (D : Fin n → R) (g : z1 R m) (x : z0 R m n) :
    diagAllOp D (z0.mulA g x) = z0.mulA g (diagAllOp D x) := by
  ext ⟨S, I⟩
  simp only [z90, z0.z35, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => by ring
section FieldBasisChange
variable {K : Type*} [Field K]
lemma z221 {p : ℕ} (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    ∃ (e : z0 K m n ≃ₗ[K] z0 K m n),
      (∀ h x, z0.z6 p h x → z0.z6 p h (e x)) ∧
      (∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y)) ∧
      (∀ (a b : Fin n → z1 K m) (x : z0 K m n),
        e (z60 a b (e.symm x)) =
          z60 (fun k => ∑ j : Fin n, M k j • a j)
                  (fun k => ∑ j : Fin n, M⁻¹ j k • b j) x) := by
  let PropM : Matrix (Fin n) (Fin n) K → Prop := fun N =>
    ∃ (e : z0 K m n ≃ₗ[K] z0 K m n),
      (∀ h x, z0.z6 p h x → z0.z6 p h (e x)) ∧
      (∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y)) ∧
      (∀ (a b : Fin n → z1 K m) (x : z0 K m n),
        e (z60 a b (e.symm x)) =
          z60 (fun k => ∑ j : Fin n, N k j • a j)
                  (fun k => ∑ j : Fin n, N⁻¹ j k • b j) x)
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero PropM M hM ?_ ?_ ?_
  ·
    intro D hD
    have hDne : ∀ i : Fin n, D i ≠ 0 := by
      rw [Matrix.det_diagonal] at hD
      intro i hi
      exact hD (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let e : z0 K m n ≃ₗ[K] z0 K m n :=
      LinearEquiv.ofLinearMap (diagAllOp D) (diagAllOp (fun i => (D i)⁻¹))
        (LinearMap.ext fun x => by
          ext ⟨S, I⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, z90, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, one_mul])
        (LinearMap.ext fun x => by
          ext ⟨S, I⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, z90, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, (D i)⁻¹ * D i = 1 :=
            Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hDne i)
          rw [h1, one_mul])
    have hinv : (Matrix.diagonal D)⁻¹ = Matrix.diagonal (fun i => (D i)⁻¹) := by
      have hmul : Matrix.diagonal (fun i => (D i)⁻¹) * Matrix.diagonal D = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · exact inv_mul_cancel₀ (hDne i)
        · rfl
      exact Matrix.inv_eq_left_inv hmul
    refine ⟨e, fun h x hx => z201 D hx,
      fun h y hy => z201 (fun i => (D i)⁻¹) hy, fun a b x => ?_⟩
    change diagAllOp D (z60 a b (diagAllOp (fun i => (D i)⁻¹) x)) = _
    rw [z84, z84, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ha_eq : ∑ j : Fin n, Matrix.diagonal D k j • a j = D k • a k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hb_eq : ∑ j : Fin n, (Matrix.diagonal D)⁻¹ j k • b j = (D k)⁻¹ • b k := by
      rw [hinv, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [ha_eq, hb_eq, map_add, z273, z273]
    have heps : diagAllOp D (z0.eps k (diagAllOp (fun i => (D i)⁻¹) x)) =
        D k • z0.eps k x := by
      ext ⟨S, I⟩
      simp only [z90, z0.eps_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ I
      · rw [if_pos hk, if_pos hk]
        have hprod : (∏ i ∈ I, D i) * (∏ i ∈ I.erase k, (D i)⁻¹) = D k := by
          rw [← Finset.mul_prod_erase I D hk, mul_assoc, ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I.erase k, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, mul_one]
        calc (∏ i ∈ I, D i) * ((z0.extSign k I : K) * ((∏ i ∈ I.erase k, (D i)⁻¹) * x (S, I.erase k)))
            = ((∏ i ∈ I, D i) * (∏ i ∈ I.erase k, (D i)⁻¹)) * ((z0.extSign k I : K) * x (S, I.erase k)) := by ring
          _ = D k * ((z0.extSign k I : K) * x (S, I.erase k)) := by rw [hprod]
      · rw [if_neg hk, if_neg hk, mul_zero, mul_zero]
    have hiota : diagAllOp D (z0.iota k (diagAllOp (fun i => (D i)⁻¹) x)) =
        (D k)⁻¹ • z0.iota k x := by
      ext ⟨S, I⟩
      simp only [z90, z0.z52, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∉ I
      · rw [if_pos hk, if_pos hk]
        have hprod : (∏ i ∈ I, D i) * (∏ i ∈ insert k I, (D i)⁻¹) = (D k)⁻¹ := by
          rw [Finset.prod_insert hk, mul_left_comm, ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, mul_one]
        calc (∏ i ∈ I, D i) * ((z0.extSign k I : K) * ((∏ i ∈ insert k I, (D i)⁻¹) * x (S, insert k I)))
            = ((∏ i ∈ I, D i) * (∏ i ∈ insert k I, (D i)⁻¹)) * ((z0.extSign k I : K) * x (S, insert k I)) := by ring
          _ = (D k)⁻¹ * ((z0.extSign k I : K) * x (S, insert k I)) := by rw [hprod]
      · rw [if_neg hk, if_neg hk, mul_zero, mul_zero]
    rw [heps, hiota, z0.z89, z0.z89,
        z0.z102, z0.z102]
  ·
    intro t
    refine ⟨transvEquiv t.hij t.c,
      fun h x hx => z212 t.i t.j t.c hx,
      fun h y hy => z212 t.i t.j (-t.c) hy,
      fun a b x => ?_⟩
    change transvOp t.i t.j t.c (z60 a b (transvOp t.i t.j (-t.c) x)) = _
    rw [z246 t.hij t.c a b x]
    have htinv : t.toMatrix⁻¹ = t.inv.toMatrix :=
      Matrix.inv_eq_left_inv t.inv_mul
    have ha_eq : (fun k => a k + if k = t.i then t.c • a t.j else 0) =
        fun k => ∑ l : Fin n, t.toMatrix k l • a l := by
      funext k; apply z1.ext; intro S
      have hsum : ∑ l : Fin n, t.toMatrix k l • a l = a k + if k = t.i then t.c • a t.j else 0 := by
        have hmat : ∀ l : Fin n, t.toMatrix k l • a l =
            (if k = l then a l else 0) + (if k = t.i ∧ l = t.j then t.c • a l else 0) := by
          intro l
          change ((1 : Matrix (Fin n) (Fin n) K) k l + Matrix.single t.i t.j t.c k l) • a l = _
          rw [add_smul, Matrix.one_apply, Matrix.single]
          simp only [Matrix.of_apply]
          congr 1
          · split_ifs <;> simp
          · by_cases h1 : k = t.i <;> by_cases h2 : l = t.j
            · subst h1; subst h2; simp
            · have h2' : ¬(t.j = l) := fun h => h2 h.symm
              simp [h1, h2, h2']
            · have h1' : ¬(t.i = k) := fun h => h1 h.symm
              simp [h1, h1', h2]
            · have h1' : ¬(t.i = k) := fun h => h1 h.symm
              simp [h1, h1', h2]
        simp_rw [hmat, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · rw [Finset.sum_eq_single t.j]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ t.j) h
      rw [hsum]
    have hb_eq : (fun k => b k - if k = t.j then t.c • b t.i else 0) =
        fun k => ∑ l : Fin n, t.toMatrix⁻¹ l k • b l := by
      funext k; apply z1.ext; intro S
      rw [htinv]
      have hsum : ∑ l : Fin n, t.inv.toMatrix l k • b l = b k - if k = t.j then t.c • b t.i else 0 := by
        have hmat : ∀ l : Fin n, t.inv.toMatrix l k • b l =
            (if l = k then b l else 0) + (if l = t.i ∧ k = t.j then (-t.c) • b l else 0) := by
          intro l
          change ((1 : Matrix (Fin n) (Fin n) K) l k + Matrix.single t.i t.j (-t.c) l k) • b l = _
          rw [add_smul, Matrix.one_apply, Matrix.single]
          simp only [Matrix.of_apply]
          congr 1
          · split_ifs <;> simp
          · by_cases h1 : l = t.i <;> by_cases h2 : k = t.j
            · subst h1; subst h2; simp
            · have h2' : ¬(t.j = k) := fun h => h2 h.symm
              simp [h1, h2, h2']
            · have h1' : ¬(t.i = l) := fun h => h1 h.symm
              simp [h1, h1', h2]
            · have h1' : ¬(t.i = l) := fun h => h1 h.symm
              simp [h1, h1', h2]
        simp_rw [hmat, Finset.sum_add_distrib]
        rw [sub_eq_add_neg]
        congr 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · rw [Finset.sum_eq_single t.i]
          · simp; split_ifs <;> simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ t.i) h
      rw [hsum]
    rw [ha_eq, hb_eq]
  ·
    intro A B hA hB ⟨eA, hAwt, hAinv, hAconj⟩ ⟨eB, hBwt, hBinv, hBconj⟩
    refine ⟨eB.trans eA,
      fun h x hx => hAwt h _ (hBwt h x hx),
      fun h y hy => hBinv h _ (hAinv h y hy),
      fun a b x => ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    rw [hBconj, hAconj]
    have hABinv : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
      have hA_isUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
      have hB_isUnit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
      have hmul : (B⁻¹ * A⁻¹) * (A * B) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A B, Matrix.nonsing_inv_mul A hA_isUnit,
            Matrix.one_mul, Matrix.nonsing_inv_mul B hB_isUnit]
      exact Matrix.inv_eq_left_inv hmul
    have ha_eq : (fun k => ∑ r : Fin n, A k r • ∑ s : Fin n, B r s • a s) =
        fun k => ∑ s : Fin n, (A * B) k s • a s := by
      funext k; apply z1.ext; intro S
      simp only [z1.sum_coeff, z1.z76, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    have hb_eq : (fun k => ∑ r : Fin n, A⁻¹ r k • ∑ s : Fin n, B⁻¹ s r • b s) =
        fun k => ∑ s : Fin n, (A * B)⁻¹ s k • b s := by
      funext k; apply z1.ext; intro S
      rw [hABinv]
      simp only [z1.sum_coeff, z1.z76, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    rw [ha_eq, hb_eq]
end FieldBasisChange
end BasisChange
section PolySyzygy
variable {K : Type*} [CommRing K]
private def evalLast0 {n : ℕ} : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun k : Fin (n + 1) =>
    if hk : k = Fin.last n then 0 else MvPolynomial.X (k.castPred hk)
private def liftLast {n : ℕ} : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.rename Fin.castSucc
private lemma z88 {n : ℕ} (i : Fin n) :
    evalLast0 (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K) = MvPolynomial.X i := by
  simp [evalLast0, Fin.castSucc_ne_last]
private lemma evalLast0_X_last {n : ℕ} :
    evalLast0 (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) = 0 := by
  simp [evalLast0]
private lemma z298 {n : ℕ} (P : MvPolynomial (Fin n) K) :
    evalLast0 (liftLast P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalLast0, liftLast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      simp [liftLast, z88]
private lemma liftLast_eq_aeval {n : ℕ} (P : MvPolynomial (Fin n) K) :
    liftLast P = MvPolynomial.aeval (fun i : Fin n => (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [liftLast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [liftLast]
private lemma z149 {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous d) : (liftLast P).IsHomogeneous d := by
  rw [liftLast_eq_aeval]
  have h2 := MvPolynomial.IsHomogeneous.aeval hP
    (fun i : Fin n => (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K))
    (fun i => MvPolynomial.isHomogeneous_X _ _)
  simpa [mul_one] using h2
private lemma z233 {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : P.IsHomogeneous d) : (evalLast0 P).IsHomogeneous d := by
  let g : Fin (n + 1) → MvPolynomial (Fin n) K :=
    fun k => if hk : k = Fin.last n then 0 else MvPolynomial.X (k.castPred hk)
  have h1 : ∀ k : Fin (n + 1), (g k).IsHomogeneous 1 := by
    intro k
    dsimp only [g]
    split_ifs
    · exact MvPolynomial.isHomogeneous_zero _ _ 1
    · exact MvPolynomial.isHomogeneous_X _ _
  have h2 := MvPolynomial.IsHomogeneous.aeval hP g h1
  simpa [evalLast0, g, mul_one] using h2
private def divLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ s ∈ P.support,
    if 0 < s (Fin.last n) then
      MvPolynomial.monomial (s - Finsupp.single (Fin.last n) 1) (P.coeff s)
    else 0
private lemma z260 {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : P.IsHomogeneous (d + 1)) : (divLast P).IsHomogeneous d := by
  unfold divLast
  refine MvPolynomial.IsHomogeneous.sum P.support _ d fun s hs => ?_
  split_ifs with hpos
  · apply MvPolynomial.isHomogeneous_monomial
    have hcoeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hdeg : s.degree = d + 1 := by
      by_contra hne
      exact hcoeff (hP.coeff_eq_zero hne)
    have hle : Finsupp.single (Fin.last n) 1 ≤ s := by
      intro k
      by_cases hk : k = Fin.last n
      · subst hk; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hk]; exact Nat.zero_le _
    have hadd : (s - Finsupp.single (Fin.last n) 1) + Finsupp.single (Fin.last n) 1 = s :=
      tsub_add_cancel_of_le hle
    have hdeg_add : (s - Finsupp.single (Fin.last n) 1).degree +
        (Finsupp.single (Fin.last n) 1).degree = s.degree := by
      rw [← map_add Finsupp.degree, hadd]
    have hdeg1 : (Finsupp.single (Fin.last n) 1).degree = 1 := by
      change ∑ i ∈ (Finsupp.single (Fin.last n) 1).support, Finsupp.single (Fin.last n) 1 i = 1
      simp
    omega
  · exact MvPolynomial.isHomogeneous_zero _ _ d
private lemma z134 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) :
    P = liftLast (evalLast0 P) + MvPolynomial.X (Fin.last n) * divLast P := by
  have hP : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
  have hlift : liftLast (evalLast0 P) =
      ∑ s ∈ P.support, liftLast (evalLast0 (MvPolynomial.monomial s (P.coeff s))) := by
    conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  conv_lhs => rw [hP]
  rw [hlift, divLast, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hpos : 0 < s (Fin.last n)
  · rw [if_pos hpos]
    have heval0 : evalLast0 (MvPolynomial.monomial s (P.coeff s)) = 0 := by
      rw [evalLast0, MvPolynomial.aeval_monomial, Finsupp.prod]
      have hmem : Fin.last n ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [← Finset.mul_prod_erase s.support _ hmem, dif_pos rfl, zero_pow (by omega),
          zero_mul, mul_zero]
    rw [heval0, map_zero, zero_add, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun t => MvPolynomial.monomial t (P.coeff s)) ?_
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hk : k = Fin.last n
    · subst hk; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hk, zero_add, Nat.sub_zero]
  · rw [if_neg hpos, mul_zero, add_zero]
    have hs0 : s (Fin.last n) = 0 := by omega
    rw [evalLast0, MvPolynomial.aeval_monomial, map_mul, map_finsuppProd]
    have hC : liftLast (algebraMap K (MvPolynomial (Fin n) K) (P.coeff s)) =
        MvPolynomial.C (P.coeff s) := by
      simp [liftLast]
    rw [hC, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkne : k ≠ Fin.last n := by
      intro h; subst h
      exact (Finsupp.mem_support_iff.mp hk) hs0
    rw [dif_neg hkne, map_pow]
    simp [liftLast, Fin.castSucc_castPred k hkne]
private lemma X_mul_eq_zero_iff {n : ℕ} (k : Fin n) (P : MvPolynomial (Fin n) K) :
    MvPolynomial.X k * P = 0 → P = 0 := by
  intro h
  ext s
  have h1 := congrArg (fun Q => Q.coeff (Finsupp.single k 1 + s)) h
  rw [MvPolynomial.coeff_X_mul] at h1
  simpa using h1
lemma z194 :
    ∀ (n d : ℕ) (C : Fin n → MvPolynomial (Fin n) K),
      (∀ k, (C k).IsHomogeneous (d + 1)) →
      (∑ k : Fin n, MvPolynomial.X k * C k = 0) →
      ∃ F : Fin n → Fin n → MvPolynomial (Fin n) K,
        (∀ i j, (F i j).IsHomogeneous d) ∧
        ∀ k : Fin n, C k = ∑ i : Fin n, ∑ j : Fin n,
          F i j * ((if k = i then MvPolynomial.X j else 0) -
                   (if k = j then MvPolynomial.X i else 0))
  | 0, d, C, _, _ => ⟨fun i _ => i.elim0, fun i => i.elim0, fun k => k.elim0⟩
  | n + 1, d, C, hhom, hrel => by
      let last : Fin (n + 1) := Fin.last n
      let C0 : Fin n → MvPolynomial (Fin n) K := fun i => evalLast0 (C i.castSucc)
      have hC0_hom : ∀ i : Fin n, (C0 i).IsHomogeneous (d + 1) :=
        fun i => z233 (hhom i.castSucc)
      have hC0_rel : ∑ i : Fin n, MvPolynomial.X i * C0 i = 0 := by
        have h := congrArg evalLast0 hrel
        rw [map_zero, map_sum, Fin.sum_univ_castSucc] at h
        simp only [map_mul, z88, evalLast0_X_last, zero_mul, add_zero] at h
        exact h
      obtain ⟨F0, hF0_hom, hF0_eq⟩ := z194 n d C0 hC0_hom hC0_rel
      let R : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := fun k =>
        C k - ∑ a : Fin n, ∑ b : Fin n,
          liftLast (F0 a b) *
            ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
             (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))
      have hR_hom : ∀ k : Fin (n + 1), (R k).IsHomogeneous (d + 1) := by
        intro k
        refine (hhom k).sub (MvPolynomial.IsHomogeneous.sum Finset.univ _ (d + 1) fun a _ =>
          MvPolynomial.IsHomogeneous.sum Finset.univ _ (d + 1) fun b _ => ?_)
        have hterm : ((if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) -
            (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)).IsHomogeneous 1 := by
          refine MvPolynomial.IsHomogeneous.sub ?_ ?_
          · split_ifs
            · exact MvPolynomial.isHomogeneous_X _ _
            · exact MvPolynomial.isHomogeneous_zero _ _ 1
          · split_ifs
            · exact MvPolynomial.isHomogeneous_X _ _
            · exact MvPolynomial.isHomogeneous_zero _ _ 1
        exact (z149 (hF0_hom a b)).mul hterm
      have hR_rel : ∑ k : Fin (n + 1), MvPolynomial.X k * R k = 0 := by
        have hsplit : ∑ k : Fin (n + 1), MvPolynomial.X k * R k =
            (∑ k : Fin (n + 1), MvPolynomial.X k * C k) -
            ∑ k : Fin (n + 1), MvPolynomial.X k *
              (∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [R]; rw [mul_sub]
        rw [hsplit, hrel, zero_sub, neg_eq_zero]
        have hswap : ∑ k : Fin (n + 1), MvPolynomial.X k *
            (∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
              ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
               (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) =
            ∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
              ∑ k : Fin (n + 1), MvPolynomial.X k *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hswap]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hinner : ∑ k : Fin (n + 1), MvPolynomial.X k *
            ((if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) -
             (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ k : Fin (n + 1), MvPolynomial.X k *
              (if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) =
              MvPolynomial.X a.castSucc * MvPolynomial.X b.castSucc := by
            rw [Finset.sum_eq_single a.castSucc]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : ∑ k : Fin (n + 1), MvPolynomial.X k *
              (if k = b.castSucc then MvPolynomial.X a.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) =
              MvPolynomial.X b.castSucc * MvPolynomial.X a.castSucc := by
            rw [Finset.sum_eq_single b.castSucc]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2, mul_comm, sub_self]
        rw [hinner, mul_zero]
      have hR_eval0 : ∀ i : Fin n, evalLast0 (R i.castSucc) = 0 := by
        intro i
        dsimp only [R]
        rw [map_sub, map_sum]
        have hsum : ∑ a : Fin n, evalLast0 (∑ b : Fin n, liftLast (F0 a b) *
            ((if i.castSucc = a.castSucc then MvPolynomial.X b.castSucc else 0) -
             (if i.castSucc = b.castSucc then MvPolynomial.X a.castSucc else 0))) = C0 i := by
          rw [hF0_eq i]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_mul, z298, map_sub]
          congr 1
          congr 1
          · by_cases hia : i = a
            · subst hia; simp [z88]
            · have hne : i.castSucc ≠ a.castSucc := fun h => hia (Fin.castSucc_injective n h)
              simp [hia, hne]
          · by_cases hib : i = b
            · subst hib; simp [z88]
            · have hne : i.castSucc ≠ b.castSucc := fun h => hib (Fin.castSucc_injective n h)
              simp [hib, hne]
        rw [hsum, sub_self]
      let Q : Fin n → MvPolynomial (Fin (n + 1)) K := fun i => divLast (R i.castSucc)
      have hQ_hom : ∀ i : Fin n, (Q i).IsHomogeneous d := fun i => z260 (hR_hom i.castSucc)
      have hQ_eq : ∀ i : Fin n, R i.castSucc = MvPolynomial.X last * Q i := by
        intro i
        have h := z134 (R i.castSucc)
        rw [hR_eval0 i, map_zero, zero_add] at h
        exact h
      have hR_last : R last = -∑ i : Fin n, MvPolynomial.X i.castSucc * Q i := by
        have hmul0 : MvPolynomial.X last * (R last + ∑ i : Fin n, MvPolynomial.X i.castSucc * Q i) = 0 := by
          rw [mul_add, Finset.mul_sum]
          have h1 : ∑ i : Fin n, MvPolynomial.X last * (MvPolynomial.X i.castSucc * Q i) =
              ∑ i : Fin n, MvPolynomial.X i.castSucc * R i.castSucc := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hQ_eq i]; ring
          rw [h1, add_comm (MvPolynomial.X last * R last)]
          simpa [Fin.sum_univ_castSucc, last] using hR_rel
        have hsum0 : R last + ∑ i : Fin n, MvPolynomial.X i.castSucc * Q i = 0 :=
          X_mul_eq_zero_iff last _ hmul0
        exact eq_neg_of_add_eq_zero_left hsum0
      let F : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := fun u w =>
        if hu : u = last then 0
        else if hw : w = last then Q (u.castPred hu)
        else liftLast (F0 (u.castPred hu) (w.castPred hw))
      refine ⟨F, ?_, ?_⟩
      · intro u w
        dsimp only [F]
        split_ifs
        · exact MvPolynomial.isHomogeneous_zero _ _ d
        · exact hQ_hom _
        · exact z149 (hF0_hom _ _)
      · intro k
        have hF_sum : ∑ u : Fin (n + 1), ∑ w : Fin (n + 1),
            F u w * ((if k = u then MvPolynomial.X w else 0) - (if k = w then MvPolynomial.X u else 0)) =
            (∑ a : Fin n, ∑ b : Fin n,
              liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) +
            ∑ a : Fin n, Q a *
              ((if k = a.castSucc then MvPolynomial.X last else 0) -
               (if k = last then MvPolynomial.X a.castSucc else 0)) := by
          rw [Fin.sum_univ_castSucc]
          have hlast_u : ∑ w : Fin (n + 1), F last w *
              ((if k = last then MvPolynomial.X w else 0) - (if k = w then MvPolynomial.X last else 0)) = 0 := by
            refine Finset.sum_eq_zero fun w _ => ?_
            simp [F]
          rw [hlast_u, add_zero]
          have hsplit : ∀ a : Fin n,
              ∑ w : Fin (n + 1), F a.castSucc w *
                ((if k = a.castSucc then MvPolynomial.X w else 0) -
                 (if k = w then MvPolynomial.X a.castSucc else 0)) =
              (∑ b : Fin n, liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) +
              Q a * ((if k = a.castSucc then MvPolynomial.X last else 0) -
                (if k = last then MvPolynomial.X a.castSucc else 0)) := by
            intro a
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun b _ => ?_
              have ha : a.castSucc ≠ last := Fin.castSucc_ne_last a
              have hb : b.castSucc ≠ last := Fin.castSucc_ne_last b
              simp [F, ha, hb]
            · have ha : a.castSucc ≠ last := Fin.castSucc_ne_last a
              simp [F, ha, last]
          simp_rw [hsplit, Finset.sum_add_distrib]
        rw [hF_sum]
        have hC_eq : C k = (∑ a : Fin n, ∑ b : Fin n,
            liftLast (F0 a b) *
              ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
               (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) + R k := by
          dsimp only [R]; abel
        rw [hC_eq]
        congr 1
        by_cases hk : k = last
        · subst hk
          rw [hR_last]
          have hsum_last : ∑ a : Fin n, Q a *
              ((if last = a.castSucc then MvPolynomial.X last else (0 : MvPolynomial (Fin (n + 1)) K)) -
               (if last = last then MvPolynomial.X a.castSucc else 0)) =
              -∑ a : Fin n, MvPolynomial.X a.castSucc * Q a := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hne : last ≠ a.castSucc := (Fin.castSucc_ne_last a).symm
            simp [hne, mul_comm]
          exact hsum_last.symm
        · let i : Fin n := k.castPred hk
          have hki : k = i.castSucc := (Fin.castSucc_castPred k hk).symm
          rw [hki, hQ_eq i]
          symm
          rw [Finset.sum_eq_single i]
          · have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
            simp [hne, mul_comm]
          · intro a _ ha
            have hne1 : i.castSucc ≠ a.castSucc := fun h => ha (Fin.castSucc_injective n h).symm
            have hne2 : i.castSucc ≠ last := Fin.castSucc_ne_last i
            simp [hne1, hne2]
          · intro h; exact absurd (Finset.mem_univ i) h
end PolySyzygy
section IotaIotaConj
variable {R : Type*} [CommRing R] {m n : ℕ}
def z32 (f : z1 R m) (i j : Fin n) : z0 R m n →ₗ[R] z0 R m n :=
  LinearMap.id + z0.mulALin f ∘ₗ z0.iota i ∘ₗ z0.iota j
private lemma z126 (f : z1 R m) (i j : Fin n) (x : z0 R m n) :
    z32 f i j x = x + z0.mulA f (z0.iota i (z0.iota j x)) := rfl
private lemma z130 (i j k : Fin n) (x : z0 R m n) :
    z0.iota i (z0.iota j (z0.iota k x)) =
      z0.iota k (z0.iota i (z0.iota j x)) := by
  have h1 : z0.iota j (z0.iota k x) = -z0.iota k (z0.iota j x) :=
    eq_neg_of_add_eq_zero_left (z0.z139 j k x)
  have h2 : z0.iota i (z0.iota k (z0.iota j x)) =
      -z0.iota k (z0.iota i (z0.iota j x)) :=
    eq_neg_of_add_eq_zero_left (z0.z139 i k (z0.iota j x))
  rw [h1, map_neg, h2, neg_neg]
private lemma iota_iota_sq (i j : Fin n) (x : z0 R m n) :
    z0.iota i (z0.iota j (z0.iota i (z0.iota j x))) = 0 := by
  rw [z130 i j i, z0.iota_self]
private lemma z131 (f : z1 R m) (i j : Fin n) (x : z0 R m n) :
    z32 f i j (z32 (-f) i j x) = x := by
  have hneg : ∀ y : z0 R m n, z0.mulA (-f) y = -z0.mulA f y := fun y => by
    have := z0.z79 f (-f) y
    rw [add_neg_cancel, z0.z54] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  simp only [z126, map_add, z0.iota_mulA, hneg, map_neg, iota_iota_sq,
    z0.z25, add_zero, add_neg_cancel_right]
def iotaIotaEquiv (f : z1 R m) (i j : Fin n) : z0 R m n ≃ₗ[R] z0 R m n :=
  LinearEquiv.ofLinearMap (z32 f i j) (z32 (-f) i j)
    (LinearMap.ext fun x => z131 f i j x)
    (LinearMap.ext fun x => by simpa using z131 (-f) i j x)
private lemma z188 {p : ℕ} (hp2 : 2 ≤ p) {h : ℤ} {f : z1 R m}
    (hf : f.z14 (p - 2)) (i j : Fin n) {x : z0 R m n} (hx : z0.z6 p h x) :
    z0.z6 p h (z32 f i j x) := by
  rw [z126]
  refine hx.add ?_
  have h1 := ((hx.iota j).iota i).mulA hf
  have heq : h - ((p : ℤ) - 2) - ((p : ℤ) - 2) + 2 * ((p - 2 : ℕ) : ℤ) = h := by
    rw [Nat.cast_sub hp2]; push_cast; ring
  rwa [heq] at h1
private lemma z228 (f : z1 R m) (i j : Fin n)
    (a b : Fin n → z1 R m) (x : z0 R m n) :
    z32 f i j (z60 a b (z32 (-f) i j x)) =
      z60 a (fun k => b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) x := by
  have hnegA : ∀ (g : z1 R m) (y : z0 R m n), z0.mulA (-g) y = -z0.mulA g y :=
    fun g y => by
      have := z0.z79 g (-g) y
      rw [add_neg_cancel, z0.z54] at this
      exact eq_neg_of_add_eq_zero_right this.symm
  have hnegR : ∀ (g : z1 R m) (y : z0 R m n), z0.mulA g (-y) = -z0.mulA g y :=
    fun g y => by
      have := z0.z36 g y (-y)
      rw [add_neg_cancel, z0.z25] at this
      exact eq_neg_of_add_eq_zero_right this.symm
  have hiota_fix : ∀ k : Fin n,
      z32 f i j (z0.mulA (b k) (z0.iota k (z32 (-f) i j x))) =
        z0.mulA (b k) (z0.iota k x) := by
    intro k
    have hcomm : ∀ y : z0 R m n,
        z32 f i j (z0.mulA (b k) (z0.iota k y)) =
        z0.mulA (b k) (z0.iota k (z32 f i j y)) := by
      intro y
      simp only [z126, map_add, z0.iota_mulA, z0.z36,
        ← z0.mulA_mul, mul_comm f (b k), z130]
    rw [hcomm, z131]
  have heps_conj : ∀ k : Fin n,
      z32 f i j (z0.mulA (a k) (z0.eps k (z32 (-f) i j x))) =
        z0.mulA (a k) (z0.eps k x) +
        ((if j = k then z0.mulA (f * a k) (z0.iota i x) else 0) -
         (if i = k then z0.mulA (f * a k) (z0.iota j x) else 0)) := by
    intro k
    have hquad : z0.iota i (z0.iota j (z0.eps k (z0.iota i (z0.iota j x)))) = 0 := by
      have h1 := z0.z202 i j k (z0.iota i (z0.iota j x))
      rw [iota_iota_sq, map_zero, sub_zero] at h1
      rw [h1]
      have hi0 : z0.iota i (z0.iota i (z0.iota j x)) = 0 := z0.iota_self i _
      have hj0 : z0.iota j (z0.iota i (z0.iota j x)) = 0 := by
        rw [← z130 i j j, z0.iota_self, map_zero]
      split_ifs <;> simp [hi0, hj0]
    simp only [z126, map_add, z0.eps_mulA, z0.iota_mulA, hnegA, map_neg,
      hnegR, z0.z36, ← z0.mulA_mul, hquad, z0.z25, add_zero]
    have hcomm_eq :
        z0.mulA (a k) (z0.eps k x) +
        z0.mulA (f * a k) (z0.iota i (z0.iota j (z0.eps k x))) +
        -(z0.mulA (a k * f) (z0.eps k (z0.iota i (z0.iota j x)))) =
        z0.mulA (a k) (z0.eps k x) +
        z0.mulA (f * a k) (z0.iota i (z0.iota j (z0.eps k x)) -
          z0.eps k (z0.iota i (z0.iota j x))) := by
      rw [mul_comm (a k) f, sub_eq_add_neg, z0.z36, hnegR]; abel
    rw [hcomm_eq, z0.z202, sub_eq_add_neg, z0.z36, hnegR, ← sub_eq_add_neg]
    congr 1
    congr 1
    · split_ifs <;> simp [z0.z25]
    · split_ifs <;> simp [z0.z25]
  rw [z84, z84, map_sum]
  have hL : ∑ k : Fin n, z32 f i j (z0.mulA (a k) (z0.eps k (z32 (-f) i j x)) +
      z0.mulA (b k) (z0.iota k (z32 (-f) i j x))) =
      (∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x))) +
      (z0.mulA (f * a j) (z0.iota i x) - z0.mulA (f * a i) (z0.iota j x)) := by
    have hterm : ∀ k : Fin n,
        z32 f i j (z0.mulA (a k) (z0.eps k (z32 (-f) i j x)) +
          z0.mulA (b k) (z0.iota k (z32 (-f) i j x))) =
        (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x)) +
        ((if j = k then z0.mulA (f * a k) (z0.iota i x) else 0) -
         (if i = k then z0.mulA (f * a k) (z0.iota j x) else 0)) := by
      intro k
      rw [map_add, heps_conj k, hiota_fix k]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hR : ∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) +
      z0.mulA (b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) (z0.iota k x)) =
      (∑ k : Fin n, (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x))) +
      (z0.mulA (f * a j) (z0.iota i x) - z0.mulA (f * a i) (z0.iota j x)) := by
    have hterm : ∀ k : Fin n,
        z0.mulA (a k) (z0.eps k x) +
          z0.mulA (b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) (z0.iota k x) =
        (z0.mulA (a k) (z0.eps k x) + z0.mulA (b k) (z0.iota k x)) +
        ((if k = i then z0.mulA (f * a j) (z0.iota i x) else 0) -
         (if k = j then z0.mulA (f * a i) (z0.iota j x) else 0)) := by
      intro k
      rw [mul_sub, z0.z79, sub_eq_add_neg, z0.z79, hnegA, ← sub_eq_add_neg]
      have h1 : z0.mulA (f * if k = i then a j else 0) (z0.iota k x) =
          if k = i then z0.mulA (f * a j) (z0.iota i x) else 0 := by
        split_ifs with hki
        · subst hki; rfl
        · rw [mul_zero, z0.z54]
      have h2 : z0.mulA (f * if k = j then a i else 0) (z0.iota k x) =
          if k = j then z0.mulA (f * a i) (z0.iota j x) else 0 := by
        split_ifs with hkj
        · subst hkj; rfl
        · rw [mul_zero, z0.z54]
      rw [h1, h2]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hL, hR]
private lemma z123 {p : ℕ} (hp2 : 2 ≤ p)
    (a b : Fin n → z1 R m) (f : Fin n → Fin n → z1 R m)
    (hf : ∀ i j, (f i j).z14 (p - 2)) :
    ∀ (L : List (Fin n × Fin n)),
      ∃ (e : z0 R m n ≃ₗ[R] z0 R m n),
        (∀ h x, z0.z6 p h x → z0.z6 p h (e x)) ∧
        (∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y)) ∧
        (∀ x, e (z60 a b (e.symm x)) =
          z60 a (fun k => b k + (L.map fun q =>
            f q.1 q.2 * ((if k = q.1 then a q.2 else 0) - (if k = q.2 then a q.1 else 0))).sum) x)
  | [] => ⟨LinearEquiv.refl R _, fun _ _ hx => hx, fun _ _ hy => hy, fun x => by simp⟩
  | q :: L => by
      obtain ⟨eL, hLwt, hLinv, hLconj⟩ := z123 hp2 a b f hf L
      let eq := iotaIotaEquiv (f q.1 q.2) q.1 q.2
      refine ⟨eL.trans eq,
        fun h x hx => z188 hp2 (hf q.1 q.2) q.1 q.2 (hLwt h x hx),
        fun h y hy => hLinv h _ (z188 hp2 (hf q.1 q.2).neg q.1 q.2 hy),
        fun x => ?_⟩
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
      rw [hLconj]
      change z32 (f q.1 q.2) q.1 q.2 (z60 a _ (z32 (-f q.1 q.2) q.1 q.2 x)) = _
      rw [z228]
      have harg : (fun k => b k + (L.map fun q' =>
            f q'.1 q'.2 * ((if k = q'.1 then a q'.2 else 0) - (if k = q'.2 then a q'.1 else 0))).sum +
            f q.1 q.2 * ((if k = q.1 then a q.2 else 0) - (if k = q.2 then a q.1 else 0))) =
          (fun k => b k + ((q :: L).map fun q' =>
            f q'.1 q'.2 * ((if k = q'.1 then a q'.2 else 0) - (if k = q'.2 then a q'.1 else 0))).sum) := by
        funext k; apply z1.ext; intro S
        simp only [List.map_cons, List.sum_cons, z1.add_coeff]
        ring
      rw [harg]
end IotaIotaConj
section Kunneth
private def bSign {K : Type*} [Ring K] (b : Bool) : K :=
  if b then -1 else 1
private lemma bSign_mul_self {K : Type*} [Ring K] (b : Bool) : (bSign b : K) * bSign b = 1 := by
  cases b <;> simp [bSign]
private structure z22 (K : Type*) [Field K] (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  wt : ι → ℤ
  par : ι → Bool
  d : (ι → K) →ₗ[K] (ι → K)
  d_sq : ∀ x, d (d x) = 0
  d_shift : ∀ (h : ℤ) (b : Bool) (x : ι → K),
    (∀ i, wt i ≠ h ∨ par i ≠ b → x i = 0) →
    (∀ i, wt i ≠ h + (p : ℤ) ∨ par i ≠ !b → d x i = 0)
namespace z22
variable {K : Type*} [Field K] {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def Vanishes (C : z22 K p ι) (h : ℤ) : Prop :=
  ∀ x : ι → K,
    (∀ i, C.wt i ≠ h → x i = 0) →
    C.d x = 0 →
    ∃ y : ι → K, (∀ i, C.wt i ≠ h - (p : ℤ) → y i = 0) ∧ C.d y = x
def VSub (C : z22 K p ι) (h : ℤ) (b : Bool) : Submodule K (ι → K) where
  carrier := {x | ∀ i, C.wt i ≠ h ∨ C.par i ≠ b → x i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]
def projHB (C : z22 K p ι) (h : ℤ) (b : Bool) : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := if C.wt i = h ∧ C.par i = b then x i else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
private lemma z67 (C : z22 K p ι) (h : ℤ) (b : Bool) (x : ι → K) :
    C.projHB h b x ∈ C.VSub h b := by
  intro i hi
  change (if C.wt i = h ∧ C.par i = b then x i else 0) = 0
  have hnot : ¬(C.wt i = h ∧ C.par i = b) := by rcases hi with h1 | h2 <;> tauto
  rw [if_neg hnot]
private lemma z119 (C : z22 K p ι) {h : ℤ} {b : Bool} {x : ι → K}
    (hx : x ∈ C.VSub h b) : C.projHB h b x = x := by
  ext i
  change (if C.wt i = h ∧ C.par i = b then x i else 0) = x i
  by_cases hc : C.wt i = h ∧ C.par i = b
  · rw [if_pos hc]
  · rw [if_neg hc]
    have hor : C.wt i ≠ h ∨ C.par i ≠ b := by
      by_cases h1 : C.wt i = h
      · exact Or.inr fun h2 => hc ⟨h1, h2⟩
      · exact Or.inl h1
    exact (hx i hor).symm
private lemma z115 (C : z22 K p ι) {h h' : ℤ} {b b' : Bool}
    (hne : (h, b) ≠ (h', b')) {x : ι → K} (hx : x ∈ C.VSub h b) :
    C.projHB h' b' x = 0 := by
  ext i
  change (if C.wt i = h' ∧ C.par i = b' then x i else 0) = 0
  split_ifs with hc
  · apply hx i
    by_contra hor
    push_neg at hor
    exact hne (Prod.ext (hor.1.symm.trans hc.1) (hor.2.symm.trans hc.2))
  · rfl
lemma z142 (C : z22 K p ι) :
    ∃ (s π : (ι → K) →ₗ[K] (ι → K)),
      (∀ x, C.d (s x) + s (C.d x) = x - π x) ∧
      (∀ x, C.d (π x) = 0) ∧
      (∀ x, π (C.d x) = 0) ∧
      (∀ h b x, x ∈ C.VSub h b → π x ∈ C.VSub h b) ∧
      (∀ h b x, x ∈ C.VSub h b → s x ∈ C.VSub (h - (p : ℤ)) (!b)) ∧
      (∀ h, C.Vanishes h → ∀ b x, x ∈ C.VSub h b → π x = 0) := by
  let Z : ℤ → Bool → Submodule K (ι → K) := fun h b => C.VSub h b ⊓ LinearMap.ker C.d
  let B : ℤ → Bool → Submodule K (ι → K) := fun h b => Submodule.map C.d (C.VSub (h - (p : ℤ)) (!b))
  have hBZ : ∀ h b, B h b ≤ Z h b := by
    rintro h b _ ⟨y, hy, rfl⟩
    refine ⟨?_, C.d_sq y⟩
    have h1 := C.d_shift (h - (p : ℤ)) (!b) y hy
    have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
    have heq2 : (!(!b)) = b := Bool.not_not b
    intro i hi
    apply h1 i
    rwa [heq1, heq2]
  have hex_H : ∀ h b, ∃ H0 : Submodule K (Z h b),
      IsCompl ((B h b).comap (Z h b).subtype) H0 :=
    fun h b => Submodule.exists_isCompl _
  let H0 : ∀ h b, Submodule K (Z h b) := fun h b => Classical.choose (hex_H h b)
  have hH0 : ∀ h b, IsCompl ((B h b).comap (Z h b).subtype) (H0 h b) :=
    fun h b => Classical.choose_spec (hex_H h b)
  have hex_C : ∀ h b, ∃ C0 : Submodule K (C.VSub h b),
      IsCompl ((Z h b).comap (C.VSub h b).subtype) C0 :=
    fun h b => Submodule.exists_isCompl _
  let C0 : ∀ h b, Submodule K (C.VSub h b) := fun h b => Classical.choose (hex_C h b)
  have hC0 : ∀ h b, IsCompl ((Z h b).comap (C.VSub h b).subtype) (C0 h b) :=
    fun h b => Classical.choose_spec (hex_C h b)
  let Csub : ℤ → Bool → Submodule K (ι → K) := fun h b => Submodule.map (C.VSub h b).subtype (C0 h b)
  have hd_Csub_mem : ∀ h b (c : Csub (h - (p : ℤ)) (!b)), C.d c.1 ∈ B h b := by
    rintro h b ⟨_, ⟨u, _, rfl⟩⟩
    exact ⟨u.1, u.2, rfl⟩
  let dRes : ∀ h b, Csub (h - (p : ℤ)) (!b) →ₗ[K] B h b := fun h b =>
    { toFun := fun c => ⟨C.d c.1, hd_Csub_mem h b c⟩
      map_add' := fun x y => Subtype.ext (map_add C.d x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul C.d r x.1) }
  have hdRes_inj : ∀ h b, Function.Injective (dRes h b) := by
    intro h b ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hd0 : C.d (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
    have hsubC : x - y ∈ Csub (h - (p : ℤ)) (!b) := (Csub (h - (p : ℤ)) (!b)).sub_mem hx hy
    rcases hsubC with ⟨u, huC, hu_eq⟩
    have huZ : u ∈ (Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype :=
      ⟨u.2, by simpa [hu_eq] using hd0⟩
    have hu0 : u = 0 := by
      have hmem : u ∈ (Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype ⊓
          C0 (h - (p : ℤ)) (!b) := ⟨huZ, huC⟩
      rw [(hC0 (h - (p : ℤ)) (!b)).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hxy0 : x - y = 0 := by rw [← hu_eq, hu0]; rfl
    exact Subtype.ext (sub_eq_zero.mp hxy0)
  have hdRes_surj : ∀ h b, Function.Surjective (dRes h b) := by
    intro h b ⟨z, ⟨y, hyV, hy_eq⟩⟩
    let yv : C.VSub (h - (p : ℤ)) (!b) := ⟨y, hyV⟩
    let yZ := ((Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype).projection
      (C0 (h - (p : ℤ)) (!b)) (hC0 (h - (p : ℤ)) (!b)) yv
    let yC := (C0 (h - (p : ℤ)) (!b)).projection
      ((Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype)
      (hC0 (h - (p : ℤ)) (!b)).symm yv
    have hsum : yZ + yC = yv :=
      Submodule.projection_add_projection_eq_self (hC0 (h - (p : ℤ)) (!b)) yv
    have hyZ_ker : C.d yZ.1 = 0 := by
      have hmem := Submodule.projection_apply_mem (hC0 (h - (p : ℤ)) (!b)) yv
      exact hmem.2
    have hyC_mem : yC.1 ∈ Csub (h - (p : ℤ)) (!b) :=
      ⟨yC, Submodule.projection_apply_mem (hC0 (h - (p : ℤ)) (!b)).symm yv, rfl⟩
    refine ⟨⟨yC.1, hyC_mem⟩, Subtype.ext ?_⟩
    have hy_split : yZ.1 + yC.1 = y := congrArg Subtype.val hsum
    have := congrArg C.d hy_split
    rw [map_add, hyZ_ker, zero_add] at this
    exact this.trans hy_eq
  let dEquiv : ∀ h b, Csub (h - (p : ℤ)) (!b) ≃ₗ[K] B h b :=
    fun h b => LinearEquiv.ofBijective (dRes h b) ⟨hdRes_inj h b, hdRes_surj h b⟩
  let pV : ∀ h b, (ι → K) →ₗ[K] C.VSub h b := fun h b =>
    { toFun := fun x => ⟨C.projHB h b x, C.z67 h b x⟩
      map_add' := fun x y => Subtype.ext (map_add (C.projHB h b) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (C.projHB h b) r x) }
  let toZ : ∀ h b, ((Z h b).comap (C.VSub h b).subtype) →ₗ[K] Z h b := fun h b =>
    { toFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toB : ∀ h b, ((B h b).comap (Z h b).subtype) →ₗ[K] B h b := fun h b =>
    { toFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projZ : ∀ h b, C.VSub h b →ₗ[K] Z h b := fun h b =>
    (toZ h b) ∘ₗ ((Z h b).comap (C.VSub h b).subtype).projectionOnto (C0 h b) (hC0 h b)
  let projH_val : ∀ h b, Z h b →ₗ[K] (ι → K) := fun h b =>
    (Z h b).subtype ∘ₗ (H0 h b).subtype ∘ₗ
      (H0 h b).projectionOnto ((B h b).comap (Z h b).subtype) (hH0 h b).symm
  let projB_val : ∀ h b, Z h b →ₗ[K] B h b := fun h b =>
    (toB h b) ∘ₗ ((B h b).comap (Z h b).subtype).projectionOnto (H0 h b) (hH0 h b)
  let π_hb : ∀ h b, (ι → K) →ₗ[K] (ι → K) := fun h b =>
    (projH_val h b) ∘ₗ (projZ h b) ∘ₗ (pV h b)
  let s_hb : ∀ h b, (ι → K) →ₗ[K] (ι → K) := fun h b =>
    (Csub (h - (p : ℤ)) (!b)).subtype ∘ₗ (dEquiv h b).symm.toLinearMap ∘ₗ
      (projB_val h b) ∘ₗ (projZ h b) ∘ₗ (pV h b)
  let Shb : Finset (ℤ × Bool) := Finset.univ.image (fun i : ι => (C.wt i, C.par i))
  let π : (ι → K) →ₗ[K] (ι → K) := ∑ hb ∈ Shb, π_hb hb.1 hb.2
  let s : (ι → K) →ₗ[K] (ι → K) := ∑ hb ∈ Shb, s_hb hb.1 hb.2
  have hπ_hb_mem : ∀ h b x, π_hb h b x ∈ C.VSub h b := fun h b x =>
    ((H0 h b).projectionOnto _ (hH0 h b).symm (projZ h b (pV h b x))).1.2.1
  have hπ_hb_ker : ∀ h b x, C.d (π_hb h b x) = 0 := fun h b x =>
    ((H0 h b).projectionOnto _ (hH0 h b).symm (projZ h b (pV h b x))).1.2.2
  have hs_hb_Csub : ∀ h b x, s_hb h b x ∈ Csub (h - (p : ℤ)) (!b) :=
    fun h b x => ((dEquiv h b).symm (projB_val h b (projZ h b (pV h b x)))).2
  have hs_hb_VSub : ∀ h b x, s_hb h b x ∈ C.VSub (h - (p : ℤ)) (!b) := fun h b x => by
    rcases hs_hb_Csub h b x with ⟨u, _, hu⟩
    exact hu ▸ u.2
  have hπ_hb_zero_of_ne : ∀ {h h' : ℤ} {b b' : Bool} (hne : (h, b) ≠ (h', b'))
      {x : ι → K}, x ∈ C.VSub h b → π_hb h' b' x = 0 := by
    intro h h' b b' hne x hx
    have hp0 : pV h' b' x = 0 := Subtype.ext (C.z115 hne hx)
    simp [π_hb, hp0]
  have hs_hb_zero_of_ne : ∀ {h h' : ℤ} {b b' : Bool} (hne : (h, b) ≠ (h', b'))
      {x : ι → K}, x ∈ C.VSub h b → s_hb h' b' x = 0 := by
    intro h h' b b' hne x hx
    have hp0 : pV h' b' x = 0 := Subtype.ext (C.z115 hne hx)
    change (((dEquiv h' b').symm (projB_val h' b' (projZ h' b' (pV h' b' x))) : Csub (h' - (p : ℤ)) (!b')) : ι → K) = 0
    rw [hp0, map_zero, map_zero, LinearEquiv.map_zero, Submodule.coe_zero]
  have hmem_Shb : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → x ≠ 0 → (h, b) ∈ Shb := by
    intro h b x hx hxne
    have hex : ∃ i : ι, x i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hxne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hwt : C.wt i = h := by
      by_contra hne; exact hi (hx i (Or.inl hne))
    have hpar : C.par i = b := by
      by_contra hne; exact hi (hx i (Or.inr hne))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext hwt hpar⟩
  have hπ_apply_V : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → π x = π_hb h b x := by
    intro h b x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmem := hmem_Shb hx hx0
      rw [LinearMap.sum_apply, Finset.sum_eq_single (h, b)]
      · intro hb _ hne; exact hπ_hb_zero_of_ne hne.symm hx
      · intro hnot; exact absurd hmem hnot
  have hs_apply_V : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → s x = s_hb h b x := by
    intro h b x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmem := hmem_Shb hx hx0
      rw [LinearMap.sum_apply, Finset.sum_eq_single (h, b)]
      · intro hb _ hne; exact hs_hb_zero_of_ne hne.symm hx
      · intro hnot; exact absurd hmem hnot
  have hsum_proj : ∀ x : ι → K, ∑ hb ∈ Shb, C.projHB hb.1 hb.2 x = x := by
    intro x
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C.wt i, C.par i)]
    · change (if C.wt i = C.wt i ∧ C.par i = C.par i then x i else 0) = x i
      simp
    · intro hb _ hne
      change (if C.wt i = hb.1 ∧ C.par i = hb.2 then x i else 0) = 0
      have hnot : ¬(C.wt i = hb.1 ∧ C.par i = hb.2) := fun hc =>
        hne (Prod.ext hc.1.symm hc.2.symm)
      rw [if_neg hnot]
    · intro hnot
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  have hhom_V : ∀ h b (x : ι → K), x ∈ C.VSub h b → C.d (s x) + s (C.d x) = x - π x := by
    intro h b x hx
    rw [hs_apply_V hx, hπ_apply_V hx]
    let xv : C.VSub h b := ⟨x, hx⟩
    have hpx : pV h b x = xv := Subtype.ext (C.z119 hx)
    let xZ := projZ h b xv
    let xC_sub := (C0 h b).projectionOnto ((Z h b).comap (C.VSub h b).subtype) (hC0 h b).symm xv
    have hsplit1 : xZ.1 + xC_sub.1.1 = x := by
      have h1 := Submodule.projection_add_projection_eq_self (hC0 h b) xv
      exact congrArg Subtype.val h1
    let xB := projB_val h b xZ
    let xH := projH_val h b xZ
    have hsplit2 : xB.1 + xH = xZ.1 := by
      have h2 := Submodule.projection_add_projection_eq_self (hH0 h b) xZ
      exact congrArg Subtype.val h2
    have hπ_eq : π_hb h b x = xH := by simp [π_hb, hpx, xZ, xH]
    have hds_eq : C.d (s_hb h b x) = xB.1 := by
      have h1 : dRes h b ((dEquiv h b).symm xB) = xB := (dEquiv h b).apply_symm_apply xB
      have h2 := congrArg Subtype.val h1
      simpa [s_hb, hpx, xZ, xB, dRes] using h2
    have hsd_eq : s (C.d x) = xC_sub.1.1 := by
      have hdx_V : C.d x ∈ C.VSub (h + (p : ℤ)) (!b) := C.d_shift h b x hx
      rw [hs_apply_V hdx_V]
      have hdx_eq : C.d x = C.d xC_sub.1.1 := by
        rw [← hsplit1, map_add, xZ.2.2, zero_add]
      have hdx_B : C.d x ∈ B (h + (p : ℤ)) (!b) := by
        refine ⟨x, ?_, rfl⟩
        have heq1 : h + (p : ℤ) - (p : ℤ) = h := add_sub_cancel_right h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        rw [heq1, heq2]; exact hx
      have hdx_Z : C.d x ∈ Z (h + (p : ℤ)) (!b) := hBZ (h + (p : ℤ)) (!b) hdx_B
      let y := s_hb (h + (p : ℤ)) (!b) (C.d x)
      have hy_Csub : y ∈ Csub h b := by
        have h1 := hs_hb_Csub (h + (p : ℤ)) (!b) (C.d x)
        have heq1 : h + (p : ℤ) - (p : ℤ) = h := add_sub_cancel_right h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        rw [heq1, heq2] at h1; exact h1
      have hdy_eq : C.d y = C.d x := by
        have hp_dx : pV (h + (p : ℤ)) (!b) (C.d x) = ⟨C.d x, hdx_V⟩ :=
          Subtype.ext (C.z119 hdx_V)
        have hz_dx : projZ (h + (p : ℤ)) (!b) ⟨C.d x, hdx_V⟩ = ⟨C.d x, hdx_Z⟩ := by
          apply Subtype.ext
          change ((((Z (h + (p : ℤ)) (!b)).comap (C.VSub (h + (p : ℤ)) (!b)).subtype).projectionOnto
            (C0 (h + (p : ℤ)) (!b)) (hC0 (h + (p : ℤ)) (!b)) ⟨C.d x, hdx_V⟩).1 : ι → K) = C.d x
          rw [Submodule.projectionOnto_apply_of_mem_left (hC0 (h + (p : ℤ)) (!b)) hdx_Z]
        have hb_dx : projB_val (h + (p : ℤ)) (!b) ⟨C.d x, hdx_Z⟩ = ⟨C.d x, hdx_B⟩ := by
          apply Subtype.ext
          change ((((B (h + (p : ℤ)) (!b)).comap (Z (h + (p : ℤ)) (!b)).subtype).projectionOnto
            (H0 (h + (p : ℤ)) (!b)) (hH0 (h + (p : ℤ)) (!b)) ⟨C.d x, hdx_Z⟩).1 : ι → K) = C.d x
          rw [Submodule.projectionOnto_apply_of_mem_left (hH0 (h + (p : ℤ)) (!b)) hdx_B]
        have h1 : dRes (h + (p : ℤ)) (!b) ((dEquiv (h + (p : ℤ)) (!b)).symm ⟨C.d x, hdx_B⟩) =
            ⟨C.d x, hdx_B⟩ := (dEquiv (h + (p : ℤ)) (!b)).apply_symm_apply _
        have h2 := congrArg Subtype.val h1
        simpa [y, s_hb, hp_dx, hz_dx, hb_dx, dRes] using h2
      have hdiff_C : y - xC_sub.1.1 ∈ Csub h b :=
        (Csub h b).sub_mem hy_Csub ⟨xC_sub.1, xC_sub.2, rfl⟩
      have hdiff_ker : C.d (y - xC_sub.1.1) = 0 := by
        rw [map_sub, hdy_eq, hdx_eq, sub_self]
      rcases hdiff_C with ⟨u, huC, hu_eq⟩
      have huZ : u ∈ (Z h b).comap (C.VSub h b).subtype := ⟨u.2, by simpa [hu_eq] using hdiff_ker⟩
      have hu0 : u = 0 := by
        have hmem : u ∈ (Z h b).comap (C.VSub h b).subtype ⊓ C0 h b := ⟨huZ, huC⟩
        rw [(hC0 h b).inf_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      have h0 : y - xC_sub.1.1 = 0 := by rw [← hu_eq, hu0]; rfl
      exact sub_eq_zero.mp h0
    rw [hπ_eq, hds_eq, hsd_eq, ← hsplit1, ← hsplit2]
    abel
  refine ⟨s, π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    conv_lhs => rw [← hsum_proj x]
    conv_rhs => rw [← hsum_proj x]
    simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun hb _ => hhom_V hb.1 hb.2 _ (C.z67 hb.1 hb.2 x)
  · intro x
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun hb _ => hπ_hb_ker hb.1 hb.2 x
  · intro x
    conv_lhs => rw [← hsum_proj x]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun hb _ => ?_
    have hV := C.z67 hb.1 hb.2 x
    have hdxV := C.d_shift hb.1 hb.2 _ hV
    rw [hπ_apply_V hdxV]
    have hdxB : C.d (C.projHB hb.1 hb.2 x) ∈ B (hb.1 + (p : ℤ)) (!hb.2) := by
      refine ⟨C.projHB hb.1 hb.2 x, ?_, rfl⟩
      have heq1 : hb.1 + (p : ℤ) - (p : ℤ) = hb.1 := add_sub_cancel_right hb.1 (p : ℤ)
      have heq2 : (!(!hb.2)) = hb.2 := Bool.not_not hb.2
      rw [heq1, heq2]; exact hV
    have hdxZ : C.d (C.projHB hb.1 hb.2 x) ∈ Z (hb.1 + (p : ℤ)) (!hb.2) := hBZ _ _ hdxB
    have hp_dx : pV (hb.1 + (p : ℤ)) (!hb.2) (C.d (C.projHB hb.1 hb.2 x)) = ⟨_, hdxV⟩ :=
      Subtype.ext (C.z119 hdxV)
    have hz_dx : projZ (hb.1 + (p : ℤ)) (!hb.2) ⟨_, hdxV⟩ = ⟨_, hdxZ⟩ := by
      apply Subtype.ext
      change ((((Z _ _).comap (C.VSub _ _).subtype).projectionOnto (C0 _ _) (hC0 _ _) ⟨_, hdxV⟩).1 : ι → K) = _
      rw [Submodule.projectionOnto_apply_of_mem_left (hC0 _ _) hdxZ]
    have hh_dx : (H0 (hb.1 + (p : ℤ)) (!hb.2)).projectionOnto
        ((B (hb.1 + (p : ℤ)) (!hb.2)).comap (Z (hb.1 + (p : ℤ)) (!hb.2)).subtype)
        (hH0 (hb.1 + (p : ℤ)) (!hb.2)).symm ⟨_, hdxZ⟩ = 0 :=
      Submodule.projectionOnto_apply_of_mem_right (hH0 _ _).symm hdxB
    simp [π_hb, projH_val, hp_dx, hz_dx, hh_dx]
  · intro h b x hx
    rw [hπ_apply_V hx]
    exact hπ_hb_mem h b x
  · intro h b x hx
    rw [hs_apply_V hx]
    exact hs_hb_VSub h b x
  · intro h hvan b x hx
    rw [hπ_apply_V hx]
    have hBZ_eq : (B h b).comap (Z h b).subtype = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_wt : ∀ i, C.wt i ≠ h → z.1 i = 0 := fun i hi => z.2.1 i (Or.inl hi)
      obtain ⟨y, hy_wt, hy_eq⟩ := hvan z.1 hz_wt z.2.2
      let y1 := C.projHB (h - (p : ℤ)) (!b) y
      let y2 := C.projHB (h - (p : ℤ)) b y
      have hy_sum : y = y1 + y2 := by
        ext i
        change y i = (if C.wt i = h - (p : ℤ) ∧ C.par i = !b then y i else 0) +
          (if C.wt i = h - (p : ℤ) ∧ C.par i = b then y i else 0)
        by_cases hwi : C.wt i = h - (p : ℤ)
        · cases hpi : C.par i <;> cases b <;> simp [hwi]
        · simp [hwi, hy_wt i hwi]
      have hdy1_V : C.d y1 ∈ C.VSub h b := by
        have h1 := C.d_shift (h - (p : ℤ)) (!b) y1 (C.z67 _ _ y)
        have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        intro i hi; apply h1 i; rwa [heq1, heq2]
      have hdy2_V : C.d y2 ∈ C.VSub h (!b) := by
        have h1 := C.d_shift (h - (p : ℤ)) b y2 (C.z67 _ _ y)
        have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
        intro i hi; apply h1 i; rwa [heq1]
      have hdy1_eq : C.d y1 = z.1 := by
        have h1 : C.d y1 + C.d y2 = z.1 := by rw [← map_add, ← hy_sum, hy_eq]
        have h2 := congrArg (C.projHB h b) h1
        have hne : (h, !b) ≠ (h, b) := by
          intro heq
          have hb := congrArg Prod.snd heq
          cases b <;> simp at hb
        rw [map_add, C.z119 hdy1_V, C.z115 hne hdy2_V,
            C.z119 z.2.1, add_zero] at h2
        exact h2
      exact ⟨y1, C.z67 _ _ y, hdy1_eq⟩
    have hH_bot : H0 h b = ⊥ := by
      have hinf := (hH0 h b).inf_eq_bot
      rw [hBZ_eq, top_inf_eq] at hinf
      exact hinf
    let u : Z h b := ((H0 h b).projectionOnto ((B h b).comap (Z h b).subtype) (hH0 h b).symm
        (projZ h b (pV h b x))).1
    have hu_mem : u ∈ H0 h b := Subtype.prop _
    rw [hH_bot, Submodule.mem_bot] at hu_mem
    change (u : ι → K) = 0
    rw [hu_mem]; rfl
end z22
section TensorComp
private def mapLeft {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (f : (ι₁ → K) →ₗ[K] (ι₁ → K)) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := f (fun i => x (i, q.2)) q.1
  map_add' x y := by ext ⟨i, j⟩; exact congrFun (map_add f _ _) i
  map_smul' r x := by ext ⟨i, j⟩; exact congrFun (map_smul f r _) i
private def mapRight {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (g : (ι₂ → K) →ₗ[K] (ι₂ → K)) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := g (fun j => x (q.1, j)) q.2
  map_add' x y := by ext ⟨i, j⟩; exact congrFun (map_add g _ _) j
  map_smul' r x := by ext ⟨i, j⟩; exact congrFun (map_smul g r _) j
private def signLeft {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := (bSign (par₁ q.1) : K) * x q
  map_add' x y := by ext ⟨i, j⟩; simp [mul_add]
  map_smul' r x := by ext ⟨i, j⟩; simp [mul_left_comm]
private lemma mapLeft_comp {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (f₁ f₂ : (ι₁ → K) →ₗ[K] (ι₁ → K)) (x : ι₁ × ι₂ → K) :
    mapLeft f₁ (mapLeft f₂ x) = mapLeft (f₁ ∘ₗ f₂) x := rfl
private lemma z290 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (g₁ g₂ : (ι₂ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ × ι₂ → K) :
    mapRight g₁ (mapRight g₂ x) = mapRight (g₁ ∘ₗ g₂) x := rfl
private lemma z82 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂]
    (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (g : (ι₂ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ × ι₂ → K) :
    mapLeft f (mapRight g x) = mapRight g (mapLeft f x) := by
  have hg : ∀ (y : ι₂ → K) (j : ι₂),
      g y j = ∑ j' : ι₂, y j' * g (fun k => if k = j' then 1 else 0) j := by
    intro y j
    have hy : y = ∑ j' : ι₂, y j' • (fun k : ι₂ => if k = j' then (1 : K) else 0) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_lhs => rw [hy]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => by simp
  ext ⟨i, j⟩
  change f (fun i' => g (fun j' => x (i', j')) j) i = g (fun j' => f (fun i' => x (i', j')) i) j
  rw [hg (fun j' => f (fun i' => x (i', j')) i) j]
  have hfun : (fun i' => g (fun j' => x (i', j')) j) =
      ∑ j' : ι₂, g (fun k => if k = j' then 1 else 0) j • (fun i' => x (i', j')) := by
    ext i'
    rw [hg (fun j' => x (i', j')) j, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => by simp [mul_comm]
  rw [hfun, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j' _ => by simp [mul_comm]
private lemma z274 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) (x : ι₁ × ι₂ → K) :
    signLeft par₁ (signLeft par₁ x) = x := by
  ext ⟨i, j⟩
  change (bSign (par₁ i) : K) * ((bSign (par₁ i) : K) * x (i, j)) = x (i, j)
  rw [← mul_assoc, bSign_mul_self, one_mul]
private lemma z103 {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) (g : (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x : ι₁ × ι₂ → K) :
    signLeft par₁ (mapRight g x) = mapRight g (signLeft par₁ x) := by
  ext ⟨i, j⟩
  change (bSign (par₁ i) : K) * g (fun j' => x (i, j')) j =
    g (fun j' => (bSign (par₁ i) : K) * x (i, j')) j
  have h1 : (fun j' => (bSign (par₁ i) : K) * x (i, j')) = (bSign (par₁ i) : K) • (fun j' => x (i, j')) := rfl
  rw [h1, map_smul]; rfl
private lemma z86 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ b (y : ι₁ → K), (∀ i, C₁.par i ≠ b → y i = 0) → (∀ i, C₁.par i ≠ !b → f y i = 0))
    (x : ι₁ × ι₂ → K) :
    signLeft C₁.par (mapLeft f x) = -mapLeft f (signLeft C₁.par x) := by
  ext ⟨i, j⟩
  let y : ι₁ → K := fun i' => x (i', j)
  let yf : ι₁ → K := fun i' => if C₁.par i' = false then y i' else 0
  let yt : ι₁ → K := fun i' => if C₁.par i' = true then y i' else 0
  have hy_split : y = yf + yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, h]
  have hsy : (fun i' => (bSign (C₁.par i') : K) * y i') = yf - yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, bSign, h]
  have hff : ∀ i', C₁.par i' ≠ false → yf i' = 0 := fun i' hi => by simp [yf, hi]
  have hft : ∀ i', C₁.par i' ≠ true → yt i' = 0 := fun i' hi => by simp [yt, hi]
  have hfyf : ∀ i', C₁.par i' ≠ true → f yf i' = 0 := fun i' hi => hf false yf hff i' hi
  have hfyt : ∀ i', C₁.par i' ≠ false → f yt i' = 0 := fun i' hi => hf true yt hft i' hi
  change (bSign (C₁.par i) : K) * f y i = -f (fun i' => (bSign (C₁.par i') : K) * y i') i
  rw [hsy, hy_split, map_add, map_sub]
  cases hi : C₁.par i with
  | false =>
      have h0 : f yf i = 0 := hfyf i (by simp [hi])
      simp [bSign, h0]
  | true =>
      have h0 : f yt i = 0 := hfyt i (by simp [hi])
      simp [bSign, h0]
private lemma z248 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ b (y : ι₁ → K), (∀ i, C₁.par i ≠ b → y i = 0) → (∀ i, C₁.par i ≠ b → f y i = 0))
    (x : ι₁ × ι₂ → K) :
    signLeft C₁.par (mapLeft f x) = mapLeft f (signLeft C₁.par x) := by
  ext ⟨i, j⟩
  let y : ι₁ → K := fun i' => x (i', j)
  let yf : ι₁ → K := fun i' => if C₁.par i' = false then y i' else 0
  let yt : ι₁ → K := fun i' => if C₁.par i' = true then y i' else 0
  have hy_split : y = yf + yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, h]
  have hsy : (fun i' => (bSign (C₁.par i') : K) * y i') = yf - yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, bSign, h]
  have hff : ∀ i', C₁.par i' ≠ false → yf i' = 0 := fun i' hi => by simp [yf, hi]
  have hft : ∀ i', C₁.par i' ≠ true → yt i' = 0 := fun i' hi => by simp [yt, hi]
  have hfyf : ∀ i', C₁.par i' ≠ false → f yf i' = 0 := fun i' hi => hf false yf hff i' hi
  have hfyt : ∀ i', C₁.par i' ≠ true → f yt i' = 0 := fun i' hi => hf true yt hft i' hi
  change (bSign (C₁.par i) : K) * f y i = f (fun i' => (bSign (C₁.par i') : K) * y i') i
  rw [hsy, hy_split, map_add, map_sub]
  cases hi : C₁.par i with
  | false =>
      have h0 : f yt i = 0 := hfyt i (by simp [hi])
      simp [bSign, h0]
  | true =>
      have h0 : f yf i = 0 := hfyf i (by simp [hi])
      simp [bSign, h0]
private lemma z132 {K : Type*} [Field K] {p : ℕ}
    {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ h b y, y ∈ C₁.VSub h b → f y ∈ C₁.VSub (h + (p : ℤ)) (!b) ∨ f y ∈ C₁.VSub (h - (p : ℤ)) (!b))
    (b : Bool) (y : ι₁ → K) (hy : ∀ i, C₁.par i ≠ b → y i = 0) :
    ∀ i, C₁.par i ≠ !b → f y i = 0 := by
  let S : Finset ℤ := Finset.univ.image C₁.wt
  have hdecomp : y = ∑ h ∈ S, C₁.projHB h b y := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C₁.wt i)]
    · change y i = if C₁.wt i = C₁.wt i ∧ C₁.par i = b then y i else 0
      by_cases hp : C₁.par i = b
      · simp [hp]
      · simp [hp, hy i hp]
    · intro h _ hne
      change (if C₁.wt i = h ∧ C₁.par i = b then y i else 0) = 0
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  intro i hi
  rw [hdecomp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun h _ => ?_
  rcases hf h b (C₁.projHB h b y) (C₁.z67 h b y) with h1 | h2
  · exact h1 i (Or.inr hi)
  · exact h2 i (Or.inr hi)
private lemma z281 {K : Type*} [Field K] {p : ℕ}
    {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ h b y, y ∈ C₁.VSub h b → f y ∈ C₁.VSub h b)
    (b : Bool) (y : ι₁ → K) (hy : ∀ i, C₁.par i ≠ b → y i = 0) :
    ∀ i, C₁.par i ≠ b → f y i = 0 := by
  let S : Finset ℤ := Finset.univ.image C₁.wt
  have hdecomp : y = ∑ h ∈ S, C₁.projHB h b y := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C₁.wt i)]
    · change y i = if C₁.wt i = C₁.wt i ∧ C₁.par i = b then y i else 0
      by_cases hp : C₁.par i = b
      · simp [hp]
      · simp [hp, hy i hp]
    · intro h _ hne
      change (if C₁.wt i = h ∧ C₁.par i = b then y i else 0) = 0
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  intro i hi
  rw [hdecomp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun h _ => ?_
  exact hf h b (C₁.projHB h b y) (C₁.z67 h b y) i (Or.inr hi)
private def z135 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : z22 K p ι₁) (C₂ : z22 K p ι₂) :
    z22 K p (ι₁ × ι₂) where
  wt q := C₁.wt q.1 + C₂.wt q.2
  par q := xor (C₁.par q.1) (C₂.par q.2)
  d := mapLeft C₁.d + signLeft C₁.par ∘ₗ mapRight C₂.d
  d_sq x := by
    have hd1_par := z132 C₁ C₁.d (fun h b y hy => Or.inl (C₁.d_shift h b y hy))
    have hanti := z86 (ι₂ := ι₂) C₁ C₁.d hd1_par
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have h1 : mapLeft C₁.d (mapLeft C₁.d x) = 0 := by
      ext ⟨i, j⟩; exact congrFun (C₁.d_sq (fun i' => x (i', j))) i
    have h2 : signLeft C₁.par (mapRight C₂.d (signLeft C₁.par (mapRight C₂.d x))) = 0 := by
      rw [← z103, z274]
      ext ⟨i, j⟩; exact congrFun (C₂.d_sq (fun j' => x (i, j'))) j
    rw [h1, h2, zero_add, add_zero, ← z82, hanti (mapRight C₂.d x), neg_add_cancel]
  d_shift h b x hx := by
    intro ⟨i, j⟩ hij
    dsimp only at hij
    change mapLeft C₁.d x (i, j) + (bSign (C₁.par i) : K) * mapRight C₂.d x (i, j) = 0
    have h1 : mapLeft C₁.d x (i, j) = 0 := by
      change C₁.d (fun i' => x (i', j)) i = 0
      have hsupp : ∀ i', C₁.wt i' ≠ h - C₂.wt j ∨ C₁.par i' ≠ xor b (C₂.par j) → x (i', j) = 0 := by
        intro i' hi'
        apply hx (i', j)
        dsimp only
        rcases hi' with hw | hp
        · left; omega
        · right; intro hpar; apply hp
          rw [← hpar]; cases C₁.par i' <;> cases C₂.par j <;> rfl
      apply C₁.d_shift (h - C₂.wt j) (xor b (C₂.par j)) _ hsupp i
      rcases hij with hw | hp
      · left; omega
      · right; intro hpar; apply hp
        rw [hpar]; cases b <;> cases C₂.par j <;> rfl
    have h2 : mapRight C₂.d x (i, j) = 0 := by
      change C₂.d (fun j' => x (i, j')) j = 0
      have hsupp : ∀ j', C₂.wt j' ≠ h - C₁.wt i ∨ C₂.par j' ≠ xor (C₁.par i) b → x (i, j') = 0 := by
        intro j' hj'
        apply hx (i, j')
        dsimp only
        rcases hj' with hw | hp
        · left; omega
        · right; intro hpar; apply hp
          rw [← hpar]; cases C₁.par i <;> cases C₂.par j' <;> rfl
      apply C₂.d_shift (h - C₁.wt i) (xor (C₁.par i) b) _ hsupp j
      rcases hij with hw | hp
      · left; omega
      · right; intro hpar; apply hp
        rw [hpar]; cases C₁.par i <;> cases b <;> rfl
    rw [h1, h2, mul_zero, add_zero]
private lemma z183 {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : z22 K p ι₁) (C₂ : z22 K p ι₂)
    (b₁ b₂ : ℤ)
    (h₁ : ∀ h < b₁, C₁.Vanishes h)
    (h₂ : ∀ h < b₂, C₂.Vanishes h) :
    ∀ h < b₁ + b₂, (z135 C₁ C₂).Vanishes h := by
  obtain ⟨s₁, π₁, hhom₁, hdπ₁, hπd₁, hπ₁V, hs₁V, hπ₁van⟩ := C₁.z142
  obtain ⟨s₂, π₂, hhom₂, hdπ₂, hπd₂, hπ₂V, hs₂V, hπ₂van⟩ := C₂.z142
  have hd1_par := z132 C₁ C₁.d (fun h b y hy => Or.inl (C₁.d_shift h b y hy))
  have hs1_par := z132 C₁ s₁ (fun h b y hy => Or.inr (hs₁V h b y hy))
  have hπ1_par := z281 C₁ π₁ hπ₁V
  let sT : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) :=
    mapLeft s₁ + signLeft C₁.par ∘ₗ mapLeft π₁ ∘ₗ mapRight s₂
  let πT : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) :=
    mapLeft π₁ ∘ₗ mapRight π₂
  have hhomT : ∀ x : ι₁ × ι₂ → K,
      (z135 C₁ C₂).d (sT x) + sT ((z135 C₁ C₂).d x) = x - πT x := by
    intro x
    simp only [z135, sT, πT, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have t1 : mapLeft C₁.d (signLeft C₁.par (mapLeft π₁ (mapRight s₂ x))) = 0 := by
      have hanti := z86 (ι₂ := ι₂) C₁ C₁.d hd1_par (mapLeft π₁ (mapRight s₂ x))
      have h0 : mapLeft C₁.d (mapLeft π₁ (mapRight s₂ x)) = 0 := by
        ext ⟨i, j⟩
        exact congrFun (hdπ₁ (fun i' => mapRight s₂ x (i', j))) i
      rw [h0, map_zero] at hanti
      exact neg_eq_zero.mp hanti.symm
    have t2 : signLeft C₁.par (mapRight C₂.d (mapLeft s₁ x)) +
        mapLeft s₁ (signLeft C₁.par (mapRight C₂.d x)) = 0 := by
      rw [← z82, z86 (ι₂ := ι₂) C₁ s₁ hs1_par, neg_add_cancel]
    have t3 : signLeft C₁.par (mapLeft π₁ (mapRight s₂ (mapLeft C₁.d x))) = 0 := by
      rw [← z82, mapLeft_comp]
      have h0 : mapLeft (π₁ ∘ₗ C₁.d) (mapRight s₂ x) = 0 := by
        ext ⟨i, j⟩
        exact congrFun (hπd₁ (fun i' => mapRight s₂ x (i', j))) i
      rw [h0, map_zero]
    have t4 : signLeft C₁.par (mapRight C₂.d (signLeft C₁.par (mapLeft π₁ (mapRight s₂ x)))) =
        mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) := by
      rw [← z103, z274, ← z82, z290]
    have t5 : signLeft C₁.par (mapLeft π₁ (mapRight s₂ (signLeft C₁.par (mapRight C₂.d x)))) =
        mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x) := by
      rw [← z103, ← z248 (ι₂ := ι₂) C₁ π₁ hπ1_par, z274, z290]
    have hD1 : mapLeft C₁.d (mapLeft s₁ x) + mapLeft s₁ (mapLeft C₁.d x) = x - mapLeft π₁ x := by
      ext ⟨i, j⟩; exact congrFun (hhom₁ (fun i' => x (i', j))) i
    have hD2 : mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) + mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x) =
        mapLeft π₁ x - mapLeft π₁ (mapRight π₂ x) := by
      rw [← map_add, ← map_sub]
      congr 1
      ext ⟨i, j⟩; exact congrFun (hhom₂ (fun j' => x (i, j'))) j
    rw [t1, t3, t4, t5, add_zero, zero_add]
    calc _ = (mapLeft C₁.d (mapLeft s₁ x) + mapLeft s₁ (mapLeft C₁.d x)) +
             (signLeft C₁.par (mapRight C₂.d (mapLeft s₁ x)) +
               mapLeft s₁ (signLeft C₁.par (mapRight C₂.d x))) +
             (mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) + mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x)) := by abel
         _ = (x - mapLeft π₁ x) + 0 + (mapLeft π₁ x - mapLeft π₁ (mapRight π₂ x)) := by
               rw [hD1, t2, hD2]
         _ = x - mapLeft π₁ (mapRight π₂ x) := by abel
  have hwt_pres : ∀ (C : z22 K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K)) (δ : ℤ),
      (∀ h b y, y ∈ C.VSub h b → f y ∈ C.VSub (h + δ) b ∨ f y ∈ C.VSub (h + δ) (!b)) →
      ∀ h (y : ι₁ → K), (∀ i, C.wt i ≠ h → y i = 0) → (∀ i, C.wt i ≠ h + δ → f y i = 0) := by
    intro C f δ hf h y hy i hi
    have hdecomp : y = C.projHB h false y + C.projHB h true y := by
      ext i'
      by_cases hwi : C.wt i' = h
      · cases hpi : C.par i' <;> simp [z22.projHB, hwi, hpi]
      · simp [z22.projHB, hwi, hy i' hwi]
    rw [hdecomp, map_add, Pi.add_apply]
    have h0 : ∀ b : Bool, f (C.projHB h b y) i = 0 := fun b => by
      rcases hf h b _ (C.z67 h b y) with h1 | h2
      · exact h1 i (Or.inl hi)
      · exact h2 i (Or.inl hi)
    rw [h0 false, h0 true, add_zero]
  have hwt_pres₂ : ∀ (f : (ι₂ → K) →ₗ[K] (ι₂ → K)) (δ : ℤ),
      (∀ h b y, y ∈ C₂.VSub h b → f y ∈ C₂.VSub (h + δ) b ∨ f y ∈ C₂.VSub (h + δ) (!b)) →
      ∀ h (y : ι₂ → K), (∀ j, C₂.wt j ≠ h → y j = 0) → (∀ j, C₂.wt j ≠ h + δ → f y j = 0) := by
    intro f δ hf h y hy j hj
    have hdecomp : y = C₂.projHB h false y + C₂.projHB h true y := by
      ext j'
      by_cases hwj : C₂.wt j' = h
      · cases hpj : C₂.par j' <;> simp [z22.projHB, hwj, hpj]
      · simp [z22.projHB, hwj, hy j' hwj]
    rw [hdecomp, map_add, Pi.add_apply]
    have h0 : ∀ b : Bool, f (C₂.projHB h b y) j = 0 := fun b => by
      rcases hf h b _ (C₂.z67 h b y) with h1 | h2
      · exact h1 j (Or.inl hj)
      · exact h2 j (Or.inl hj)
    rw [h0 false, h0 true, add_zero]
  have hπ₁_zero_wt : ∀ h < b₁, ∀ y : ι₁ → K, (∀ i, C₁.wt i ≠ h → y i = 0) → π₁ y = 0 := by
    intro h hlt y hy
    have hdecomp : y = C₁.projHB h false y + C₁.projHB h true y := by
      ext i'
      by_cases hwi : C₁.wt i' = h
      · cases hpi : C₁.par i' <;> simp [z22.projHB, hwi, hpi]
      · simp [z22.projHB, hwi, hy i' hwi]
    rw [hdecomp, map_add, hπ₁van h (h₁ h hlt) false _ (C₁.z67 _ _ _),
        hπ₁van h (h₁ h hlt) true _ (C₁.z67 _ _ _), add_zero]
  have hπ₂_zero_wt : ∀ h < b₂, ∀ y : ι₂ → K, (∀ j, C₂.wt j ≠ h → y j = 0) → π₂ y = 0 := by
    intro h hlt y hy
    have hdecomp : y = C₂.projHB h false y + C₂.projHB h true y := by
      ext j'
      by_cases hwj : C₂.wt j' = h
      · cases hpj : C₂.par j' <;> simp [z22.projHB, hwj, hpj]
      · simp [z22.projHB, hwj, hy j' hwj]
    rw [hdecomp, map_add, hπ₂van h (h₂ h hlt) false _ (C₂.z67 _ _ _),
        hπ₂van h (h₂ h hlt) true _ (C₂.z67 _ _ _), add_zero]
  intro h hh x hx_wt hx_cyc
  have hx_wt' : ∀ i' j', C₁.wt i' + C₂.wt j' ≠ h → x (i', j') = 0 :=
    fun i' j' hne => hx_wt (i', j') hne
  have hπT0 : πT x = 0 := by
    ext ⟨i, j⟩
    change π₁ (fun i' => π₂ (fun j' => x (i', j')) j) i = 0
    by_cases hsum : C₁.wt i + C₂.wt j = h
    · by_cases hlt2 : C₂.wt j < b₂
      · have hzero : (fun i' : ι₁ => π₂ (fun j' => x (i', j')) j) = 0 := by
          ext i'
          let y : ι₂ → K := fun j' => x (i', j')
          by_cases heq : h - C₁.wt i' = C₂.wt j
          · have h0 := hπ₂_zero_wt (C₂.wt j) hlt2 y (fun j' hj' => hx_wt' i' j' (by omega))
            exact congrFun h0 j
          · exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
              (h - C₁.wt i') y (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
        rw [hzero, map_zero]; rfl
      · have hlt1 : C₁.wt i < b₁ := by omega
        have hsupp : ∀ i', C₁.wt i' ≠ C₁.wt i → π₂ (fun j' => x (i', j')) j = 0 := by
          intro i' hi'
          exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
            (h - C₁.wt i') (fun j' => x (i', j')) (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
        exact congrFun (hπ₁_zero_wt (C₁.wt i) hlt1 _ hsupp) i
    · have hsupp : ∀ i', C₁.wt i' ≠ h - C₂.wt j → π₂ (fun j' => x (i', j')) j = 0 := by
        intro i' hi'
        exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
          (h - C₁.wt i') (fun j' => x (i', j')) (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
      exact hwt_pres C₁ π₁ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₁V h' b' u hu))
        (h - C₂.wt j) _ hsupp i (by omega)
  refine ⟨sT x, ?_, ?_⟩
  · intro ⟨i, j⟩ hij
    change C₁.wt i + C₂.wt j ≠ h - (p : ℤ) at hij
    change s₁ (fun i' => x (i', j)) i +
      (bSign (C₁.par i) : K) * π₁ (fun i' => s₂ (fun j' => x (i', j')) j) i = 0
    have h1 : s₁ (fun i' => x (i', j)) i = 0 := by
      refine hwt_pres C₁ s₁ (-(p : ℤ))
        (fun h' b' u hu => Or.inr (by simpa [sub_eq_add_neg] using hs₁V h' b' u hu))
        (h - C₂.wt j) _ (fun i' hi' => hx_wt' i' j (by omega)) i (by omega)
    have h2 : π₁ (fun i' => s₂ (fun j' => x (i', j')) j) i = 0 := by
      have hsupp : ∀ i', C₁.wt i' ≠ h - (p : ℤ) - C₂.wt j → s₂ (fun j' => x (i', j')) j = 0 := by
        intro i' hi'
        refine hwt_pres₂ s₂ (-(p : ℤ))
          (fun h' b' u hu => Or.inr (by simpa [sub_eq_add_neg] using hs₂V h' b' u hu))
          (h - C₁.wt i') _ (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
      exact hwt_pres C₁ π₁ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₁V h' b' u hu))
        (h - (p : ℤ) - C₂.wt j) _ hsupp i (by omega)
    rw [h1, h2, mul_zero, add_zero]
  · have h := hhomT x
    rw [hx_cyc, map_zero, add_zero, hπT0, sub_zero] at h
    exact h
end TensorComp
end Kunneth
section FiberProof
variable {L' : Type*} [Field L']
def filDeg (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) : ℤ :=
  2 * ((M ∩ S).card : ℤ) + ((p : ℤ) - 2) * (if i₀ ∈ I then 1 else 0) +
    (p : ℤ) * ((I.erase i₀).card : ℤ)
def filProj (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f : ℤ) :
    z0 L' m n →ₗ[L'] z0 L' m n where
  toFun x q := if filDeg p S i₀ q.1 q.2 = f then x q else 0
  map_add' x y := by ext ⟨M, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨M, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
private lemma z63 (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f : ℤ)
    (x : z0 L' m n) (M : Finset (Fin m)) (I : Finset (Fin n)) :
    filProj (L' := L') p S i₀ f x (M, I) = if filDeg p S i₀ M I = f then x (M, I) else 0 := rfl
private lemma z235 {p m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f h : ℤ)
    {x : z0 L' m n} (hx : z0.z6 p h x) :
    z0.z6 p h (filProj (L' := L') p S i₀ f x) := fun M I hne => by
  simp [z63, hx M I hne]
private lemma filDeg_nonneg {p m n : ℕ} (hp2 : 2 < p) (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) :
    0 ≤ filDeg p S i₀ M I := by
  unfold filDeg
  have hterm : (0 : ℤ) ≤ (p : ℤ) * ((I.erase i₀).card : ℤ) :=
    mul_nonneg (by omega) (Nat.cast_nonneg _)
  split_ifs <;> omega
private lemma filDeg_le {p m n : ℕ} (hp2 : 2 < p) (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) :
    filDeg p S i₀ M I ≤ 2 * (m : ℤ) + (p : ℤ) * (n : ℤ) := by
  unfold filDeg
  have hM : (M ∩ S).card ≤ m := (Finset.card_le_univ _).trans (by simp)
  have hI : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  split_ifs with hi
  · have herase : (I.erase i₀).card + 1 = I.card := Finset.card_erase_add_one hi
    have h1 : ((p : ℤ) - 2) * 1 + (p : ℤ) * ((I.erase i₀).card : ℤ) ≤ (p : ℤ) * (I.card : ℤ) := by
      have : ((I.erase i₀).card : ℤ) + 1 = (I.card : ℤ) := by exact_mod_cast herase
      nlinarith
    have h2 : (p : ℤ) * (I.card : ℤ) ≤ (p : ℤ) * (n : ℤ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by omega)
    omega
  · have herase : (I.erase i₀).card = I.card := by rw [Finset.erase_eq_of_notMem hi]
    have h2 : (p : ℤ) * ((I.erase i₀).card : ℤ) ≤ (p : ℤ) * (n : ℤ) := by
      rw [herase]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by omega)
    omega
private def z127 {p m n : ℕ} [CharP L' p] (hp : p.Prime)
    (u : Fin n → Fin m → L') (τ : Fin n → L') :
    z22 L' p (Finset (Fin m) × Finset (Fin n)) where
  wt q := z0.z18 p q.1 q.2
  par q := decide (q.2.card % 2 = 1)
  d := z0.z2 p u τ
  d_sq := z0.z83 hp u τ
  d_shift h b x hx := by
    intro ⟨M, I⟩ hMI
    dsimp only at hMI
    rw [z0.z21, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z0.z35]
    have hterm1 : ∑ J ∈ M.powerset, (z1.z3 (u k)).coeff J *
        z0.eps k x (M \ J, I) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      by_cases hJ1 : J.card = 1
      · rw [z0.eps_apply]
        by_cases hk : k ∈ I
        · rw [if_pos hk]
          have hsub := Finset.mem_powerset.mp hJ
          have hcardM := Finset.card_sdiff_add_card_eq_card hsub
          have hcardI := Finset.card_erase_add_one hk
          have h0 : x (M \ J, I.erase k) = 0 := by
            apply hx (M \ J, I.erase k)
            dsimp only
            rcases hMI with hw | hpar
            · left
              unfold z0.z18 at hw ⊢
              have hcM : ((M \ J).card : ℤ) + 1 = (M.card : ℤ) := by omega
              have hcI : ((I.erase k).card : ℤ) + 1 = (I.card : ℤ) := by omega
              intro heq; apply hw; nlinarith
            · right
              intro heq
              apply hpar
              cases b <;> simp at heq ⊢ <;> omega
          rw [h0, mul_zero, mul_zero]
        · rw [if_neg hk, mul_zero]
      · rw [z1.z7 (u k) hJ1, zero_mul]
    have hterm2 : ∑ J ∈ M.powerset, ((z1.z3 (u k)) ^ (p - 1)).coeff J *
        z0.iota k x (M \ J, I) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      rw [z1.z42]
      split_ifs with hJp
      · rw [z0.z52]
        by_cases hk : k ∉ I
        · rw [if_pos hk]
          have hsub := Finset.mem_powerset.mp hJ
          have hcardM := Finset.card_sdiff_add_card_eq_card hsub
          have hcardI := Finset.card_insert_of_notMem hk
          have hp1 := hp.one_le
          have h0 : x (M \ J, insert k I) = 0 := by
            apply hx (M \ J, insert k I)
            dsimp only
            rcases hMI with hw | hpar
            · left
              unfold z0.z18 at hw ⊢
              have hcM : ((M \ J).card : ℤ) + ((p : ℤ) - 1) = (M.card : ℤ) := by omega
              have hcI : ((insert k I).card : ℤ) = (I.card : ℤ) + 1 := by omega
              intro heq; apply hw; nlinarith
            · right
              intro heq
              apply hpar
              cases b <;> simp at heq ⊢ <;> omega
          rw [h0, mul_zero, mul_zero]
        · rw [if_neg hk, mul_zero]
      · rw [zero_mul]
    rw [hterm1, hterm2, mul_zero, add_zero]
private def z193 (p d : ℕ) : z22 L' p (Finset (Fin d)) where
  wt I := ((p : ℤ) - 2) * (I.card : ℤ)
  par I := decide (I.card % 2 = 1)
  d := 0
  d_sq _ := rfl
  d_shift _ _ _ _ _ _ := rfl
private lemma z182 {p d : ℕ} (hp2 : 2 < p) :
    ∀ h < (0 : ℤ), (z193 (L' := L') p d).Vanishes h := by
  intro h hh x hx _
  refine ⟨0, fun _ _ => rfl, ?_⟩
  ext I
  symm
  apply hx I
  change ((p : ℤ) - 2) * (I.card : ℤ) ≠ h
  have : 0 ≤ ((p : ℤ) - 2) * (I.card : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
  omega
private lemma z263 {m n d : ℕ} (v : Fin n → Fin m → L')
    {P : MvPolynomial (Fin n) L'} (hP : P.IsHomogeneous d) :
    (MvPolynomial.aeval (fun k => z1.z3 (v k)) P).z14 d := by
  rw [P.as_sum, map_sum]
  intro T hT
  rw [z1.sum_coeff]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs_deg : s.degree = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs) (hP.coeff_eq_zero hne)
  have hmon : (MvPolynomial.aeval (fun k => z1.z3 (v k))
      (MvPolynomial.monomial s (P.coeff s))).z14 s.degree := by
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
    apply z1.z14.smul
    rw [Finsupp.prod, Finsupp.degree]
    have hprod : ∀ (t : Finset (Fin n)),
        (∏ k ∈ t, (z1.z3 (v k)) ^ s k).z14 (∑ k ∈ t, s k) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using z1.z14.one
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have h1 : ((z1.z3 (v a)) ^ s a).z14 (s a) := by
            simpa [mul_one] using (z1.z14.z3 (v a)).pow (s a)
          exact h1.mul ih
    exact hprod s.support
  rw [hs_deg] at hmon
  exact hmon T hT
private lemma z230 {V : Type*} [AddCommGroup V] [Module L' V]
    [Module.Finite L' V] {r : ℕ} (hr : Module.finrank L' V = r)
    (v0 : V) (hv0 : v0 ≠ 0) :
    ∃ (hr_pos : 1 ≤ r) (w : Fin r → V),
      w ⟨0, by omega⟩ = v0 ∧ LinearIndependent L' w := by
  let V0 : Submodule L' V := Submodule.span L' ({v0} : Set V)
  have hV0_dim : Module.finrank L' V0 = 1 := finrank_span_singleton hv0
  have hr_pos : 1 ≤ r := by
    have hle : Module.finrank L' V0 ≤ Module.finrank L' V := Submodule.finrank_le V0
    omega
  obtain ⟨V1, hcompl⟩ := Submodule.exists_isCompl V0
  have hV1_dim : Module.finrank L' V1 = r - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hV0_dim, hr] at hsum
    omega
  let b0 := Module.Basis.ofVectorSpace L' V1
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex L' V1) := Module.Finite.finite_basis b0
  let : Fintype (Module.Basis.ofVectorSpaceIndex L' V1) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex L' V1) = r - 1 := by
    rw [← Module.finrank_eq_card_basis b0, hV1_dim]
  let bV1 : Module.Basis (Fin (r - 1)) L' V1 := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let w : Fin r → V := fun k =>
    if hk : (k : ℕ) = 0 then v0 else (bV1 ⟨(k : ℕ) - 1, by omega⟩ : V)
  refine ⟨hr_pos, w, by simp [w], ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : ∑ k : Fin r, c k • w k =
      c ⟨0, by omega⟩ • v0 +
      ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r))]
    refine congrArg₂ (· + ·) (by simp [w]) ?_
    symm
    refine Finset.sum_nbij
      (fun j : Fin (r - 1) => (⟨(j : ℕ) + 1, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
    · intro j _; simp [Fin.ext_iff]
    · intro a _ b _ hab
      ext; have := congrArg Fin.val hab; dsimp at this; omega
    · intro k hk
      have hne : (k : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      exact ⟨⟨(k : ℕ) - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _
      have hne : (j : ℕ) + 1 ≠ 0 := by omega
      simp only [w, dif_neg hne]
      have hjeq : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin (r - 1)) = j := Fin.ext rfl
      rw [hjeq]
  rw [hsplit] at hc
  have hmem0 : c ⟨0, by omega⟩ • v0 ∈ V0 :=
    Submodule.smul_mem V0 _ (Submodule.subset_span (Set.mem_singleton v0))
  have hmem1 : ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V) ∈ V1 :=
    Submodule.sum_mem V1 fun j _ => Submodule.smul_mem V1 _ (bV1 j).2
  have hneg : c ⟨0, by omega⟩ • v0 =
      -(∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V)) :=
    eq_neg_of_add_eq_zero_left hc
  have hboth : c ⟨0, by omega⟩ • v0 ∈ V0 ⊓ V1 := ⟨hmem0, hneg ▸ V1.neg_mem hmem1⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hboth
  have hc0 : c ⟨0, by omega⟩ = 0 := (smul_eq_zero.mp hboth).resolve_right hv0
  have hsum0 : ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • bV1 j = 0 := by
    apply Subtype.ext
    rw [hboth, zero_add] at hc
    simpa using hc
  have hcj : ∀ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ = 0 :=
    Fintype.linearIndependent_iff.mp bV1.linearIndependent _ hsum0
  intro k
  by_cases hk : (k : ℕ) = 0
  · have : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [this]; exact hc0
  · have : k = ⟨((k : ℕ) - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this]; exact hcj ⟨(k : ℕ) - 1, by omega⟩
private lemma z269 {m n m' r : ℕ}
    (u : Fin n → Fin m → L')
    (hli : LinearIndependent L' u)
    (β : Fin n → L')
    (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin n, β i * u i a))
    (hr : r = Module.finrank L' (z16 (z11 (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → L')
    (hu'_li : LinearIndependent L' u')
    (hu'_span : z11 (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → L') →ₗ[L'] (Fin m' → L'))
        (z11 (Matrix.of u))) :
    ∃ (hr_pos : 1 ≤ r) (hr_le : r ≤ n) (v : Fin n → Fin m → L')
      (P Q : Matrix (Fin n) (Fin n) L'),
      v ⟨0, by omega⟩ = (fun a => ∑ i : Fin n, β i * u i a) ∧
      (∀ k : Fin n, (k : ℕ) < r → ∀ a, a ∉ S → v k a = 0) ∧
      (∀ k : Fin (n - r), ∀ j : Fin m', v ⟨r + (k : ℕ), by omega⟩ (eI j).1 = u' k j) ∧
      (∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j) ∧
      (∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j) ∧
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ j : Fin n, P ⟨0, by omega⟩ j = β j) := by
  let U : Submodule L' (Fin m → L') := z11 (Matrix.of u)
  let W : Submodule L' (Fin m → L') := z16 U S
  let projI : (Fin m → L') →ₗ[L'] (Fin m' → L') :=
    { toFun := fun f j => f (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Lvec : Fin m → L' := fun a => ∑ i : Fin n, β i * u i a
  have hLvec_sum : Lvec = ∑ i : Fin n, β i • u i := by
    ext a; simp [Lvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLvec_ne : Lvec ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ := hβ
    exact hi₀ (Fintype.linearIndependent_iff.mp hli β (hLvec_sum.symm.trans h0) i₀)
  have hLvec_U : Lvec ∈ U := by
    rw [hLvec_sum]
    exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U (β i) (Submodule.subset_span ⟨i, rfl⟩)
  have hLvec_W : Lvec ∈ W := by
    refine ⟨hLvec_U, fun a ha => ?_⟩
    rw [hS] at ha
    by_contra hne
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
  have hU_dim : Module.finrank L' U = n := by
    change Module.finrank L' (Submodule.span L' (Set.range u)) = n
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hW_dim : Module.finrank L' W = r := hr.symm
  have hr_le : r ≤ n := by
    have hle : Module.finrank L' W ≤ Module.finrank L' U := Submodule.finrank_mono (z118 U S)
    omega
  obtain ⟨hr_pos, wSub, hwSub_0, hwSub_li⟩ :=
    z230 (L' := L') hW_dim (⟨Lvec, hLvec_W⟩ : W)
      (fun h => hLvec_ne (congrArg Subtype.val h))
  let w : Fin r → Fin m → L' := fun k => (wSub k).1
  have hw_0 : w ⟨0, by omega⟩ = Lvec := congrArg Subtype.val hwSub_0
  have hw_W : ∀ k : Fin r, w k ∈ W := fun k => (wSub k).2
  have hw_li : LinearIndependent L' w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hwSub_li c ?_
    apply Subtype.ext
    simpa [w] using hc
  have hz_ex : ∀ k : Fin (n - r), ∃ y ∈ U, projI y = u' k := by
    intro k
    have hmem : u' k ∈ z11 (Matrix.of u') := Submodule.subset_span ⟨k, rfl⟩
    rw [hu'_span, Submodule.mem_map] at hmem
    exact hmem
  let z : Fin (n - r) → Fin m → L' := fun k => Classical.choose (hz_ex k)
  have hz_U : ∀ k : Fin (n - r), z k ∈ U := fun k => (Classical.choose_spec (hz_ex k)).1
  have hz_proj : ∀ k : Fin (n - r), projI (z k) = u' k := fun k => (Classical.choose_spec (hz_ex k)).2
  let v : Fin n → Fin m → L' := fun k =>
    if hk : (k : ℕ) < r then w ⟨k, hk⟩ else z ⟨(k : ℕ) - r, by omega⟩
  have hv_0 : v ⟨0, by omega⟩ = Lvec := by
    have hlt : (0 : ℕ) < r := by omega
    simp only [v, dif_pos hlt]
    exact hw_0
  have hv_U : ∀ k : Fin n, v k ∈ U := by
    intro k; dsimp only [v]; split_ifs
    · exact (hw_W _).1
    · exact hz_U _
  have hv_W : ∀ k : Fin n, (k : ℕ) < r → v k ∈ W := fun k hk => by
    simp only [v, dif_pos hk]; exact hw_W ⟨k, hk⟩
  have hv_proj : ∀ k : Fin (n - r), projI (v ⟨r + (k : ℕ), by omega⟩) = u' k := by
    intro k
    have hnot : ¬(r + (k : ℕ) < r) := by omega
    simp only [v, dif_neg hnot]
    have hfin : (⟨r + (k : ℕ) - r, by omega⟩ : Fin (n - r)) = k := Fin.ext (by dsimp; omega)
    rw [hfin, hz_proj k]
  have hv_li : LinearIndependent L' v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hproj : projI (∑ k : Fin n, c k • v k) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hproj
    have hproj_u' : ∑ k : Fin (n - r), c ⟨r + (k : ℕ), by omega⟩ • u' k = 0 := by
      have hsplit : ∑ k : Fin n, projI (c k • v k) =
          ∑ k : Fin (n - r), c ⟨r + (k : ℕ), by omega⟩ • u' k := by
        have hlt0 : ∀ k : Fin n, (k : ℕ) < r → projI (c k • v k) = 0 := fun k hk => by
          rw [map_smul]
          have h0 : projI (v k) = 0 := by
            ext j; exact (hv_W k hk).2 (eI j).1 (eI j).2
          rw [h0, smul_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
        rw [Finset.sum_eq_zero (fun k hk => hlt0 k (Finset.mem_filter.mp hk).2), zero_add]
        symm
        refine Finset.sum_nbij
          (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ hab
          ext; have := congrArg Fin.val hab; dsimp at this; omega
        · intro k hk
          have hge := (Finset.mem_filter.mp hk).2
          exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro j _
          rw [map_smul, hv_proj j]
      rwa [hsplit] at hproj
    have hc_hi : ∀ j : Fin (n - r), c ⟨r + (j : ℕ), by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hu'_li _ hproj_u'
    have hc_ge : ∀ k : Fin n, ¬((k : ℕ) < r) → c k = 0 := fun k hk => by
      have hkeq : k = ⟨r + ((k : ℕ) - r), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hkeq]; exact hc_hi ⟨(k : ℕ) - r, by omega⟩
    have hw_sum : ∑ j : Fin r, c ⟨(j : ℕ), by omega⟩ • w j = 0 := by
      rw [← hc]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
      have hhi0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬((k : ℕ) < r)), c k • v k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hc_ge k (Finset.mem_filter.mp hk).2, zero_smul]
      rw [hhi0, add_zero]
      refine Finset.sum_nbij'
        (fun k => if hk : (k : ℕ) < r then ⟨k, hk⟩ else ⟨0, by omega⟩)
        (fun j => ⟨(j : ℕ), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro j _; simp [j.2]
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        rw [dif_pos hlt]
      · intro j _
        have hlt : (j : ℕ) < r := j.2
        rw [dif_pos hlt]
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        rw [dif_pos hlt]
        simp only [v, dif_pos hlt]
    have hc_lo : ∀ j : Fin r, c ⟨(j : ℕ), by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hw_li _ hw_sum
    intro k
    by_cases hk : (k : ℕ) < r
    · exact hc_lo ⟨k, hk⟩
    · exact hc_ge k hk
  have hU_eq_span_v : U = Submodule.span L' (Set.range v) := by
    have hle : Submodule.span L' (Set.range v) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hv_U k
    have hdim : Module.finrank L' (Submodule.span L' (Set.range v)) = Module.finrank L' U := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin, hU_dim]
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm
  have hP_ex : ∀ i : Fin n, ∃ row : Fin n → L', v i = ∑ j : Fin n, row j • u j := by
    intro i
    have hmem : v i ∈ Submodule.span L' (Set.range u) := hv_U i
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  have hQ_ex : ∀ i : Fin n, ∃ row : Fin n → L', u i = ∑ j : Fin n, row j • v j := by
    intro i
    have hmem : u i ∈ Submodule.span L' (Set.range v) := by
      rw [← hU_eq_span_v]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  let P : Matrix (Fin n) (Fin n) L' := Matrix.of fun i j => Classical.choose (hP_ex i) j
  let Q : Matrix (Fin n) (Fin n) L' := Matrix.of fun i j => Classical.choose (hQ_ex i) j
  have hv_eq_Pu : ∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j :=
    fun i => Classical.choose_spec (hP_ex i)
  have hu_eq_Qv : ∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j :=
    fun i => Classical.choose_spec (hQ_ex i)
  have hPQ : P * Q = 1 := by
    ext i k
    have hv1 : ∑ l : Fin n, (P * Q) i l • v l = ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • v l := by
      have hL : ∑ l : Fin n, (P * Q) i l • v l = v i := by
        rw [hv_eq_Pu i]
        simp_rw [hu_eq_Qv, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • v l = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ l : Fin n, ((P * Q) i l - (1 : Matrix (Fin n) (Fin n) L') i l) • v l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hv1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_li _ h0 k)
  have hQP : Q * P = 1 := by
    ext i k
    have hu1 : ∑ l : Fin n, (Q * P) i l • u l = ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • u l := by
      have hL : ∑ l : Fin n, (Q * P) i l • u l = u i := by
        rw [hu_eq_Qv i]
        simp_rw [hv_eq_Pu, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • u l = u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ l : Fin n, ((Q * P) i l - (1 : Matrix (Fin n) (Fin n) L') i l) • u l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hu1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 k)
  have hP0_eq_β : ∀ j : Fin n, P ⟨0, by omega⟩ j = β j := by
    have h1 : ∑ j : Fin n, P ⟨0, by omega⟩ j • u j = ∑ j : Fin n, β j • u j := by
      rw [← hv_eq_Pu ⟨0, by omega⟩, hv_0, hLvec_sum]
    have h0 : ∑ j : Fin n, (P ⟨0, by omega⟩ j - β j) • u j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
    exact fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 j)
  exact ⟨hr_pos, hr_le, v, P, Q, hv_0, fun k hk => (hv_W k hk).2,
    fun k j => congrFun (hv_proj k) j, hv_eq_Pu, hu_eq_Qv, hPQ, hQP, hP0_eq_β⟩
private lemma z261 {p m n : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u v : Fin n → Fin m → L') (β : Fin n → L') (i₀ : Fin n)
    (P Q : Matrix (Fin n) (Fin n) L')
    (hv_eq_Pu : ∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j)
    (hu_eq_Qv : ∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP0_eq_β : ∀ j : Fin n, P i₀ j = β j) :
    ∃ Ψ : z0 L' m n ≃ₗ[L'] z0 L' m n,
      (∀ h x, z0.z6 p h x → z0.z6 p h (Ψ x)) ∧
      (∀ h y, z0.z6 p h y → z0.z6 p h (Ψ.symm y)) ∧
      (∀ x, Ψ (z0.z2 p u (fun i => (β i) ^ p) x) =
        z60 (fun k => z1.z3 (v k))
                (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) (Ψ x)) := by
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_left_inv hQP
  have hβQ : ∀ k : Fin n, ∑ j : Fin n, β j * Q j k = if k = i₀ then 1 else 0 := by
    intro k
    have h1 := congrFun (congrFun hPQ i₀) k
    simp only [Matrix.mul_apply, Matrix.one_apply, hP0_eq_β] at h1
    rw [h1]
    by_cases hk : k = i₀
    · simp [hk]
    · simp [hk, Ne.symm hk]
  obtain ⟨e1, he1_wt, he1_inv, he1_conj⟩ := z221 (m := m) (p := p) P hPdet
  let evalV : MvPolynomial (Fin n) L' →ₐ[L'] z1 L' m :=
    MvPolynomial.aeval (fun k => z1.z3 (v k))
  let U_poly : Fin n → MvPolynomial (Fin n) L' :=
    fun j => ∑ k : Fin n, MvPolynomial.C (Q j k) * MvPolynomial.X k
  let B_poly : Fin n → MvPolynomial (Fin n) L' :=
    fun k => ∑ j : Fin n, MvPolynomial.C (Q j k * (β j) ^ p) * (U_poly j) ^ (p - 1)
  have hevalV_U : ∀ j : Fin n, evalV (U_poly j) = z1.z3 (u j) := by
    intro j
    simp only [U_poly, map_sum, map_mul, evalV, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      ← Algebra.smul_def, ← z1.linForm_smul, ← z1.linForm_sum, ← hu_eq_Qv j]
  have hlinForm_v : ∀ k : Fin n,
      ∑ j : Fin n, P k j • z1.z3 (u j) = z1.z3 (v k) := by
    intro k
    simp only [← z1.linForm_smul, ← z1.linForm_sum, ← hv_eq_Pu k]
  have hevalV_B : ∀ k : Fin n,
      evalV (B_poly k) = ∑ j : Fin n, P⁻¹ j k • ((β j) ^ p • (z1.z3 (u j)) ^ (p - 1)) := by
    intro k
    rw [hPinv]
    simp only [B_poly, map_sum, map_mul, map_pow, hevalV_U]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [evalV]
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← map_pow, ← map_mul, ← Algebra.smul_def, mul_smul]
  have hU_hom : ∀ j : Fin n, (U_poly j).IsHomogeneous 1 := fun j =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun k _ =>
      MvPolynomial.isHomogeneous_C_mul_X (Q j k) k
  have hB_hom : ∀ k : Fin n, (B_poly k).IsHomogeneous (p - 1) := fun k =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ (p - 1) fun j _ => by
      have h1 := (hU_hom j).pow (p - 1)
      rw [one_mul] at h1
      exact h1.C_mul _
  have : CharP (MvPolynomial (Fin n) L') p :=
    ⟨fun x => by
      rw [← CharP.cast_eq_zero_iff L' p x, ← map_natCast MvPolynomial.C x]
      exact ⟨fun h => MvPolynomial.C_injective (Fin n) L' (h.trans (map_zero MvPolynomial.C).symm),
             fun h => by rw [h, map_zero]⟩⟩
  have : ExpChar (MvPolynomial (Fin n) L') p := ExpChar.prime hp
  have hXB_eq : ∑ k : Fin n, MvPolynomial.X k * B_poly k = (MvPolynomial.X i₀) ^ p := by
    have h1 : ∑ k : Fin n, MvPolynomial.X k * B_poly k =
        ∑ j : Fin n, (MvPolynomial.C (β j) * U_poly j) ^ p := by
      simp_rw [B_poly, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstep : ∑ k : Fin n, MvPolynomial.X k * (MvPolynomial.C (Q j k * (β j) ^ p) * U_poly j ^ (p - 1)) =
          (∑ k : Fin n, MvPolynomial.C (Q j k) * MvPolynomial.X k) *
            (MvPolynomial.C ((β j) ^ p) * U_poly j ^ (p - 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]; ring
      rw [hstep]
      change U_poly j * (MvPolynomial.C ((β j) ^ p) * U_poly j ^ (p - 1)) = _
      rw [mul_pow, ← map_pow, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [h1, ← sum_pow_char]
    refine congrArg (· ^ p) ?_
    simp_rw [U_poly, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin n,
        ∑ j : Fin n, MvPolynomial.C (β j) * (MvPolynomial.C (Q j k) * MvPolynomial.X k) =
          if k = i₀ then MvPolynomial.X i₀ else 0 := by
      intro k
      have h2 : ∑ j : Fin n, MvPolynomial.C (β j) * (MvPolynomial.C (Q j k) * MvPolynomial.X k) =
          MvPolynomial.C (∑ j : Fin n, β j * Q j k) * MvPolynomial.X k := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      rw [h2, hβQ k]
      split_ifs with hk
      · subst hk; simp
      · simp
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let C_poly : Fin n → MvPolynomial (Fin n) L' := fun k =>
    B_poly k - if k = i₀ then (MvPolynomial.X i₀) ^ (p - 1) else 0
  have hC_hom : ∀ k : Fin n, (C_poly k).IsHomogeneous ((p - 2) + 1) := by
    intro k
    have hp_eq : p - 2 + 1 = p - 1 := by omega
    rw [hp_eq]
    refine (hB_hom k).sub ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_X_pow i₀ (p - 1)
    · exact MvPolynomial.isHomogeneous_zero _ _ (p - 1)
  have hC_rel : ∑ k : Fin n, MvPolynomial.X k * C_poly k = 0 := by
    simp only [C_poly, mul_sub, Finset.sum_sub_distrib, hXB_eq]
    have h2 : ∑ k : Fin n, MvPolynomial.X k *
        (if k = i₀ then (MvPolynomial.X i₀) ^ (p - 1) else (0 : MvPolynomial (Fin n) L')) =
        (MvPolynomial.X i₀) ^ p := by
      rw [Finset.sum_eq_single i₀]
      · simp [← pow_succ', Nat.sub_add_cancel hp.one_le]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [h2, sub_self]
  obtain ⟨F_poly, hF_hom, hF_eq⟩ := z194 n (p - 2) C_poly hC_hom hC_rel
  let fSq : Fin n → Fin n → z1 L' m := fun i j => -evalV (F_poly i j)
  have hfSq_hom : ∀ i j, (fSq i j).z14 (p - 2) := fun i j =>
    (z263 v (hF_hom i j)).neg
  let allPairs : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
  obtain ⟨e2, he2_wt, he2_inv, he2_conj⟩ :=
    z123 (by omega : 2 ≤ p)
      (fun k => z1.z3 (v k))
      (fun k => evalV (B_poly k))
      fSq hfSq_hom allPairs
  let Ψ : z0 L' m n ≃ₗ[L'] z0 L' m n := e1.trans e2
  refine ⟨Ψ, fun h x hx => he2_wt h _ (he1_wt h x hx),
    fun h y hy => he1_inv h _ (he2_inv h y hy), fun x => ?_⟩
  have hconj_symm : ∀ y, Ψ (z0.z2 p u (fun i => (β i) ^ p) (Ψ.symm y)) =
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y := by
    intro y
    rw [z255]
    simp only [Ψ, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    rw [he1_conj]
    have ha_eq : (fun k => ∑ j : Fin n, P k j • z1.z3 (u j)) =
        fun k => z1.z3 (v k) := funext hlinForm_v
    have hb_eq : (fun k => ∑ j : Fin n, P⁻¹ j k • ((β j) ^ p • (z1.z3 (u j)) ^ (p - 1))) =
        fun k => evalV (B_poly k) := funext (fun k => (hevalV_B k).symm)
    rw [ha_eq, hb_eq, he2_conj]
    have hb_final : (fun k => evalV (B_poly k) + (allPairs.map fun q : Fin n × Fin n =>
          fSq q.1 q.2 * ((if k = q.1 then z1.z3 (v q.2) else 0) -
                         (if k = q.2 then z1.z3 (v q.1) else 0))).sum) =
        fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0 := by
      funext k; apply z1.ext; intro T
      have hlist_sum : (allPairs.map fun q : Fin n × Fin n =>
          fSq q.1 q.2 * ((if k = q.1 then z1.z3 (v q.2) else 0) -
                         (if k = q.2 then z1.z3 (v q.1) else 0))).sum =
          -evalV (C_poly k) := by
        have hnd : allPairs.Nodup := Finset.nodup_toList _
        rw [← List.sum_toFinset _ hnd]
        have hfin : allPairs.toFinset = Finset.univ := by
          ext x; simp [allPairs]
        rw [hfin, Fintype.sum_prod_type, hF_eq k, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [fSq]
        rw [map_mul, map_sub, neg_mul]
        congr 1; congr 1; congr 1
        · split_ifs <;> simp [evalV]
        · split_ifs <;> simp [evalV]
      rw [hlist_sum]
      have hdiff : evalV (B_poly k) + -evalV (C_poly k) =
          if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0 := by
        dsimp only [C_poly]
        rw [map_sub]
        split_ifs with hk
        · subst hk; simp [evalV]
        · simp
      rw [hdiff]
    rw [hb_final]
  have := hconj_symm (Ψ x)
  rwa [Ψ.symm_apply_apply] at this
private def z154 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M : Finset (Fin m)) : Finset (Fin S.card) × Finset (Fin m') :=
  (Finset.univ.filter (fun j : Fin S.card => (eS j).1 ∈ M),
   Finset.univ.filter (fun j : Fin m' => (eI j).1 ∈ M))
private def z69 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (pM : Finset (Fin S.card) × Finset (Fin m')) : Finset (Fin m) :=
  pM.1.image (fun j => (eS j).1) ∪ pM.2.image (fun j => (eI j).1)
private lemma fiberSplitM_joinM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (pM : Finset (Fin S.card) × Finset (Fin m')) :
    z154 eS eI (z69 eS eI pM) = pM := by
  rcases pM with ⟨M1, M2⟩
  refine Prod.ext ?_ ?_
  · ext j
    simp only [z154, z69, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨j', hj', heq⟩ | ⟨j', _, heq⟩)
      · have : j' = j := eS.injective (Subtype.ext heq)
        rwa [← this]
      · exact absurd (heq ▸ (eS j).2) (eI j').2
    · intro hj; exact Or.inl ⟨j, hj, rfl⟩
  · ext j
    simp only [z154, z69, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨j', _, heq⟩ | ⟨j', hj', heq⟩)
      · exact absurd (heq ▸ (eS j').2) (eI j).2
      · have : j' = j := eI.injective (Subtype.ext heq)
        rwa [← this]
    · intro hj; exact Or.inr ⟨j, hj, rfl⟩
private lemma fiberJoinM_splitM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M : Finset (Fin m)) :
    z69 eS eI (z154 eS eI M) = M := by
  ext a
  simp only [z69, z154, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
  · intro ha
    by_cases hS_a : a ∈ S
    · left; refine ⟨eS.symm ⟨a, hS_a⟩, ?_, by simp⟩; simp [ha]
    · right; refine ⟨eI.symm ⟨a, hS_a⟩, ?_, by simp⟩; simp [ha]
private lemma fiberJoinM_card {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) :
    (z69 eS eI (M1, M2)).card = M1.card + M2.card := by
  have hdisj : Disjoint (M1.image fun j => (eS j).1) (M2.image fun j => (eI j).1) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨j2, _, heq⟩
    exact (eI j2).2 (heq ▸ (eS j1).2)
  rw [z69, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h)),
      Finset.card_image_of_injective _ (fun a b h => eI.injective (Subtype.ext h))]
private lemma z293 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) (J1 : Finset (Fin S.card)) :
    z69 eS eI (M1, M2) \ J1.image (fun j => (eS j).1) = z69 eS eI (M1 \ J1, M2) := by
  ext a
  simp only [z69, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hnot⟩
    · left; exact ⟨j, ⟨hj, fun hjJ => hnot ⟨j, hjJ, rfl⟩⟩, rfl⟩
    · right; exact ⟨j, hj, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨Or.inl ⟨j, hj.1, rfl⟩, fun ⟨j', hj', heq⟩ => ?_⟩
      have : j' = j := eS.injective (Subtype.ext heq)
      exact hj.2 (this ▸ hj')
    · refine ⟨Or.inr ⟨j, hj, rfl⟩, fun ⟨j', _, heq⟩ => ?_⟩
      exact (eI j).2 (heq ▸ (eS j').2)
private lemma z294 {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) (J2 : Finset (Fin m')) :
    z69 eS eI (M1, M2) \ J2.image (fun j => (eI j).1) = z69 eS eI (M1, M2 \ J2) := by
  ext a
  simp only [z69, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hnot⟩
    · left; exact ⟨j, hj, rfl⟩
    · right; exact ⟨j, ⟨hj, fun hjJ => hnot ⟨j, hjJ, rfl⟩⟩, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨Or.inl ⟨j, hj, rfl⟩, fun ⟨j', _, heq⟩ => ?_⟩
      exact (eI j').2 (heq.symm ▸ (eS j).2)
    · refine ⟨Or.inr ⟨j, hj.1, rfl⟩, fun ⟨j', hj', heq⟩ => ?_⟩
      have : j' = j := eI.injective (Subtype.ext heq)
      exact hj.2 (this ▸ hj')
private def z133 {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I : Finset (Fin n)) : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r)) :=
  (Finset.univ.filter (fun _ : Fin 1 => (⟨0, by omega⟩ : Fin n) ∈ I),
   Finset.univ.filter (fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n) ∈ I),
   Finset.univ.filter (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n) ∈ I))
private def z61 {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (pI : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r))) : Finset (Fin n) :=
  (if (0 : Fin 1) ∈ pI.1 then {(⟨0, by omega⟩ : Fin n)} else ∅) ∪
  pI.2.1.image (fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n)) ∪
  pI.2.2.image (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n))
private lemma fiberSplitI_joinI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (pI : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r))) :
    z133 hr_pos hr_le (z61 hr_pos hr_le pI) = pI := by
  rcases pI with ⟨I1, I2, I3⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp only [z133, z61, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j, _, heq⟩) | ⟨j, _, heq⟩)
      · split_ifs at h1 with h0
        · exact h0
        · simp at h1
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro h0; left; left; simp [h0]
  · ext j
    simp only [z133, z61, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j', hj', heq⟩) | ⟨j', _, heq⟩)
      · split_ifs at h1 with h0
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1); dsimp at this; omega
        · simp at h1
      · have : j' = j := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        rwa [← this]
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro hj; left; right; exact ⟨j, hj, rfl⟩
  · ext j
    simp only [z133, z61, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j', _, heq⟩) | ⟨j', hj', heq⟩)
      · split_ifs at h1 with h0
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1); dsimp at this; omega
        · simp at h1
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have : j' = j := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        rwa [← this]
    · intro hj; right; exact ⟨j, hj, rfl⟩
private lemma fiberJoinI_splitI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I : Finset (Fin n)) :
    z61 hr_pos hr_le (z133 hr_pos hr_le I) = I := by
  ext k
  simp only [z61, z133, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · split_ifs at h1 with h0
      · rw [Finset.mem_singleton.mp h1]; exact h0
      · simp at h1
    · exact hj
    · exact hj
  · intro hk
    by_cases h0 : (k : ℕ) = 0
    · left; left
      have hkeq : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hkeq] at hk ⊢; simp [hk]
    · by_cases hlt : (k : ℕ) < r
      · left; right
        refine ⟨⟨(k : ℕ) - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        have : (⟨1 + ((k : ℕ) - 1), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [this]
      · right
        refine ⟨⟨(k : ℕ) - r, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        have : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [this]
private lemma fiberJoinI_card {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I1 : Finset (Fin 1)) (I2 : Finset (Fin (r - 1))) (I3 : Finset (Fin (n - r))) :
    (z61 hr_pos hr_le (I1, I2, I3)).card = I1.card + I2.card + I3.card := by
  have h1 : (if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅).card = I1.card := by
    by_cases h0 : (0 : Fin 1) ∈ I1
    · have hI1 : I1 = {0} := by
        ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [if_pos h0, hI1]; simp
    · have hI1 : I1 = ∅ := by
        ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [if_neg h0, hI1]; simp
  have hd12 : Disjoint (if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅)
      (I2.image fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha2 with ⟨j, _, rfl⟩
    split_ifs at ha1 with h0
    · have := congrArg Fin.val (Finset.mem_singleton.mp ha1); dsimp at this; omega
    · simp at ha1
  have hd123 : Disjoint ((if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅) ∪
      I2.image fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n))
      (I3.image fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) := by
    rw [Finset.disjoint_left]
    intro a ha12 ha3
    rcases Finset.mem_image.mp ha3 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp ha12 with ha1 | ha2
    · split_ifs at ha1 with h0
      · have := congrArg Fin.val (Finset.mem_singleton.mp ha1); dsimp at this; omega
      · simp at ha1
    · rcases Finset.mem_image.mp ha2 with ⟨j', _, heq⟩
      have := congrArg Fin.val heq; dsimp at this; omega
  rw [z61, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, h1,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
private lemma z241 {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I1 : Finset (Fin 1)) (I2 : Finset (Fin (r - 1))) (I3 : Finset (Fin (n - r))) :
    insert (⟨0, by omega⟩ : Fin n) (z61 hr_pos hr_le (I1, I2, I3)) =
      z61 hr_pos hr_le (insert 0 I1, I2, I3) := by
  have h0ins : (0 : Fin 1) ∈ insert 0 I1 := Finset.mem_insert_self 0 I1
  dsimp only [z61]
  rw [if_pos h0ins]
  by_cases h0 : (0 : Fin 1) ∈ I1
  · rw [if_pos h0]
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | ((rfl | h) | h))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
  · rw [if_neg h0, Finset.empty_union]
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | (h | h))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
private lemma z191 {p m n m' r : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (S : Finset (Fin m))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v : Fin n → Fin m → L')
    (u' : Fin (n - r) → Fin m' → L')
    (hS_supp : ∀ a : Fin m, a ∈ S ↔ v ⟨0, by omega⟩ a ≠ 0)
    (hv_W : ∀ k : Fin n, (k : ℕ) < r → ∀ a, a ∉ S → v k a = 0)
    (hv_proj : ∀ k : Fin (n - r), ∀ j : Fin m', v ⟨r + (k : ℕ), by omega⟩ (eI j).1 = u' k j)
    (b' : ℤ)
    (hC0 : ∀ h < b', z8 p (z0.z2 p u' (fun _ => (0 : L'))) h) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
    let D_0 : z0 L' m n →ₗ[L'] z0 L' m n :=
      z0.mulALin (z1.z3 (v i₀)) ∘ₗ z0.eps i₀ +
      z0.mulALin ((z1.z3 (v i₀)) ^ (p - 1)) ∘ₗ z0.iota i₀ +
      ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0
    ∀ h < (S.card : ℤ) + b', z8 p D_0 h := by
  intro i₀ v_out D_0
  let Lvec : Fin m → L' := v i₀
  have hLvec_zero_out : ∀ a, a ∉ S → Lvec a = 0 := fun a ha => by
    by_contra hne; exact ha ((hS_supp a).mpr hne)
  have hv_out_lt : ∀ k : Fin n, (k : ℕ) < r → v_out k = 0 := by
    intro k hk; ext a; simp only [v_out, Pi.zero_apply]
    split_ifs with ha
    · rfl
    · exact hv_W k hk a ha
  let eS : Fin S.card ≃ {a : Fin m // a ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let vS : Fin S.card → L' := fun j => Lvec (eS j).1
  have hvS : ∀ j : Fin S.card, vS j ≠ 0 := fun j => (hS_supp (eS j).1).mp (eS j).2
  let C_one : z22 L' p (Finset (Fin S.card) × Finset (Fin 1)) :=
    z127 hp (fun (_ : Fin 1) => vS) (fun _ => (1 : L'))
  let C_mid : z22 L' p (Finset (Fin (r - 1))) := z193 p (r - 1)
  let C_zero : z22 L' p (Finset (Fin m') × Finset (Fin (n - r))) :=
    z127 hp u' (fun _ => (0 : L'))
  let C_tot := z135 C_one (z135 C_mid C_zero)
  let splitM := z154 eS eI
  let joinM := z69 eS eI
  have hsplit_join_M : ∀ pM, splitM (joinM pM) = pM := fiberSplitM_joinM eS eI
  have hjoin_split_M : ∀ M, joinM (splitM M) = M := fiberJoinM_splitM eS eI
  let splitI := z133 hr_pos hr_le
  let joinI := z61 hr_pos hr_le
  have hsplit_join_I : ∀ pI, splitI (joinI pI) = pI := fiberSplitI_joinI hr_pos hr_le
  have hjoin_split_I : ∀ I, joinI (splitI I) = I := fiberJoinI_splitI hr_pos hr_le
  let idxEquiv : (Finset (Fin m) × Finset (Fin n)) ≃
      ((Finset (Fin S.card) × Finset (Fin 1)) ×
       (Finset (Fin (r - 1)) × (Finset (Fin m') × Finset (Fin (n - r))))) :=
    { toFun := fun q => (((splitM q.1).1, (splitI q.2).1),
                         ((splitI q.2).2.1, ((splitM q.1).2, (splitI q.2).2.2)))
      invFun := fun t => (joinM (t.1.1, t.2.2.1), joinI (t.1.2, t.2.1, t.2.2.2))
      left_inv := fun ⟨M, I⟩ => Prod.ext (hjoin_split_M M) (hjoin_split_I I)
      right_inv := fun ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩ => by
        have hM := hsplit_join_M (M1, M2)
        have hI := hsplit_join_I (I1, I2, I3)
        simp only [hM, hI] }
  have hcard_joinM : ∀ M1 M2, (joinM (M1, M2)).card = M1.card + M2.card := fiberJoinM_card eS eI
  have hcard_joinI : ∀ I1 I2 I3, (joinI (I1, I2, I3)).card = I1.card + I2.card + I3.card :=
    fiberJoinI_card hr_pos hr_le
  have hwt_idx : ∀ q, C_tot.wt (idxEquiv q) = z0.z18 p q.1 q.2 := by
    intro ⟨M, I⟩
    have hM := hcard_joinM (splitM M).1 (splitM M).2
    rw [hjoin_split_M M] at hM
    have hI := hcard_joinI (splitI I).1 (splitI I).2.1 (splitI I).2.2
    rw [hjoin_split_I I] at hI
    change z0.z18 p (splitM M).1 (splitI I).1 +
      (((p : ℤ) - 2) * ((splitI I).2.1.card : ℤ) +
        z0.z18 p (splitM M).2 (splitI I).2.2) = z0.z18 p M I
    unfold z0.z18
    rw [hM, hI]; push_cast; ring
  let T_eq : z0 L' m n ≃ₗ[L']
      (((Finset (Fin S.card) × Finset (Fin 1)) ×
        (Finset (Fin (r - 1)) × (Finset (Fin m') × Finset (Fin (n - r))))) → L') :=
    LinearEquiv.funCongrLeft L' L' idxEquiv.symm
  have hjoinM_sdiff_S : ∀ M1 M2 J1, J1 ⊆ M1 →
      joinM (M1, M2) \ J1.image (fun j => (eS j).1) = joinM (M1 \ J1, M2) :=
    fun M1 M2 J1 _ => z293 eS eI M1 M2 J1
  have hjoinM_sdiff_I : ∀ M1 M2 J2, J2 ⊆ M2 →
      joinM (M1, M2) \ J2.image (fun j => (eI j).1) = joinM (M1, M2 \ J2) :=
    fun M1 M2 J2 _ => z294 eS eI M1 M2 J2
  have hTeq_conj : ∀ x : z0 L' m n, T_eq (D_0 x) = C_tot.d (T_eq x) := by
    intro x
    ext ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩
    let M := joinM (M1, M2)
    let I := joinI (I1, I2, I3)
    have hTeq_apply : ∀ (y : z0 L' m n) M1' I1' I2' M2' I3',
        T_eq y ((M1', I1'), (I2', (M2', I3'))) = y (joinM (M1', M2'), joinI (I1', I2', I3')) :=
      fun _ _ _ _ _ _ => rfl
    rw [hTeq_apply]
    have hRHS : C_tot.d (T_eq x) ((M1, I1), (I2, (M2, I3))) =
        (z0.mulA (z1.z3 vS) (z0.eps 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1) +
         z0.mulA ((z1.z3 vS) ^ (p - 1)) (z0.iota 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1)) +
        (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
          ∑ k : Fin (n - r),
            z0.mulA (z1.z3 (u' k)) (z0.eps k (fun p => T_eq x ((M1, I1), (I2, p)))) (M2, I3) := by
      change C_one.d (fun p => T_eq x (p, (I2, (M2, I3)))) (M1, I1) +
        (bSign (C_one.par (M1, I1)) : L') *
          (0 + (bSign (C_mid.par I2) : L') * C_zero.d (fun p => T_eq x ((M1, I1), (I2, p))) (M2, I3)) = _
      rw [zero_add, ← mul_assoc]
      congr 1
      · dsimp only [C_one, z127]
        rw [z0.z21]
        simp
      · congr 1
        dsimp only [C_zero, z127]
        rw [z0.z21]
        simp [Finset.sum_apply]
    rw [hRHS]
    have hLHS : D_0 x (M, I) =
        (z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) +
         z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I)) +
        ∑ k : Fin (n - r),
          z0.mulA (z1.z3 (v_out ⟨r + (k : ℕ), by omega⟩))
            (z0.eps ⟨r + (k : ℕ), by omega⟩ x) (M, I) := by
      dsimp only [D_0]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        z0.z80, Pi.add_apply, Finset.sum_apply]
      congr 1
      have hterm0 : ∀ k : Fin n, (k : ℕ) < r →
          (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) = 0 := by
        intro k hk
        split_ifs
        · change z0.mulA (z1.z3 (v_out k)) (z0.eps k x) (M, I) = 0
          rw [hv_out_lt k hk]
          have h0 : z1.z3 (0 : Fin m → L') = 0 := by
            apply z1.ext; intro T; simp [z1.z93]
          rw [h0, z0.z54]; rfl
        · rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
      rw [Finset.sum_eq_zero (fun k hk => hterm0 k (Finset.mem_filter.mp hk).2), zero_add]
      symm
      refine Finset.sum_nbij
        (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro a _ b _ hab
        ext; have := congrArg Fin.val hab; dsimp at this; omega
      · intro k hk
        have hge := (Finset.mem_filter.mp hk).2
        exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hne : (⟨r + (j : ℕ), by omega⟩ : Fin n) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp [i₀] at this; omega
        rw [if_pos hne]; rfl
    rw [hLHS]
    have hLvec_pow_match : ∀ (d : ℕ) (g : Finset (Fin m) → L'),
        ∑ J ∈ M.powerset, ((z1.z3 Lvec) ^ d).coeff J * g (M \ J) =
        ∑ J1 ∈ M1.powerset, ((z1.z3 vS) ^ d).coeff J1 * g (joinM (M1 \ J1, M2)) := by
      intro d g
      have hsub : M1.powerset.image (fun J1 => J1.image fun j => (eS j).1) ⊆ M.powerset := by
        intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨J1, hJ1, rfl⟩
        rw [Finset.mem_powerset] at hJ1 ⊢
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hJ1 hj, rfl⟩)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun J1 hJ1 => ?_
          rw [hjoinM_sdiff_S M1 M2 J1 (Finset.mem_powerset.mp hJ1)]
          congr 1
          rw [z1.z42, z1.z42]
          have hinj : Function.Injective (fun j : Fin S.card => (eS j).1) :=
            fun a b h => eS.injective (Subtype.ext h)
          rw [Finset.card_image_of_injective _ hinj, Finset.prod_image (fun a _ b _ h => hinj h)]
        · intro A _ B _ hAB
          dsimp only at hAB
          ext j
          have hmem : (eS j).1 ∈ A.image (fun j => (eS j).1) ↔ (eS j).1 ∈ B.image (fun j => (eS j).1) := by
            rw [hAB]
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hj
            rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eS.injective (Subtype.ext heq)]
          · intro hj
            rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eS.injective (Subtype.ext heq)]
      · intro J hJ hnot
        rw [z1.z42]
        split_ifs with hcard
        · by_cases hJS : ∀ a ∈ J, a ∈ S
          · exfalso
            let J1 : Finset (Fin S.card) := Finset.univ.filter (fun j => (eS j).1 ∈ J)
            have hJ1_sub : J1 ⊆ M1 := by
              intro j hj
              have hJM : (eS j).1 ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_filter.mp hj).2
              have hsp := hsplit_join_M (M1, M2)
              have hj1 : j ∈ (splitM M).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hJM⟩
              simpa [M, hsp] using hj1
            have hJeq : J1.image (fun j => (eS j).1) = J := by
              ext a
              simp only [Finset.mem_image, J1, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact hj
              · intro ha; exact ⟨eS.symm ⟨a, hJS a ha⟩, by simp [ha], by simp⟩
            exact hnot (Finset.mem_image.mpr ⟨J1, Finset.mem_powerset.mpr hJ1_sub, hJeq⟩)
          · push_neg at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_zero_out a haS), mul_zero, zero_mul]
        · rw [zero_mul]
    have hsign_i0 : z0.extSign i₀ I = 1 := by
      unfold z0.extSign
      have : I.filter (· < i₀) = ∅ := by ext k; simp [i₀, Fin.lt_def]
      rw [this, Finset.card_empty, pow_zero]
    have hsign_0 : z0.extSign (0 : Fin 1) I1 = 1 := by
      unfold z0.extSign
      have : I1.filter (· < (0 : Fin 1)) = ∅ := by ext k; simp
      rw [this, Finset.card_empty, pow_zero]
    have hi0_mem : i₀ ∈ I ↔ (0 : Fin 1) ∈ I1 := by
      have hsp := congrArg Prod.fst (hsplit_join_I (I1, I2, I3))
      change (Finset.univ.filter fun _ : Fin 1 => i₀ ∈ I) = I1 at hsp
      have h0 := Finset.ext_iff.mp hsp 0
      rw [Finset.mem_filter] at h0
      exact ⟨fun h => h0.mp ⟨Finset.mem_univ 0, h⟩, fun h => (h0.mpr h).2⟩
    have hi0_erase : I.erase i₀ = joinI (I1.erase 0, I2, I3) := by
      ext k
      simp only [I, joinI, z61, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hne, (h1 | h2) | h3⟩
        · split_ifs at h1 with h0
          · exact absurd (Finset.mem_singleton.mp h1) hne
          · simp at h1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
        · simp at h1
        · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega,
            Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩
        · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega,
            Or.inr ⟨j, hj, rfl⟩⟩
    have hi0_insert : insert i₀ I = joinI (insert 0 I1, I2, I3) :=
      z241 hr_pos hr_le I1 I2 I3
    congr 1
    · congr 1
      · simp only [z0.z35]
        have h1 := hLvec_pow_match 1 (fun M' => z0.eps i₀ x (M', I))
        simp only [pow_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        congr 1
        simp only [z0.eps_apply, hsign_i0, hsign_0, Int.cast_one, one_mul, hi0_mem, hi0_erase]
        rfl
      · simp only [z0.z35]
        rw [hLvec_pow_match (p - 1) (fun M' => z0.iota i₀ x (M', I))]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        congr 1
        simp only [z0.z52, hsign_i0, hsign_0, Int.cast_one, one_mul, hi0_mem, hi0_insert]
        rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      let kf : Fin n := ⟨r + (k : ℕ), by omega⟩
      have hkf_mem : kf ∈ I ↔ k ∈ I3 := by
        have hsp := congrArg (fun t => t.2.2) (hsplit_join_I (I1, I2, I3))
        change (Finset.univ.filter fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n) ∈ I) = I3 at hsp
        have := Finset.ext_iff.mp hsp k
        simpa [kf] using this
      have hkf_erase : I.erase kf = joinI (I1, I2, I3.erase k) := by
        ext a
        simp only [I, joinI, z61, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hne, (h1 | h2) | ⟨j, hj, rfl⟩⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · right
            refine ⟨j, ⟨fun hjk => hne (by subst hjk; rfl), hj⟩, rfl⟩
        · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · refine ⟨?_, Or.inl (Or.inl h1)⟩
            split_ifs at h1 with h0
            · intro heq; rw [Finset.mem_singleton.mp h1] at heq
              have := congrArg Fin.val heq; dsimp [kf] at this; omega
            · simp at h1
          · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [kf] at this; omega,
              Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩
          · exact ⟨fun heq => hj.1 (Fin.ext (by have := congrArg Fin.val heq; dsimp [kf] at this; omega)),
              Or.inr ⟨j, hj.2, rfl⟩⟩
      have hsign_kf : (z0.extSign kf I : L') =
          (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
            (z0.extSign k I3 : L') := by
        have hfilt : I.filter (· < kf) = joinI (I1, I2, I3.filter (· < k)) := by
          ext a
          simp only [I, joinI, z61, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨((h1 | h2) | ⟨j, hj, rfl⟩), hlt⟩
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · right
              refine ⟨j, ⟨hj, ?_⟩, rfl⟩
              rw [Fin.lt_def] at hlt ⊢; dsimp [kf] at hlt; omega
          · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
            · refine ⟨Or.inl (Or.inl h1), ?_⟩
              split_ifs at h1 with h0
              · rw [Finset.mem_singleton.mp h1, Fin.lt_def]; dsimp [kf]; omega
              · simp at h1
            · refine ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), ?_⟩
              rw [Fin.lt_def]; dsimp [kf]; omega
            · refine ⟨Or.inr ⟨j, hj.1, rfl⟩, ?_⟩
              have hjk := hj.2
              rw [Fin.lt_def] at hjk ⊢; dsimp [kf]; omega
        have hcard : (I.filter (· < kf)).card = I1.card + I2.card + (I3.filter (· < k)).card := by
          rw [hfilt, hcard_joinI]
        have hbSign_pow : ∀ d : ℕ, ((-1 : L') ^ d) = (bSign (decide (d % 2 = 1)) : L') := by
          intro d
          rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hmod : d % 2 = 0 := by omega
            simp only [bSign, hmod, show ¬(0 = 1) by decide, decide_false]
            rw [ht, ← two_mul, pow_mul]; norm_num
          · have hmod : d % 2 = 1 := by omega
            simp only [bSign, hmod, decide_true, ite_true]
            rw [ht, pow_succ, pow_mul]; norm_num
        unfold z0.extSign
        rw [hcard, Int.cast_pow, Int.cast_pow, Int.cast_neg, Int.cast_one,
            pow_add, pow_add, hbSign_pow I1.card, hbSign_pow I2.card]
      simp only [z0.z35, Finset.mul_sum]
      have hsub : M2.powerset.image (fun J2 => J2.image fun j => (eI j).1) ⊆ M.powerset := by
        intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨J2, hJ2, rfl⟩
        rw [Finset.mem_powerset] at hJ2 ⊢
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hJ2 hj, rfl⟩)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun J2 hJ2 => ?_
          rw [hjoinM_sdiff_I M1 M2 J2 (Finset.mem_powerset.mp hJ2)]
          have hcoeff_eq : (z1.z3 (v_out kf)).coeff (J2.image fun j => (eI j).1) =
              (z1.z3 (u' k)).coeff J2 := by
            have hinj : Function.Injective (fun j : Fin m' => (eI j).1) :=
              fun a b h => eI.injective (Subtype.ext h)
            by_cases h1 : J2.card = 1
            · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
              simp only [Finset.image_singleton, z1.z24, v_out,
                if_neg (eI l).2]
              exact hv_proj k l
            · have h1' : (J2.image fun j => (eI j).1).card ≠ 1 := by
                rwa [Finset.card_image_of_injective _ hinj]
              rw [z1.z7 _ h1',
                  z1.z7 _ h1]
          rw [hcoeff_eq]
          dsimp only [kf] at hkf_mem hkf_erase hsign_kf
          simp only [z0.eps_apply, hkf_mem, hkf_erase, hsign_kf]
          split_ifs
          · change (z1.z3 (u' k)).coeff J2 *
              ((bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
                (z0.extSign k I3 : L') * x (joinM (M1, M2 \ J2), joinI (I1, I2, I3.erase k))) =
              (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
              ((z1.z3 (u' k)).coeff J2 *
                ((z0.extSign k I3 : L') * x (joinM (M1, M2 \ J2), joinI (I1, I2, I3.erase k))))
            ring
          · ring
        · intro A _ B _ hAB
          dsimp only at hAB
          ext j
          have hmem : (eI j).1 ∈ A.image (fun j => (eI j).1) ↔ (eI j).1 ∈ B.image (fun j => (eI j).1) := by
            rw [hAB]
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hj
            rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eI.injective (Subtype.ext heq)]
          · intro hj
            rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eI.injective (Subtype.ext heq)]
      · intro J hJ hnot
        by_cases hcard : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
          rw [z1.z24]
          by_cases haS : a ∈ S
          · simp [v_out, haS]
          · exfalso
            let l : Fin m' := eI.symm ⟨a, haS⟩
            have hlM2 : ({l} : Finset (Fin m')) ⊆ M2 := by
              rw [Finset.singleton_subset_iff]
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hsp := hsplit_join_M (M1, M2)
              have hl2 : l ∈ (splitM M).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ l, by simpa [l] using haM⟩
              simpa [M, hsp] using hl2
            have himg : ({l} : Finset (Fin m')).image (fun j => (eI j).1) = {a} := by
              simp [l]
            exact hnot (Finset.mem_image.mpr ⟨{l}, Finset.mem_powerset.mpr hlM2, himg⟩)
        · rw [z1.z7 _ hcard, zero_mul]
  have hC1_van : ∀ h' < (S.card : ℤ), C_one.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ :=
      z267 hp hp2 vS hvS h' hh' x ⟨fun M I hne => hx_wt (M, I) hne, hx_cyc⟩
    exact ⟨y, fun ⟨M, I⟩ hne => hy_wt M I hne, hy_eq⟩
  have hC2_van : ∀ h' < (0 : ℤ), C_mid.Vanishes h' := z182 hp2
  have hC3_van : ∀ h' < b', C_zero.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ :=
      hC0 h' hh' x ⟨fun M I hne => hx_wt (M, I) hne, hx_cyc⟩
    exact ⟨y, fun ⟨M, I⟩ hne => hy_wt M I hne, hy_eq⟩
  have hC23_van : ∀ h' < (0 : ℤ) + b', (z135 C_mid C_zero).Vanishes h' :=
    z183 C_mid C_zero 0 b' hC2_van hC3_van
  have hCtot_van : ∀ h' < (S.card : ℤ) + ((0 : ℤ) + b'), C_tot.Vanishes h' :=
    z183 C_one (z135 C_mid C_zero) (S.card : ℤ) (0 + b') hC1_van hC23_van
  intro h hh x ⟨hx_wt, hx_cyc⟩
  have hTx_wt : ∀ t, C_tot.wt t ≠ h → T_eq x t = 0 := by
    intro t ht
    change x (idxEquiv.symm t) = 0
    apply hx_wt (idxEquiv.symm t).1 (idxEquiv.symm t).2
    rw [← hwt_idx (idxEquiv.symm t), idxEquiv.apply_symm_apply]
    exact ht
  have hTx_cyc : C_tot.d (T_eq x) = 0 := by
    rw [← hTeq_conj x, hx_cyc, map_zero]
  obtain ⟨y, hy_wt, hy_eq⟩ := hCtot_van h (by omega) (T_eq x) hTx_wt hTx_cyc
  refine ⟨T_eq.symm y, ?_, ?_⟩
  · intro M I hne
    change y (idxEquiv (M, I)) = 0
    apply hy_wt (idxEquiv (M, I))
    rw [hwt_idx (M, I)]
    exact hne
  · apply T_eq.injective
    rw [hTeq_conj, T_eq.apply_symm_apply, hy_eq]
private lemma z179 {p m n : ℕ}
    (hp2 : 2 < p)
    (S : Finset (Fin m)) (i₀ : Fin n)
    (v : Fin n → Fin m → L')
    (hLvec_out : ∀ a, a ∉ S → v i₀ a = 0)
    (hDstd_sq : ∀ y : z0 L' m n,
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0)
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y) = 0)
    (hDstd_wt : ∀ h' (y : z0 L' m n), z0.z6 p h' y →
      z0.z6 p (h' + (p : ℤ))
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y))
    {h : ℤ}
    (hD0_van :
      let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
      let D_0 : z0 L' m n →ₗ[L'] z0 L' m n :=
        z0.mulALin (z1.z3 (v i₀)) ∘ₗ z0.eps i₀ +
        z0.mulALin ((z1.z3 (v i₀)) ^ (p - 1)) ∘ₗ z0.iota i₀ +
        ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0
      z8 p D_0 h) :
    z8 p
      (z60 (fun k => z1.z3 (v k))
               (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0)) h := by
  let Lvec : Fin m → L' := v i₀
  have hLvec_out' : ∀ a, a ∉ S → Lvec a = 0 := hLvec_out
  let v_in : Fin n → Fin m → L' := fun k a => if a ∈ S then v k a else 0
  let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
  let D_std : z0 L' m n →ₗ[L'] z0 L' m n :=
    z60 (fun k => z1.z3 (v k))
            (fun k => if k = i₀ then (z1.z3 Lvec) ^ (p - 1) else 0)
  let D_0 : z0 L' m n →ₗ[L'] z0 L' m n :=
    z0.mulALin (z1.z3 Lvec) ∘ₗ z0.eps i₀ +
    z0.mulALin ((z1.z3 Lvec) ^ (p - 1)) ∘ₗ z0.iota i₀ +
    ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0
  let D_plus : z0 L' m n →ₗ[L'] z0 L' m n :=
    ∑ k : Fin n, if k ≠ i₀ then z0.mulALin (z1.z3 (v_in k)) ∘ₗ z0.eps k else 0
  have hv_split : ∀ k : Fin n, z1.z3 (v k) =
      z1.z3 (v_out k) + z1.z3 (v_in k) := by
    intro k
    rw [← z1.linForm_add]
    congr 1; ext a; simp only [Pi.add_apply, v_out, v_in]; split_ifs <;> simp
  have hD_std_split : D_std = D_0 + D_plus := by
    refine LinearMap.ext fun x => ?_
    dsimp only [D_std, D_0, D_plus]
    rw [z84]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      z0.z80]
    have hsplit : ∀ k : Fin n,
        z0.mulA (z1.z3 (v k)) (z0.eps k x) +
          z0.mulA (if k = i₀ then (z1.z3 Lvec) ^ (p - 1) else 0) (z0.iota k x) =
        (if k = i₀ then z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) +
          z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) else 0) +
        (if k ≠ i₀ then z0.mulA (z1.z3 (v_out k)) (z0.eps k x) else 0) +
        (if k ≠ i₀ then z0.mulA (z1.z3 (v_in k)) (z0.eps k x) else 0) := by
      intro k
      by_cases hk : k = i₀
      · subst hk; simp [Lvec]
      · simp only [hk, ite_false, ne_eq, not_false_eq_true, ite_true, zero_add,
          z0.z54, add_zero, hv_split k, z0.z79]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum1 : (∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x) =
        ∑ k : Fin n, if k ≠ i₀ then z0.mulA (z1.z3 (v_out k)) (z0.eps k x) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    have hsum2 : (∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_in k)) ∘ₗ z0.eps k else 0) x) =
        ∑ k : Fin n, if k ≠ i₀ then z0.mulA (z1.z3 (v_in k)) (z0.eps k x) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    rw [hsum1, hsum2]
  have hD0_filProj : ∀ (f : ℤ) (x : z0 L' m n),
      filProj (L' := L') p S i₀ (f + (p : ℤ)) (D_0 x) = D_0 (filProj (L' := L') p S i₀ f x) := by
    intro f x
    ext ⟨M, I⟩
    rw [z63]
    dsimp only [D_0]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      z0.z80, Pi.add_apply, Finset.sum_apply]
    have h1 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) else 0) =
        z0.mulA (z1.z3 Lvec) (z0.eps i₀ (filProj (L' := L') p S i₀ f x)) (M, I) := by
      simp only [z0.z35, z0.eps_apply, z63]
      by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
      · rw [if_pos hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        by_cases hJ1 : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
          rw [z1.z24]
          by_cases haS : a ∈ S
          · split_ifs with hi hdeg
            · rfl
            · exfalso; apply hdeg
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
                ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
              have hcard_cap : ((M \ {a}) ∩ S).card + 1 = (M ∩ S).card := by
                rw [hcap]; exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
              have herase : (I.erase i₀).erase i₀ = I.erase i₀ := Finset.erase_idem
              have hnot : i₀ ∉ I.erase i₀ := Finset.notMem_erase i₀ I
              unfold filDeg at hf ⊢
              rw [if_pos hi] at hf
              rw [if_neg hnot, herase]
              omega
            · rfl
          · rw [hLvec_out' a haS, zero_mul, zero_mul]
        · rw [z1.z7 _ hJ1, zero_mul, zero_mul]
      · rw [if_neg hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        by_cases hJ1 : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
          rw [z1.z24]
          by_cases haS : a ∈ S
          · split_ifs with hi hdeg
            · exfalso; apply hf
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
                ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
              have hcard_cap : ((M \ {a}) ∩ S).card + 1 = (M ∩ S).card := by
                rw [hcap]; exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
              have herase : (I.erase i₀).erase i₀ = I.erase i₀ := Finset.erase_idem
              have hnot : i₀ ∉ I.erase i₀ := Finset.notMem_erase i₀ I
              unfold filDeg at hdeg ⊢
              rw [if_neg hnot, herase] at hdeg
              rw [if_pos hi]
              omega
            · simp
            · simp
          · rw [hLvec_out' a haS, zero_mul]
        · rw [z1.z7 _ hJ1, zero_mul]
    have h2 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I) else 0) =
        z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ (filProj (L' := L') p S i₀ f x)) (M, I) := by
      simp only [z0.z35, z0.z52, z63]
      have hfil_shift : ∀ J ∈ M.powerset, J.card = p - 1 → J ⊆ S → i₀ ∉ I →
          filDeg p S i₀ (M \ J) (insert i₀ I) + (p : ℤ) = filDeg p S i₀ M I := by
        intro J hJ hJcard hJS hi
        have hJsubM : J ⊆ M := Finset.mem_powerset.mp hJ
        have hJsubCap : J ⊆ M ∩ S := Finset.subset_inter hJsubM hJS
        have hcap : (M \ J) ∩ S = (M ∩ S) \ J := by
          ext b; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hcard_cap : ((M \ J) ∩ S).card + J.card = (M ∩ S).card := by
          rw [hcap]; exact Finset.card_sdiff_add_card_eq_card hJsubCap
        have hins : i₀ ∈ insert i₀ I := Finset.mem_insert_self i₀ I
        have herase : (insert i₀ I).erase i₀ = I.erase i₀ := by
          rw [Finset.erase_insert hi, Finset.erase_eq_of_notMem hi]
        unfold filDeg
        rw [if_pos hins, if_neg hi, herase]
        omega
      by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
      · rw [if_pos hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [z1.z42]
        by_cases hJcard : J.card = p - 1
        · rw [if_pos hJcard]
          by_cases hJS : J ⊆ S
          · by_cases hi : i₀ ∉ I
            · rw [if_pos hi, if_pos hi]
              have hdeg : filDeg p S i₀ (M \ J) (insert i₀ I) = f := by
                have := hfil_shift J hJ hJcard hJS hi
                omega
              rw [if_pos hdeg]
            · rw [if_neg hi, if_neg hi]
          · rw [Finset.not_subset] at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_out' a haS), mul_zero, zero_mul, zero_mul]
        · rw [if_neg hJcard, zero_mul, zero_mul]
      · rw [if_neg hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [z1.z42]
        by_cases hJcard : J.card = p - 1
        · rw [if_pos hJcard]
          by_cases hJS : J ⊆ S
          · by_cases hi : i₀ ∉ I
            · rw [if_pos hi]
              have hdeg : filDeg p S i₀ (M \ J) (insert i₀ I) ≠ f := by
                intro heq; apply hf
                have := hfil_shift J hJ hJcard hJS hi
                omega
              rw [if_neg hdeg, mul_zero, mul_zero]
            · rw [if_neg hi, mul_zero]
          · rw [Finset.not_subset] at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_out' a haS), mul_zero, zero_mul]
        · rw [if_neg hJcard, zero_mul]
    have h3 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0) =
        ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0)
          (filProj (L' := L') p S i₀ f x) (M, I) := by
      have hite_sum : (if filDeg p S i₀ M I = f + (p : ℤ) then
            ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0) =
          ∑ k : Fin n, if filDeg p S i₀ M I = f + (p : ℤ) then
            (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0 := by
        split_ifs <;> simp
      rw [hite_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≠ i₀
      · rw [if_pos hk]
        change (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA (z1.z3 (v_out k)) (z0.eps k x) (M, I) else 0) =
          z0.mulA (z1.z3 (v_out k)) (z0.eps k (filProj (L' := L') p S i₀ f x)) (M, I)
        simp only [z0.z35, z0.eps_apply, z63]
        have hfil_out : ∀ a : Fin m, a ∉ S → k ∈ I →
            filDeg p S i₀ (M \ {a}) (I.erase k) + (p : ℤ) = filDeg p S i₀ M I := by
          intro a haS hkI
          have hcap : (M \ {a}) ∩ S = M ∩ S := by
            ext b; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hbM, _⟩, hbS⟩; exact ⟨hbM, hbS⟩
            · rintro ⟨hbM, hbS⟩; exact ⟨⟨hbM, fun hba => haS (hba ▸ hbS)⟩, hbS⟩
          have hi0_iff : i₀ ∈ I.erase k ↔ i₀ ∈ I := by
            simp [Finset.mem_erase, hk.symm]
          have herase_comm : (I.erase k).erase i₀ = (I.erase i₀).erase k := Finset.erase_right_comm
          have hk_in : k ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hk, hkI⟩
          have hcard_er : ((I.erase k).erase i₀).card + 1 = (I.erase i₀).card := by
            rw [herase_comm]; exact Finset.card_erase_add_one hk_in
          unfold filDeg
          rw [hcap]
          simp only [hi0_iff]
          have hcard_z : (((I.erase k).erase i₀).card : ℤ) + 1 = ((I.erase i₀).card : ℤ) := by
            exact_mod_cast hcard_er
          rw [← hcard_z]
          split_ifs <;> ring
        by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
        · rw [if_pos hf]
          refine Finset.sum_congr rfl fun J hJ => ?_
          by_cases hJ1 : J.card = 1
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
            rw [z1.z24]
            by_cases haS : a ∈ S
            · simp [v_out, haS]
            · split_ifs with hkI hdeg
              · rfl
              · exfalso; apply hdeg; have := hfil_out a haS hkI; omega
              · rfl
          · rw [z1.z7 _ hJ1, zero_mul, zero_mul]
        · rw [if_neg hf]
          symm
          refine Finset.sum_eq_zero fun J hJ => ?_
          by_cases hJ1 : J.card = 1
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
            rw [z1.z24]
            by_cases haS : a ∈ S
            · simp [v_out, haS]
            · split_ifs with hkI hdeg
              · exfalso; apply hf; have := hfil_out a haS hkI; omega
              · simp
              · simp
          · rw [z1.z7 _ hJ1, zero_mul]
      · simp [hk]
    have hite_add : (if filDeg p S i₀ M I = f + (p : ℤ) then
          z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) +
          z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I) +
          ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I)
        else 0) =
        (if filDeg p S i₀ M I = f + (p : ℤ) then z0.mulA (z1.z3 Lvec) (z0.eps i₀ x) (M, I) else 0) +
        (if filDeg p S i₀ M I = f + (p : ℤ) then z0.mulA ((z1.z3 Lvec) ^ (p - 1)) (z0.iota i₀ x) (M, I) else 0) +
        (if filDeg p S i₀ M I = f + (p : ℤ) then
          ∑ k : Fin n, (if k ≠ i₀ then z0.mulALin (z1.z3 (v_out k)) ∘ₗ z0.eps k else 0) x (M, I) else 0) := by
      split_ifs <;> ring
    rw [hite_add, h1, h2, h3]
  have hDplus_shift : ∀ (f : ℤ) (x : z0 L' m n),
      (∀ M I, filDeg p S i₀ M I < f → x (M, I) = 0) →
      (∀ M I, filDeg p S i₀ M I < f + (p : ℤ) + 2 → D_plus x (M, I) = 0) := by
    intro f x hx M I hMI
    dsimp only [D_plus]
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ≠ i₀
    · rw [if_pos hk]
      change z0.mulA (z1.z3 (v_in k)) (z0.eps k x) (M, I) = 0
      rw [z0.z35]
      refine Finset.sum_eq_zero fun J hJ => ?_
      by_cases hJ1 : J.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
        rw [z1.z24]
        by_cases haS : a ∈ S
        · rw [z0.eps_apply]
          split_ifs with hkI
          · have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
            have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
              ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
            have hi0_iff : i₀ ∈ I.erase k ↔ i₀ ∈ I := by
              simp [Finset.mem_erase, hk.symm]
            have herase_comm : (I.erase k).erase i₀ = (I.erase i₀).erase k := Finset.erase_right_comm
            have hk_in : k ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hk, hkI⟩
            have hcard_er : ((I.erase k).erase i₀).card + 1 = (I.erase i₀).card := by
              rw [herase_comm]; exact Finset.card_erase_add_one hk_in
            have hlt : filDeg p S i₀ (M \ {a}) (I.erase k) < f := by
              unfold filDeg at hMI ⊢
              rw [hcap]
              simp only [hi0_iff]
              have hc1 : (((M ∩ S).erase a).card : ℤ) + 1 = ((M ∩ S).card : ℤ) := by
                have := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
                exact_mod_cast this
              have hc2 : (((I.erase k).erase i₀).card : ℤ) + 1 = ((I.erase i₀).card : ℤ) := by
                exact_mod_cast hcard_er
              rw [← hc1, ← hc2, mul_add, mul_one, mul_add, mul_one] at hMI
              split_ifs at hMI ⊢ <;> linarith
            rw [hx (M \ {a}) (I.erase k) hlt, mul_zero, mul_zero]
          · rw [mul_zero]
        · simp [v_in, haS]
      · rw [z1.z7 _ hJ1, zero_mul]
    · simp [hk]
  let Fmax : ℤ := 2 * (m : ℤ) + (p : ℤ) * (n : ℤ) + 1
  have hclimb : ∀ k : ℕ, ∀ x : z0 L' m n,
      z28 p D_std h x →
      (∀ M I, filDeg p S i₀ M I < Fmax - (k : ℤ) → x (M, I) = 0) →
      z5 p D_std h x := by
    intro k
    induction k with
    | zero =>
        intro x _ hx_low
        refine ⟨0, z0.z6.zero p (h - (p : ℤ)), ?_⟩
        rw [map_zero]
        ext ⟨M, I⟩
        symm
        apply hx_low M I
        have := filDeg_le hp2 S i₀ M I
        dsimp only [Fmax]; omega
    | succ k ih =>
        intro x ⟨hx_wt, hx_cyc⟩ hx_low
        let f : ℤ := Fmax - ((k + 1 : ℕ) : ℤ)
        let xf := filProj (L' := L') p S i₀ f x
        have hxf_wt : z0.z6 p h xf := z235 S i₀ f h hx_wt
        have hD0_xf : D_0 xf = 0 := by
          rw [← hD0_filProj f x]
          have hD0_eq : D_0 x = -D_plus x := by
            have h1 : D_0 x + D_plus x = 0 := by
              have := congrFun (congrArg DFunLike.coe hD_std_split) x
              rw [LinearMap.add_apply] at this
              rw [← this, hx_cyc]
            exact eq_neg_of_add_eq_zero_left h1
          rw [hD0_eq, map_neg, neg_eq_zero]
          ext ⟨M, I⟩
          rw [z63]
          split_ifs with hMI
          · exact hDplus_shift f x hx_low M I (by omega)
          · rfl
        obtain ⟨y0, hy0_wt, hy0_eq⟩ := hD0_van xf ⟨hxf_wt, hD0_xf⟩
        let y := filProj (L' := L') p S i₀ (f - (p : ℤ)) y0
        have hy_wt : z0.z6 p (h - (p : ℤ)) y :=
          z235 S i₀ (f - (p : ℤ)) (h - (p : ℤ)) hy0_wt
        have hD0_y : D_0 y = xf := by
          rw [← hD0_filProj (f - (p : ℤ)) y0, sub_add_cancel, hy0_eq]
          ext ⟨M, I⟩
          simp only [xf, z63]
          split_ifs <;> rfl
        have hy_low : ∀ M I, filDeg p S i₀ M I < f - (p : ℤ) → y (M, I) = 0 := by
          intro M I hlt
          dsimp only [y]
          rw [z63, if_neg (by omega)]
        have hDplus_y_low : ∀ M I, filDeg p S i₀ M I < f + 2 → D_plus y (M, I) = 0 := by
          intro M I hlt
          exact hDplus_shift (f - (p : ℤ)) y hy_low M I (by omega)
        let x' := x - D_std y
        have hx'_cyc : z28 p D_std h x' := by
          refine ⟨hx_wt.sub ?_, ?_⟩
          · have h1 := hDstd_wt (h - (p : ℤ)) y hy_wt
            rwa [sub_add_cancel] at h1
          · rw [map_sub, hx_cyc, hDstd_sq y, sub_self]
        have hx'_low : ∀ M I, filDeg p S i₀ M I < Fmax - (k : ℤ) → x' (M, I) = 0 := by
          intro M I hlt
          have hstep : x' = (x - xf) - D_plus y := by
            dsimp only [x']
            have h1 : D_std y = xf + D_plus y := by
              rw [hD_std_split, LinearMap.add_apply, hD0_y]
            rw [h1]; abel
          rw [hstep, Pi.sub_apply, Pi.sub_apply]
          have hle_f : filDeg p S i₀ M I ≤ f := by
            dsimp only [f] at hlt ⊢; push_cast; omega
          have hDp0 : D_plus y (M, I) = 0 := hDplus_y_low M I (by omega)
          rw [hDp0, sub_zero]
          by_cases heq : filDeg p S i₀ M I = f
          · simp [xf, z63, heq]
          · have hlt_f : filDeg p S i₀ M I < f := by omega
            dsimp only [xf]
            rw [hx_low M I hlt_f, z63, if_neg heq, sub_self]
        obtain ⟨z, hz_wt, hz_eq⟩ := ih x' hx'_cyc hx'_low
        refine ⟨z + y, hz_wt.add hy_wt, ?_⟩
        rw [map_add, hz_eq]
        dsimp only [x']; abel
  intro x hx_cyc
  refine hclimb Fmax.toNat x hx_cyc fun M I hlt => ?_
  exfalso
  have hnn := filDeg_nonneg hp2 S i₀ M I
  have hFnn : 0 ≤ Fmax := by dsimp only [Fmax]; omega
  have htoNat : (Fmax.toNat : ℤ) = Fmax := Int.toNat_of_nonneg hFnn
  omega
theorem lemma6_fiber {p m n m' r : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → L')
    (hli : LinearIndependent L' u)
    (β : Fin n → L')
    (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin n, β i * u i a))
    (hr : r = Module.finrank L' (z16 (z11 (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → L')
    (hu'_li : LinearIndependent L' u')
    (hu'_span : z11 (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → L') →ₗ[L'] (Fin m' → L'))
        (z11 (Matrix.of u)))
    (b' : ℤ)
    (hC0 : ∀ h < b', z8 p (z0.z2 p u' (fun _ => (0 : L'))) h) :
    ∀ h < (S.card : ℤ) + b',
      z8 p (z0.z2 p u (fun i => (β i) ^ p)) h := by
  obtain ⟨hr_pos, hr_le, v, P, Q, hv_0, hv_W, hv_proj, hv_eq_Pu, hu_eq_Qv, hPQ, hQP, hP0_eq_β⟩ :=
    z269 u hli β hβ S hS hr eI u' hu'_li hu'_span
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨Ψ, hΨ_wt, hΨ_inv, hΨ_conj⟩ :=
    z261 hp hp2 u v β i₀ P Q hv_eq_Pu hu_eq_Qv hPQ hQP hP0_eq_β
  have hS_supp : ∀ a : Fin m, a ∈ S ↔ v i₀ a ≠ 0 := by
    intro a; rw [hS, hv_0]; simp [vecSupp]
  have hD0_van := z191 hp hp2 hr_pos hr_le S eI v u' hS_supp hv_W hv_proj b' hC0
  have hΨ_conj_symm : ∀ y, Ψ (z0.z2 p u (fun i => (β i) ^ p) (Ψ.symm y)) =
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y := by
    intro y
    rw [hΨ_conj, Ψ.apply_symm_apply]
  have hDstd_sq : ∀ y,
      z60 (fun k => z1.z3 (v k))
              (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0)
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y) = 0 := by
    intro y
    rw [← hΨ_conj_symm y, ← hΨ_conj_symm, Ψ.symm_apply_apply, z0.z83 hp, map_zero]
  have hDstd_wt : ∀ h' y, z0.z6 p h' y →
      z0.z6 p (h' + (p : ℤ))
        (z60 (fun k => z1.z3 (v k))
                 (fun k => if k = i₀ then (z1.z3 (v i₀)) ^ (p - 1) else 0) y) := by
    intro h' y hy
    rw [← hΨ_conj_symm y]
    exact hΨ_wt _ _ (z0.z49 hp.one_le _ _ (hΨ_inv h' y hy))
  intro h hh
  have hDstd_van := z179 hp2 S i₀ v (hv_W i₀ (by dsimp [i₀]; omega))
    hDstd_sq hDstd_wt (hD0_van h hh)
  exact z172 Ψ hΨ_wt hΨ_inv hΨ_conj hDstd_van
end FiberProof

section PolyEquiv
def z17 (K : Type*) [CommRing K] {σ τ : Type*} (e : σ ≃ τ) :
    MvPolynomial σ K ≃+* MvPolynomial τ K :=
  (MvPolynomial.renameEquiv K e).toRingEquiv
@[simp] lemma z251 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ K) :
    z17 K e f = MvPolynomial.rename e f := rfl
@[simp] lemma renameRingEquiv_C {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) (c : K) :
    z17 K e (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z17]
@[simp] lemma z40 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) (i : σ) :
    z17 K e (MvPolynomial.X i) = MvPolynomial.X (e i) := by
  simp [z17]
lemma z165 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ K) (deg : τ →₀ ℕ) :
    (z17 K e f).coeff deg = f.coeff (deg.mapDomain e.symm) := by
  rw [z251]
  have h1 := MvPolynomial.coeff_rename_mapDomain e e.injective f (deg.mapDomain e.symm)
  have h2 : Finsupp.mapDomain e (deg.mapDomain e.symm) = deg := by
    rw [← Finsupp.mapDomain_comp]
    have hid : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [hid, Finsupp.mapDomain_id]
  rwa [h2] at h1
lemma z184 {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) {b : ℕ}
    {f : MvPolynomial σ K} (hf : z10 b f) :
    z10 b (z17 K e f) := by
  intro deg hdeg
  rw [z165]
  apply hf
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact hdeg
lemma z104 {K : Type*} [CommRing K] {d₁ d₂ m n j : ℕ} (e : Fin d₁ ≃ Fin d₂)
    {x : z0 (MvPolynomial (Fin d₁) K) m n} (hx : z108 j x) :
    z108 j (z0.z19 (z17 K e).toRingHom x) := by
  intro S I deg hne
  simp only [z0.z56, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    z165] at hne
  have h1 := hx S I (deg.mapDomain e.symm) hne
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h1
def z41 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
  let f : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun i => ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j
  let g : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j => ∑ i : Fin n, MvPolynomial.C (P j i) * MvPolynomial.X i
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f, g]
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, f, g, MvPolynomial.eval₂Hom_X',
        map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin n,
          ∑ j : Fin n, MvPolynomial.C (Q i j) * (MvPolynomial.C (P j k) * MvPolynomial.X k) =
          MvPolynomial.C ((Q * P) i k) * MvPolynomial.X k := by
        intro k
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      simp_rw [hterm, hQP, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hfg : f.comp g = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f, g]
    · intro j
      simp only [RingHom.comp_apply, RingHom.id_apply, f, g, MvPolynomial.eval₂Hom_X',
        map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin n,
          ∑ i : Fin n, MvPolynomial.C (P j i) * (MvPolynomial.C (Q i k) * MvPolynomial.X k) =
          MvPolynomial.C ((P * Q) j k) * MvPolynomial.X k := by
        intro k
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      simp_rw [hterm, hPQ, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
  { toFun := f
    invFun := g
    left_inv := fun x => congrArg (fun h : MvPolynomial (Fin n) K →+* _ => h x) hgf
    right_inv := fun x => congrArg (fun h : MvPolynomial (Fin n) K →+* _ => h x) hfg
    map_mul' := f.map_mul
    map_add' := f.map_add }
@[simp] lemma mvPolyLinearEquiv_C {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (c : K) :
    z41 P Q hPQ hQP (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z41]
@[simp] lemma z276 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (i : Fin n) :
    z41 P Q hPQ hQP (MvPolynomial.X i) =
      ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j := by
  simp [z41]
lemma z120 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (k : Fin n) :
    z41 P Q hPQ hQP (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) =
      MvPolynomial.X k := by
  have h1 : (z41 P Q hPQ hQP).symm (MvPolynomial.X k) =
      ∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i := by
    simp [z41]
  rw [← h1]
  exact (z41 P Q hPQ hQP).apply_symm_apply (MvPolynomial.X k)
lemma isPolyHomog_sum {K : Type*} [CommRing K] {σ ι : Type*} {b : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, z10 b (f i)) :
    z10 b (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using z10.zero b
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
lemma z278 {K : Type*} [CommRing K] {σ : Type*} (c : K) (i : σ) :
    z10 1 (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial σ K) := by
  simpa using (z10.C c).mul (z10.X i)
lemma z12 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ}
    {x : z0 R m n} :
    z5 p (z0.z2 p (fun i a => e (u i a)) (fun i => e (τ i))) h
      (z0.z19 e.toRingHom x) ↔
    z5 p (z0.z2 p u τ) h x := by
  have hcomp_l : ∀ z : z0 R m n, z0.z19 e.symm.toRingHom (z0.z19 e.toRingHom z) = z := by
    intro z; ext q; simp
  constructor
  · rintro ⟨y', hy'_wt, hDy'⟩
    refine ⟨z0.z19 e.symm.toRingHom y', z0.z47 _ hy'_wt, ?_⟩
    have h1 := z0.z31 e.symm.toRingHom p
      (fun i a => e (u i a)) (fun i => e (τ i)) y'
    have hu : (fun i a => e.symm.toRingHom (e (u i a))) = u := by
      ext i a; exact e.symm_apply_apply (u i a)
    have hτ : (fun i => e.symm.toRingHom (e (τ i))) = τ := by
      ext i; exact e.symm_apply_apply (τ i)
    rw [hu, hτ] at h1
    rw [← h1, hDy', hcomp_l]
  · rintro ⟨y, hy_wt, hDy⟩
    refine ⟨z0.z19 e.toRingHom y, z0.z47 _ hy_wt, ?_⟩
    have h1 := z0.z31 e.toRingHom p u τ y
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at h1
    rw [← h1, hDy]
lemma z51 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ}
    {x : z0 R m n} :
    z28 p (z0.z2 p (fun i a => e (u i a)) (fun i => e (τ i))) h
      (z0.z19 e.toRingHom x) ↔
    z28 p (z0.z2 p u τ) h x := by
  constructor
  · rintro ⟨hw, hD⟩
    refine ⟨?_, ?_⟩
    · have h1 := z0.z47 e.symm.toRingHom hw
      have h2 : z0.z19 e.symm.toRingHom (z0.z19 e.toRingHom x) = x := by ext q; simp
      rwa [h2] at h1
    · have h1 := congrArg (z0.z19 e.symm.toRingHom) hD
      have hcomm := z0.z31 e.toRingHom p u τ x
      have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
      have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
      rw [hu, hτ] at hcomm
      rw [← hcomm] at h1
      have h2 : z0.z19 e.symm.toRingHom (z0.z19 e.toRingHom (z0.z2 p u τ x)) =
          z0.z2 p u τ x := by ext q; simp
      rw [h2, z0.z277] at h1
      exact h1
  · rintro ⟨hw, hD⟩
    refine ⟨z0.z47 e.toRingHom hw, ?_⟩
    have hcomm := z0.z31 e.toRingHom p u τ x
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at hcomm
    rw [← hcomm, hD, z0.z277]
lemma z20 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ} :
    z8 p (z0.z2 p (fun i a => e (u i a)) (fun i => e (τ i))) h ↔
    z8 p (z0.z2 p u τ) h := by
  constructor
  · intro hS x hx
    exact (z12 e).mp (hS _ ((z51 e).mpr hx))
  · intro hR x' hx'
    have hx_eq : z0.z19 e.toRingHom (z0.z19 e.symm.toRingHom x') = x' := by ext q; simp
    rw [← hx_eq] at hx' ⊢
    exact (z12 e).mpr (hR _ ((z51 e).mp hx'))
def z13 (K : Type*) [CommRing K] :
    (k r : ℕ) → MvPolynomial (Fin (k + r)) K →+* MvPolynomial (Fin r) K
  | 0, r =>
    (z17 K (finCongr (zero_add r))).toRingHom
  | k + 1, r =>
    (z13 K k r).comp
      ((z9 K (k + r)).comp
        (z17 K (finCongr (Nat.succ_add k r))).toRingHom)
@[simp] lemma z299 (K : Type*) [CommRing K] (k r : ℕ) (c : K) :
    z13 K k r (MvPolynomial.C c) = MvPolynomial.C c := by
  induction k with
  | zero => simp [z13]
  | succ k ih => simp [z13, ih]
lemma z234 (K : Type*) [CommRing K] :
    ∀ (k r : ℕ) (i : Fin (k + r)),
      z13 K k r (MvPolynomial.X i) =
        if h : (i : ℕ) < k then 0 else MvPolynomial.X ⟨(i : ℕ) - k, by omega⟩
  | 0, r, i => by
    have hnot : ¬ (i : ℕ) < 0 := Nat.not_lt_zero _
    rw [dif_neg hnot]
    simp only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, z40]
    congr 1
  | k + 1, r, i => by
    simp only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      z40]
    by_cases h0 : (i : ℕ) = 0
    · have hi0 : finCongr (Nat.succ_add k r) i = (0 : Fin ((k + r) + 1)) := by
        ext; simpa using h0
      rw [hi0, z199, map_zero, dif_pos (by omega)]
    · have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero h0
      let j' : Fin (k + r) := ⟨(i : ℕ) - 1, by omega⟩
      have hisucc : finCongr (Nat.succ_add k r) i = j'.succ := by
        ext; simp [j']; omega
      rw [hisucc, z107, z234 K k r j']
      by_cases hlt : (i : ℕ) < k + 1
      · have hlt' : (j' : ℕ) < k := by simp [j']; omega
        rw [dif_pos hlt', dif_pos hlt]
      · have hlt' : ¬ (j' : ℕ) < k := by simp [j']; omega
        rw [dif_neg hlt', dif_neg hlt]
        congr 1
        ext; simp [j']; omega
lemma z236 (K : Type*) [CommRing K]
    (k r : ℕ) (i : Fin (k + r)) (hi : (i : ℕ) < k) :
    z13 K k r (MvPolynomial.X i) = 0 := by
  rw [z234, dif_pos hi]
lemma z110 {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K) (B : ℤ),
      (∀ h < B, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      ∀ h < B - (p : ℤ) * (k : ℤ),
        z8 p
          (z0.z2 p (fun i a => MvPolynomial.C (u i a))
            (fun i => z13 K k r (τ i))) h
  | 0, r, τ, B, hvan, h, hh => by
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hh
    let e := z17 K (finCongr (zero_add r))
    have h1 := (z20 e (p := p)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h)).mpr (hvan h hh)
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu] using h1
  | k + 1, r, τ, B, hvan, h, hh => by
    let e := z17 K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => z9 K (k + r) (τ₁ i)
    have hvan₁ : ∀ h' < B, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (z20 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
        ext i a; simp [e]
      simpa only [hu] using h1
    have hvan₂ : ∀ h' < B - (p : ℤ), z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := z167
      have hcomm : ∀ x, z0.z19 (z9 K (k + r))
          (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
          z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂
            (z0.z19 (z9 K (k + r)) x) := by
        intro x
        have h1 := z0.z31 (z9 K (k + r)) p
          (fun i a => MvPolynomial.C (u i a)) τ₁ x
        simpa only [z180] using h1
      exact z173
        (z9 K (k + r)) (z59 K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
        (z109 K (k + r)) _ _
        (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
        (fun x => z0.z83 hp _ _ x)
        hcomm
        (hvan₁ h' (by linarith [Nat.cast_nonneg (α := ℤ) p]))
        (hvan₁ (h' + (p : ℤ)) (by linarith))
    have hh' : h < (B - (p : ℤ)) - (p : ℤ) * (k : ℤ) := by
      push_cast at hh; linarith
    have hrec := z110 hp u k r τ₂ (B - (p : ℤ)) hvan₂ h hh'
    simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      τ₁, τ₂, e] using hrec
lemma z111 {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K) (b : ℤ)
      (w : z0 (MvPolynomial (Fin (k + r)) K) m n),
      (∀ h < b, z8 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      z28 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (k + r)), (i : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (k + r)) K) • w)) →
      let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
      let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a))
                  (fun i => z13 K k r (τ i))
      ∃ w' : z0 (MvPolynomial (Fin r) K) m n,
        z28 p D' (b - (p : ℤ) * (k : ℤ)) w' ∧
        ∀ f : MvPolynomial (Fin (k + r)) K,
          z5 p D' (b - (p : ℤ) * (k : ℤ)) (z13 K k r f • w') ↔
            z5 p D b (f • w)
  | 0, r, τ, b, w, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    let e := z17 K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨z0.z19 e.toRingHom w, ?_, ?_⟩
    · have h1 := (z51 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h1
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | k + 1, r, τ, b, w, hvan, hw_cyc, hkill => by
    dsimp only
    let e := z17 K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => z9 K (k + r) (τ₁ i)
    let w₁ : z0 (MvPolynomial (Fin ((k + r) + 1)) K) m n := z0.z19 e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hvan₁ : ∀ h' < b, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (z20 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : z5 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((k + r) + 1)) : MvPolynomial (Fin ((k + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r)) : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hk0
      rw [z0.z48] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r))) =
          MvPolynomial.X (0 : Fin ((k + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := z167
    have hcomm : ∀ x, z0.z19 (z9 K (k + r))
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂
          (z0.z19 (z9 K (k + r)) x) := by
      intro x
      have h1 := z0.z31 (z9 K (k + r)) p
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [z180] using h1
    have hvan_bp : z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p : ℤ)) :=
      hvan₁ (b - (p : ℤ)) (by have := hp.pos; omega)
    obtain ⟨z₁, _, _, hw₂_cyc, hw₂_ann⟩ := z239
      (z9 K (k + r)) (z59 K (k + r))
      (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
      (z109 K (k + r)) _ _
      (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
      (fun x => z0.z83 hp _ _ x)
      hcomm hvan_bp hkill0
    let w₂ : z0 (MvPolynomial (Fin (k + r)) K) m n := z0.z19 (z9 K (k + r)) z₁
    have hvan₂ : ∀ h' < b - (p : ℤ), z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact z173
        (z9 K (k + r)) (z59 K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
        (z109 K (k + r)) _ _
        (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
        (fun x => z0.z83 hp _ _ x)
        hcomm
        (hvan₁ h' (by have := hp.pos; omega))
        (hvan₁ (h' + (p : ℤ)) (by omega))
    have hkill₂ : ∀ (j : Fin (k + r)), (j : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) (b - (p : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) =
          z9 K (k + r) (MvPolynomial.X j.succ) := (z107 K (k + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((k + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hki
      rw [z0.z48] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, z40]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_ann⟩ :=
      z111 hp u k r τ₂ (b - (p : ℤ)) w₂ hvan₂ hw₂_cyc hkill₂
    have hb_eq : (b - (p : ℤ)) - (p : ℤ) * (k : ℤ) = b - (p : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    refine ⟨w', ?_, ?_⟩
    · rw [← hb_eq]
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (z9 K (k + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h3
      have h3' : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
          (e.toRingHom f • w₁) ↔
          z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')
lemma z87 {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r jw : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K),
      (∀ i, z10 1 (τ i)) → ∀ (b : ℤ)
      (w : z0 (MvPolynomial (Fin (k + r)) K) m n),
      z108 jw w →
      (∀ h < b, z8 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      z28 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (k + r)), (i : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (k + r)) K) • w)) →
      let D := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ
      let D' := z0.z2 p (fun i a => MvPolynomial.C (u i a))
                  (fun i => z13 K k r (τ i))
      ∃ w' : z0 (MvPolynomial (Fin r) K) m n,
        z28 p D' (b - (p : ℤ) * (k : ℤ)) w' ∧
        z108 (jw + k) w' ∧
        ∀ f : MvPolynomial (Fin (k + r)) K,
          z5 p D' (b - (p : ℤ) * (k : ℤ)) (z13 K k r f • w') ↔
            z5 p D b (f • w)
  | 0, r, jw, τ, _, b, w, hjw, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
    let e := z17 K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨z0.z19 e.toRingHom w, ?_, z104 (finCongr (zero_add r)) hjw, ?_⟩
    · have h1 := (z51 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h1
      simpa only [z13, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | k + 1, r, jw, τ, hτ, b, w, hjw, hvan, hw_cyc, hkill => by
    dsimp only
    let e := z17 K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => z9 K (k + r) (τ₁ i)
    let w₁ : z0 (MvPolynomial (Fin ((k + r) + 1)) K) m n := z0.z19 e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hτ₁ : ∀ i, z10 1 (τ₁ i) := fun i =>
      z184 (finCongr (Nat.succ_add k r)) (hτ i)
    have hτ₂ : ∀ i, z10 1 (τ₂ i) := fun i => z232 (hτ₁ i)
    have hjw₁ : z108 jw w₁ := z104 (finCongr (Nat.succ_add k r)) hjw
    have hvan₁ : ∀ h' < b, z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (z20 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : z5 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((k + r) + 1)) : MvPolynomial (Fin ((k + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r)) : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hk0
      rw [z0.z48] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r))) =
          MvPolynomial.X (0 : Fin ((k + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    have hvan_bp : z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p : ℤ)) :=
      hvan₁ (b - (p : ℤ)) (by have := hp.pos; omega)
    obtain ⟨z₁, _, _, _, hw₂_cyc, hw₂_j, hw₂_ann⟩ :=
      z185 hp u τ₁ hτ₁ hjw₁ hvan_bp hkill0
    let w₂ : z0 (MvPolynomial (Fin (k + r)) K) m n := z0.z19 (z9 K (k + r)) z₁
    let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := z167
    have hcomm : ∀ x, z0.z19 (z9 K (k + r))
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂
          (z0.z19 (z9 K (k + r)) x) := by
      intro x
      have h1 := z0.z31 (z9 K (k + r)) p
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [z180] using h1
    have hvan₂ : ∀ h' < b - (p : ℤ), z8 p
        (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact z173
        (z9 K (k + r)) (z59 K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (z96 _)
        (z109 K (k + r)) _ _
        (fun _ _ hx => z0.z49 hp.one_le _ _ hx)
        (fun x => z0.z83 hp _ _ x)
        hcomm
        (hvan₁ h' (by have := hp.pos; omega))
        (hvan₁ (h' + (p : ℤ)) (by omega))
    have hkill₂ : ∀ (j : Fin (k + r)), (j : ℕ) < k →
        z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₂) (b - (p : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) =
          z9 K (k + r) (MvPolynomial.X j.succ) := (z107 K (k + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((k + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hki
      rw [z0.z48] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, z40]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_j, hw'_ann⟩ :=
      z87 hp u k r (jw + 1) τ₂ hτ₂ (b - (p : ℤ)) w₂ hw₂_j hvan₂ hw₂_cyc hkill₂
    have hb_eq : (b - (p : ℤ)) - (p : ℤ) * (k : ℤ) = b - (p : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hj_eq : (jw + 1) + k = jw + (k + 1) := by omega
    refine ⟨w', ?_, hj_eq ▸ hw'_j, ?_⟩
    · rw [← hb_eq]
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (z9 K (k + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := z12 e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [z0.z48] at h3
      have h3' : z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ₁) b
          (e.toRingHom f • w₁) ↔
          z5 p (z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [z13, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')
end PolyEquiv
section Prop7Helpers
lemma z262 {K : Type*} [Field K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (B : ℤ)
    (hC : ∀ h < B, z8 p
      (z0.z2 p
        (fun i a => MvPolynomial.C (u i a))
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h) :
    ∀ h < B - (p : ℤ) * (n : ℤ),
      z8 p (z0.z2 p u (fun _ => (0 : K))) h := by
  intro h hh
  let e_cong := z17 K (finCongr (Nat.add_zero n).symm)
  have hC' : ∀ h' < B, z8 p
      (z0.z2 p (fun i a => MvPolynomial.C (u i a))
        (fun i => e_cong (MvPolynomial.X i))) h' := by
    intro h' hh'
    have h1 := (z20 e_cong (p := p)
      (u := fun i a => MvPolynomial.C (u i a))
      (τ := fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K)) (h := h')).mpr (hC h' hh')
    have hu : (fun i a => e_cong (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e_cong]
    simpa only [hu] using h1
  have hdrop := z110 hp u n 0 (fun i => e_cong (MvPolynomial.X i)) B hC' h hh
  have hτ0 : (fun i => z13 K n 0 (e_cong (MvPolynomial.X i))) =
      fun _ => (0 : MvPolynomial (Fin 0) K) := by
    funext i
    simp only [e_cong, z40]
    exact z236 K n 0 (finCongr (Nat.add_zero n).symm i) (by simp)
  rw [hτ0] at hdrop
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  have hfinal := (z20 e0 (p := p)
    (u := fun i a => MvPolynomial.C (u i a))
    (τ := fun _ => (0 : MvPolynomial (Fin 0) K)) (h := h)).mpr hdrop
  have hu0 : (fun i a => e0 (MvPolynomial.C (u i a))) = u := by
    ext i a; change MvPolynomial.coeff 0 (MvPolynomial.C (u i a)) = u i a; rw [MvPolynomial.coeff_C, if_pos rfl]
  have hτ0' : (fun (_ : Fin n) => e0 (0 : MvPolynomial (Fin 0) K)) = fun _ => (0 : K) := by
    ext i; simp
  simpa only [hu0, hτ0'] using hfinal
private lemma z209 {F : Type*} [Field F] [IsAlgClosed F]
    {p : ℕ} (hp : p.Prime) (a : F) : ∃ β : F, β ^ p = a := by
  let q : Polynomial F := Polynomial.X ^ p - Polynomial.C a
  have hdeg : q.degree ≠ 0 := by
    have hd : q.natDegree = p := by
      have hlt : (Polynomial.C a).natDegree < (Polynomial.X ^ p : Polynomial F).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        exact hp.pos
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := hp.pos
    omega
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨β, ?_⟩
  simp only [q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hβ
  exact hβ
private lemma z282 {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
private lemma z229 {R : Type*} [CommRing R] {m n p : ℕ}
    (D : z0 R m n →ₗ[R] z0 R m n) (h : ℤ)
    (l : Fin m → R) (z : z0 R m n)
    (hz_cyc : z28 p D h z) (hz_nb : ¬ z5 p D h z)
    (S : Finset (Fin m)) (L : List (Fin m)) (hL : ∀ a ∈ L, a ∈ S)
    (hkill : z5 p D h ((L.map l).prod • z)) :
    ∃ (a₀ : Fin m) (y : z0 R m n),
      a₀ ∈ S ∧ z28 p D h y ∧ ¬ z5 p D h y ∧
      z265 p D h z ≤ z265 p D h y ∧
      z5 p D h (l a₀ • y) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_smul] at hkill
    exact absurd hkill hz_nb
  | cons a t ih =>
    have haS : a ∈ S := hL a (List.mem_cons_self ..)
    have htS : ∀ b ∈ t, b ∈ S := fun b hb => hL b (List.mem_cons_of_mem a hb)
    by_cases htb : z5 p D h ((t.map l).prod • z)
    · exact ih htS htb
    · refine ⟨a, (t.map l).prod • z, haS, hz_cyc.smul _, htb, ?_, ?_⟩
      · intro r hr
        rw [z195] at hr ⊢
        rw [smul_comm]
        exact hr.smul _
      · simpa only [List.map_cons, List.prod_cons, mul_smul] using hkill
private lemma z245 {F : Type*} [Field F] {p m n m' r : ℕ}
    (u : Fin n → Fin m → F) (hli : LinearIndependent F u)
    (S : Finset (Fin m))
    (hr : r = Module.finrank F (z16 (z11 (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → F)
    (hu'_li : LinearIndependent F u')
    (hu'_span : z11 (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → F) →ₗ[F] (Fin m' → F))
        (z11 (Matrix.of u))) :
    BU p (z11 (Matrix.of u)) ≤ S.card + BU p (z11 (Matrix.of u')) := by
  let U := z11 (Matrix.of u)
  let U' := z11 (Matrix.of u')
  let projI : (Fin m → F) →ₗ[F] (Fin m' → F) :=
    { toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdimU : Module.finrank F U = n := by
    rw [show U = Submodule.span F (Set.range u) from rfl, finrank_span_eq_card hli, Fintype.card_fin]
  have hdimU' : Module.finrank F U' = n - r := by
    rw [show U' = Submodule.span F (Set.range u') from rfl, finrank_span_eq_card hu'_li, Fintype.card_fin]
  have hr_le : r ≤ n := by
    have hle : Module.finrank F (z16 U S) ≤ Module.finrank F U :=
      Submodule.finrank_mono (z118 U S)
    rw [hdimU, ← hr] at hle
    exact hle
  obtain ⟨W', hW'U', hW'eq⟩ := z169 p U'
  let W_lift : Submodule F (Fin m → F) := U ⊓ Submodule.comap projI W'
  have hW_lift_le : W_lift ≤ U := inf_le_left
  let f : W_lift →ₗ[F] (Fin m' → F) := projI.domRestrict W_lift
  have hrange_f : LinearMap.range f = W' := by
    ext v
    simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨⟨w, _, hw2⟩, rfl⟩
      exact hw2
    · intro hv
      have hvU' : v ∈ z11 (Matrix.of u') := hW'U' hv
      rw [hu'_span, Submodule.mem_map] at hvU'
      rcases hvU' with ⟨w, hwU, rfl⟩
      exact ⟨⟨w, hwU, hv⟩, rfl⟩
  have hker_f : Submodule.map W_lift.subtype (LinearMap.ker f) = z16 U S := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨w0, hw0U, _⟩, h0, rfl⟩
      refine ⟨hw0U, fun a ha => ?_⟩
      have hja := congrFun h0 (eI.symm ⟨a, ha⟩)
      simpa [projI] using hja
    · intro ⟨hwU, hwS⟩
      have h0 : projI w = 0 := by
        ext j
        exact hwS (eI j).1 (eI j).2
      have hmem : w ∈ W_lift := ⟨hwU, by change projI w ∈ W'; rw [h0]; exact W'.zero_mem⟩
      exact ⟨⟨w, hmem⟩, h0, rfl⟩
  have hfin_ker : Module.finrank F (LinearMap.ker f) = r := by
    rw [hr, ← hker_f]
    have hdom : LinearMap.range (W_lift.subtype.domRestrict (LinearMap.ker f)) =
        Submodule.map W_lift.subtype (LinearMap.ker f) := by
      ext v; simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (W_lift.subtype.domRestrict (LinearMap.ker f))
      (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_f, hfin_ker] at hnull
  have hsupp_sub : z23 W_lift ⊆ S ∪ (z23 W').image (fun j => (eI j).1) := by
    intro a ha
    rw [Finset.mem_union]
    by_cases haS : a ∈ S
    · exact Or.inl haS
    · right
      rw [Finset.mem_image]
      obtain ⟨w, hw, hwa⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨eI.symm ⟨a, haS⟩, ?_, by simp⟩
      rw [z23, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, projI w, hw.2, ?_⟩
      simpa [projI] using hwa
  have hcard_le : (z23 W_lift).card ≤ S.card + (z23 W').card := by
    calc (z23 W_lift).card
        ≤ (S ∪ (z23 W').image (fun j => (eI j).1)).card := Finset.card_le_card hsupp_sub
      _ ≤ S.card + ((z23 W').image (fun j => (eI j).1)).card := Finset.card_union_le _ _
      _ ≤ S.card + (z23 W').card := Nat.add_le_add_left Finset.card_image_le _
  have h1 := z163 p hW_lift_le
  rw [hdimU] at h1
  have hsub_eq : n - Module.finrank F W_lift = Module.finrank F U' - Module.finrank F W' := by
    rw [hdimU']; omega
  rw [hsub_eq] at h1
  change BU p U ≤ S.card + BU p U'
  rw [← hW'eq]
  omega
private lemma z147 {K : Type*} [Field K] {n : ℕ}
    (L : Submodule K (Fin n → K)) :
    let q := Module.finrank K L
    ∃ (P Q : Matrix (Fin n) (Fin n) K),
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ k : Fin n, (k : ℕ) < q → (fun i => P k i) ∈ L) ∧
      (∀ v ∈ L, ∃ c : Fin n → K, (∀ k : Fin n, ¬ (k : ℕ) < q → c k = 0) ∧
        v = ∑ k : Fin n, c k • (fun i => P k i)) := by
  intro q
  obtain ⟨L', hcompl⟩ := Submodule.exists_isCompl L
  have hdim_sum : Module.finrank K L + Module.finrank K L' = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rwa [Module.finrank_fin_fun] at h1
  let bL : Module.Basis (Fin q) K L := Module.finBasisOfFinrankEq K L rfl
  let bL' : Module.Basis (Fin (n - q)) K L' :=
    Module.finBasisOfFinrankEq K L' (by omega)
  let e_sum : Fin q ⊕ Fin (n - q) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega)))
  let v_fun : Fin n → (Fin n → K) := fun k =>
    match e_sum.symm k with
    | Sum.inl i => (bL i : Fin n → K)
    | Sum.inr j => (bL' j : Fin n → K)
  have hv_li : LinearIndependent K v_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) +
        ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) = 0 := by
      have h1 : ∑ k : Fin n, c k • v_fun k =
          ∑ x : Fin q ⊕ Fin (n - q), c (e_sum x) • v_fun (e_sum x) :=
        (Fintype.sum_equiv e_sum _ _ fun _ => rfl).symm
      rw [h1, Fintype.sum_sum_type] at hc
      simpa [v_fun] using hc
    have hmemL : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) ∈ L :=
      Submodule.sum_mem L fun i _ => Submodule.smul_mem L _ (bL i).2
    have hmemL' : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) ∈ L' :=
      Submodule.sum_mem L' fun j _ => Submodule.smul_mem L' _ (bL' j).2
    have hL0 : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) = 0 := by
      have hneg : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) =
          -(∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K)) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hboth : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) ∈ L ⊓ L' :=
        ⟨hmemL, hneg ▸ L'.neg_mem hmemL'⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hboth
      exact hboth
    have hL'0 : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) = 0 := by
      rw [hL0, zero_add] at hsplit; exact hsplit
    have hcL : ∀ i : Fin q, c (e_sum (Sum.inl i)) = 0 := by
      have hsub : ∑ i : Fin q, c (e_sum (Sum.inl i)) • bL i = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum] using hL0)
      exact Fintype.linearIndependent_iff.mp bL.linearIndependent _ hsub
    have hcL' : ∀ j : Fin (n - q), c (e_sum (Sum.inr j)) = 0 := by
      have hsub : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • bL' j = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum] using hL'0)
      exact Fintype.linearIndependent_iff.mp bL'.linearIndependent _ hsub
    intro k
    cases h : e_sum.symm k with
    | inl i =>
      have hk : k = e_sum (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hcL i
    | inr j =>
      have hk : k = e_sum (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hcL' j
  let P : Matrix (Fin n) (Fin n) K := Matrix.of v_fun
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := Pᵀ.mulVecLin
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ k : Fin n, c k • v_fun k = 0 := by
      ext a
      have ha := congrFun hc a
      simpa [f, P, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
    exact funext (Fintype.linearIndependent_iff.mp hv_li c hsum)
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩
  let e_lin : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective f hf_bij
  let Q_T : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => e_lin.symm (Pi.single j 1) i
  have hQ_T_mulVec : ∀ w : Fin n → K, Q_T *ᵥ w = e_lin.symm w := by
    intro w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : K) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_rhs => rw [hw]
    rw [map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Q_T, Matrix.of_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e_lin.symm.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hPT_QT : Pᵀ * Q_T = 1 := by
    ext i j
    have h1 : (Pᵀ * Q_T) i j = ((Pᵀ * Q_T) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, hQ_T_mulVec]
    change e_lin (e_lin.symm (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e_lin.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
  have hQT_PT : Q_T * Pᵀ = 1 := by
    ext i j
    have h1 : (Q_T * Pᵀ) i j = ((Q_T * Pᵀ) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, hQ_T_mulVec]
    change e_lin.symm (e_lin (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e_lin.symm_apply_apply, Matrix.one_apply, Pi.single_apply]
  let Q : Matrix (Fin n) (Fin n) K := Q_Tᵀ
  have hPQ : P * Q = 1 := by
    have h1 := congrArg Matrix.transpose hQT_PT
    simpa [Q, Matrix.transpose_mul] using h1
  have hQP : Q * P = 1 := by
    have h1 := congrArg Matrix.transpose hPT_QT
    simpa [Q, Matrix.transpose_mul] using h1
  refine ⟨P, Q, hPQ, hQP, ?_, ?_⟩
  · intro k hk
    have hsymm : e_sum.symm k = Sum.inl ⟨(k : ℕ), hk⟩ := by
      apply e_sum.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [e_sum, finSumFinEquiv]
    change v_fun k ∈ L
    simp only [v_fun, hsymm]
    exact (bL ⟨(k : ℕ), hk⟩).2
  · intro v hv
    let coeffs : Fin q → K := fun i => bL.repr ⟨v, hv⟩ i
    refine ⟨fun k => if hk : (k : ℕ) < q then coeffs ⟨(k : ℕ), hk⟩ else 0,
      fun k hk => dif_neg hk, ?_⟩
    have hrepr := congrArg Subtype.val (bL.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    rw [← hrepr]
    have hsum_eq : ∑ k : Fin n,
        (if hk : (k : ℕ) < q then coeffs ⟨(k : ℕ), hk⟩ else 0) • (fun i => P k i) =
        ∑ x : Fin q ⊕ Fin (n - q),
          (if hk : ((e_sum x : Fin n) : ℕ) < q then coeffs ⟨(e_sum x : ℕ), hk⟩ else 0) •
            v_fun (e_sum x) :=
      (Fintype.sum_equiv e_sum _ _ fun _ => rfl).symm
    rw [hsum_eq, Fintype.sum_sum_type]
    have hright0 : ∑ j : Fin (n - q),
        (if hk : ((e_sum (Sum.inr j) : Fin n) : ℕ) < q then
          coeffs ⟨(e_sum (Sum.inr j) : ℕ), hk⟩ else 0) • v_fun (e_sum (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hge : ¬ ((e_sum (Sum.inr j) : Fin n) : ℕ) < q := by
        simp [e_sum, finSumFinEquiv]
      rw [dif_neg hge, zero_smul]
    rw [hright0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : ((e_sum (Sum.inl i) : Fin n) : ℕ) < q := by
      simp [e_sum, finSumFinEquiv]
    have hfin : (⟨((e_sum (Sum.inl i) : Fin n) : ℕ), hlt⟩ : Fin q) = i := by
      ext; simp [e_sum, finSumFinEquiv]
    rw [dif_pos hlt, hfin]
    simp only [v_fun, Equiv.symm_apply_apply, coeffs]
end Prop7Helpers
theorem proposition7.{u} {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∀ (n : ℕ) {K : Type u} [Field K] [CharP K p] {m : ℕ}
      (u : Fin n → Fin m → K),
      LinearIndependent K u →
      (∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) →
        z8 p
          (z0.z2 p
            (fun i a => MvPolynomial.C (u i a))
            (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h) ∧
      (∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) - (p : ℤ) * (n : ℤ) →
        z8 p
          (z0.z2 p u (fun _ => (0 : K))) h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro K _ _ m u hli
  have hPart1 : ∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) →
      z8 p
        (z0.z2 p
          (fun i a => MvPolynomial.C (u i a))
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h := by
    let U := z11 (Matrix.of u)
    let D := z0.z2 p
      (fun i a => MvPolynomial.C (u i a))
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))
    have hdimU : Module.finrank K U = n := by
      rw [show U = Submodule.span K (Set.range u) from rfl, finrank_span_eq_card hli, Fintype.card_fin]
    have hneg_van : ∀ h : ℤ, h < 0 → z8 p D h := by
      intro h hh x hx
      have hx0 : x = 0 := by
        funext ⟨S, I⟩
        apply hx.1 S I
        unfold z0.z18
        have h1 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
        have h2 : (0 : ℤ) ≤ 2 * (S.card : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ) := by
          nlinarith [Nat.cast_nonneg (α := ℤ) S.card, Nat.cast_nonneg (α := ℤ) I.card]
        omega
      rw [hx0]
      exact z5.zero
    intro h_target hh_target
    by_contra hnot_van
    have hbad_nonneg : 0 ≤ h_target := by
      by_contra hlt
      push_neg at hlt
      exact hnot_van (hneg_van h_target hlt)
    have hex_nat : ∃ k : ℕ, z55 p D (k : ℤ) := by
      refine ⟨h_target.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hbad_nonneg]
      exact (z78 p D h_target).mp hnot_van
    let h₀ : ℕ := Nat.find hex_nat
    have hh₀_nz : z55 p D (h₀ : ℤ) := Nat.find_spec hex_nat
    have hh₀_lt : (h₀ : ℤ) < (BU p U : ℤ) := by
      have hle : h₀ ≤ h_target.toNat := Nat.find_min' hex_nat (by
        rw [Int.toNat_of_nonneg hbad_nonneg]
        exact (z78 p D h_target).mp hnot_van)
      have hleZ : (h₀ : ℤ) ≤ h_target := by
        have h1 : (h₀ : ℤ) ≤ (h_target.toNat : ℤ) := by exact_mod_cast hle
        rwa [Int.toNat_of_nonneg hbad_nonneg] at h1
      exact lt_of_le_of_lt hleZ hh_target
    have hh₀_min : ∀ h < (h₀ : ℤ), z8 p D h := by
      intro h hh
      by_cases hneg : h < 0
      · exact hneg_van h hneg
      · push_neg at hneg
        by_contra hnv
        have hlt_nat : h.toNat < h₀ := by
          have h1 : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hneg
          omega
        exact Nat.find_min hex_nat hlt_nat (by
          rw [Int.toNat_of_nonneg hneg]
          exact (z78 p D h).mp hnv)
    let l : Fin m → MvPolynomial (Fin n) K :=
      fun a => ∑ i : Fin n, MvPolynomial.C ((u i a) ^ p) * MvPolynomial.X i
    let killSet : z0 (MvPolynomial (Fin n) K) m n → Finset (Fin m) :=
      fun z => Finset.univ.filter fun a => z5 p D (h₀ : ℤ) (l a • z)
    let sizes : Finset ℕ := (Finset.range (m + 1)).filter fun k =>
      ∃ z, z28 p D (h₀ : ℤ) z ∧ ¬ z5 p D (h₀ : ℤ) z ∧ (killSet z).card = k
    have hsizes_ne : sizes.Nonempty := by
      rcases hh₀_nz with ⟨z₀, hz₀_cyc, hz₀_nb⟩
      refine ⟨(killSet z₀).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, z₀, hz₀_cyc, hz₀_nb, rfl⟩⟩
      have hle : (killSet z₀).card ≤ m :=
        (Finset.card_le_univ _).trans (by simp)
      omega
    let kmax : ℕ := sizes.max' hsizes_ne
    have hkmax_mem : kmax ∈ sizes := Finset.max'_mem sizes hsizes_ne
    obtain ⟨z, hz_cyc, hz_nb, hz_card⟩ := (Finset.mem_filter.mp hkmax_mem).2
    have hz_max : ∀ y, z28 p D (h₀ : ℤ) y → ¬ z5 p D (h₀ : ℤ) y →
        (killSet y).card ≤ (killSet z).card := by
      intro y hy_cyc hy_nb
      rw [hz_card]
      refine Finset.le_max' sizes (killSet y).card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, y, hy_cyc, hy_nb, rfl⟩)
      have hle : (killSet y).card ≤ m := (Finset.card_le_univ _).trans (by simp)
      omega
    let I : Finset (Fin m) := killSet z
    let S : Finset (Fin m) := Finset.univ \ I
    let W := z16 U S
    let r : ℕ := Module.finrank K W
    let lVec : Fin m → (Fin n → K) := fun a i => (u i a) ^ p
    let L_span : Submodule K (Fin n → K) := Submodule.span K (lVec '' (I : Set (Fin m)))
    have hdimL : Module.finrank K L_span = n - r := by
      let M_I : Matrix (Fin n) (Fin m) K :=
        Matrix.of fun i a => if a ∈ S then 0 else u i a
      have hnull := z38 (Matrix.of u) hli S
      simp only [Matrix.of_apply] at hnull
      have hrank_M_I : M_I.rank = n - r := by
        change Module.finrank K W + M_I.rank = n at hnull
        change M_I.rank = n - Module.finrank K W
        omega
      have : Fact p.Prime := ⟨hp⟩
      let frob : K →+* K :=
        { toFun := fun x => x ^ p
          map_one' := one_pow p
          map_mul' := fun x y => mul_pow x y p
          map_zero' := zero_pow hp.ne_zero
          map_add' := fun x y => add_pow_char x y p }
      have hrank_frob : (M_I.map frob).rank = n - r := by
        rw [z81 frob M_I, hrank_M_I]
      have hspan_eq : z11 (M_I.map frob)ᵀ = L_span := by
        apply le_antisymm
        · rw [z11, Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          change (fun i => frob (M_I i a)) ∈ L_span
          by_cases haS : a ∈ S
          · have h0 : (fun i => frob (M_I i a)) = 0 := by
              ext i; simp [M_I, haS]
            rw [h0]; exact L_span.zero_mem
          · have haI : a ∈ I := by
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
              exact not_not.mp haS
            have heq : (fun i => frob (M_I i a)) = lVec a := by
              ext i; simp [M_I, haS, frob, lVec]
            rw [heq]
            exact Submodule.subset_span ⟨a, haI, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨a, haI, rfl⟩
          have haS : a ∉ S := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
            exact haI
          have heq : lVec a = (fun i => ((M_I.map frob)ᵀ) a i) := by
            ext i; simp [M_I, haS, frob, lVec]
          rw [heq]
          exact Submodule.subset_span ⟨a, rfl⟩
      rw [← hspan_eq, z97, Matrix.rank_transpose, hrank_frob]
    have hr_le : r ≤ n := by
      have hle : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono (z118 U S)
      rw [hdimU] at hle
      exact hle
    let q : ℕ := n - r
    have hqr : q + r = n := Nat.sub_add_cancel hr_le
    obtain ⟨P, Q, hPQ, hQP, hP_mem, hP_span⟩ := z147 L_span
    have hP_mem' : ∀ k : Fin n, (k : ℕ) < q → (fun i => P k i) ∈ L_span := by
      intro k hk; exact hP_mem k (by rwa [hdimL])
    have hP_span' : ∀ v ∈ L_span, ∃ c : Fin n → K, (∀ k : Fin n, ¬ (k : ℕ) < q → c k = 0) ∧
        v = ∑ k : Fin n, c k • (fun i => P k i) := by
      intro v hv
      obtain ⟨c, hc0, hceq⟩ := hP_span v hv
      exact ⟨c, fun k hk => hc0 k (by rwa [hdimL]), hceq⟩
    let Φ₀ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
      z41 P Q hPQ hQP
    let e_qr : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K :=
      z17 K (finCongr hqr.symm)
    let Φ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K := Φ₀.trans e_qr
    let τ_Φ : Fin n → MvPolynomial (Fin (q + r)) K := fun i => Φ (MvPolynomial.X i)
    have hΦ_C : ∀ c : K, Φ (MvPolynomial.C c) = MvPolynomial.C c := by
      intro c; simp [Φ, Φ₀, e_qr]
    have hτ_Φ_homog : ∀ i : Fin n, z10 1 (τ_Φ i) := by
      intro i
      simp only [τ_Φ, Φ, Φ₀, e_qr, RingEquiv.trans_apply, z276,
        map_sum, map_mul, renameRingEquiv_C, z40]
      exact isPolyHomog_sum Finset.univ _ fun j _ => z278 _ _
    let D_Φ := z0.z2 p (fun i a => MvPolynomial.C (u i a)) τ_Φ
    have hu_Φ : (fun i a => Φ (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      funext i a; exact hΦ_C (u i a)
    let z_Φ : z0 (MvPolynomial (Fin (q + r)) K) m n := z0.z19 Φ.toRingHom z
    have hz_Φ_cyc : z28 p D_Φ (h₀ : ℤ) z_Φ := by
      have h1 := (z51 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := z)).mpr hz_cyc
      simpa only [hu_Φ] using h1
    have hz_Φ_nb : ¬ z5 p D_Φ (h₀ : ℤ) z_Φ := by
      intro hb
      apply hz_nb
      exact (z12 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := z)).mp (by simpa only [hu_Φ] using hb)
    have hvan_Φ : ∀ h' < (h₀ : ℤ), z8 p D_Φ h' := by
      intro h' hh'
      have h1 := (z20 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := h')).mpr (hh₀_min h' hh')
      simpa only [hu_Φ] using h1
    have hbdry_Φ_iff : ∀ f : MvPolynomial (Fin n) K,
        z5 p D_Φ (h₀ : ℤ) (Φ f • z_Φ) ↔ z5 p D (h₀ : ℤ) (f • z) := by
      intro f
      have h1 := z12 Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := f • z)
      rw [z0.z48] at h1
      have h2 : Φ.toRingHom f = Φ f := rfl
      rw [h2, hu_Φ] at h1
      exact h1
    have hL_span_kill : ∀ v ∈ L_span,
        z5 p D (h₀ : ℤ) ((∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i) • z) := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, haI, rfl⟩
        exact (Finset.mem_filter.mp haI).2
      · simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_smul]
        exact z5.zero
      · intro x y _ _ hx hy
        have hadd : (∑ i : Fin n, MvPolynomial.C ((x + y) i) * MvPolynomial.X i) =
            (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) +
            (∑ i : Fin n, MvPolynomial.C (y i) * MvPolynomial.X i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
        rw [hadd, add_smul]
        exact hx.add hy
      · intro c x _ hx
        have hsmul : (∑ i : Fin n, MvPolynomial.C ((c • x) i) * MvPolynomial.X i) =
            MvPolynomial.C c * (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
        rw [hsmul, mul_smul]
        exact hx.smul _
    have hkill_Φ : ∀ k : Fin (q + r), (k : ℕ) < q →
        z5 p D_Φ (h₀ : ℤ) ((MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) • z_Φ) := by
      intro k hk
      let k' : Fin n := finCongr hqr k
      have hk' : (k' : ℕ) < q := hk
      have hX_eq : (MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) =
          Φ (∑ i : Fin n, MvPolynomial.C (P k' i) * MvPolynomial.X i) := by
        simp only [Φ, RingEquiv.trans_apply, Φ₀, z120, e_qr, z40]
        congr 1
      rw [hX_eq, hbdry_Φ_iff]
      exact hL_span_kill (fun i => P k' i) (hP_mem' k' hk')
    have hdrop_I_zero : ∀ a ∈ I, z13 K q r (Φ (l a)) = 0 := by
      intro a haI
      have hmem : lVec a ∈ L_span := Submodule.subset_span ⟨a, haI, rfl⟩
      obtain ⟨c, hc0, hceq⟩ := hP_span' (lVec a) hmem
      have hla_eq : l a = ∑ k : Fin n, MvPolynomial.C (c k) *
          (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) := by
        simp only [l, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := congrFun hceq i
        simp only [lVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
      rw [hla_eq, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, map_mul, hΦ_C, z299]
      by_cases hkq : (k : ℕ) < q
      · have hΦk : Φ (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) =
            MvPolynomial.X (finCongr hqr.symm k) := by
          simp only [Φ, RingEquiv.trans_apply, Φ₀, z120, e_qr, z40]
        rw [hΦk, z236 K q r _ hkq, mul_zero]
      · rw [hc0 k hkq, map_zero, zero_mul]
    by_cases hS_empty : S = ∅
    ·
      have hr0 : r = 0 := by
        change Module.finrank K (z16 U S) = 0
        rw [hS_empty]
        have hbot : z16 U (∅ : Finset (Fin m)) = ⊥ := by
          ext v; simp only [Submodule.mem_bot]
          constructor
          · intro hv; ext a; exact hv.2 a (Finset.notMem_empty a)
          · rintro rfl; exact ⟨U.zero_mem, fun _ _ => rfl⟩
        rw [hbot, finrank_bot]
      have hqn : q = n := by omega
      obtain ⟨j₀, hz'_cyc, hz'_j, hz'_nb, hz'_kill⟩ :=
        z141 u τ_Φ hτ_Φ_homog hz_Φ_cyc hz_Φ_nb
      let z' := z75 j₀ z_Φ
      have hkill_z' : ∀ k : Fin (q + r), (k : ℕ) < q →
          z5 p D_Φ (h₀ : ℤ) ((MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) • z') := by
        intro k hk
        exact hz'_kill (MvPolynomial.X k) (z10.X k) (hkill_Φ k hk)
      obtain ⟨w_bar, hw_bar_cyc, hw_bar_j, hw_bar_ann⟩ :=
        z87 hp u q r j₀ τ_Φ hτ_Φ_homog (h₀ : ℤ) z'
          hz'_j hvan_Φ hz'_cyc hkill_z'
      have hw_bar_nb : ¬ z5 p
          (z0.z2 p (fun i a => MvPolynomial.C (u i a))
            (fun i => z13 K q r (τ_Φ i))) ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar := by
        have h1 := hw_bar_ann 1
        rw [map_one, one_smul, one_smul] at h1
        exact fun hb => hz'_nb (h1.mp hb)
      have hw_bar_ne : w_bar ≠ 0 := by
        intro h0
        apply hw_bar_nb
        rw [h0]
        exact z5.zero
      let e_r0 : MvPolynomial (Fin r) K ≃+* MvPolynomial (Fin 0) K :=
        z17 K (finCongr hr0)
      let w0 : z0 (MvPolynomial (Fin 0) K) m n := z0.z19 e_r0.toRingHom w_bar
      have hw0_ne : w0 ≠ 0 := by
        intro h0
        apply hw_bar_ne
        funext idx
        have hq := congrFun h0 idx
        simp only [w0, z0.z56, Pi.zero_apply] at hq
        exact e_r0.injective (by simpa using hq)
      have hw0_wt : z0.z6 p ((h₀ : ℤ) - (p : ℤ) * (n : ℤ)) w0 := by
        have h1 := z0.z47 e_r0.toRingHom hw_bar_cyc.1
        rwa [hqn] at h1
      have hw0_j : z108 (j₀ + n) w0 := by
        have h1 := z104 (finCongr hr0) hw_bar_j
        rwa [hqn] at h1
      have hj_le : j₀ + n ≤ n := (z220 hw0_j hw0_ne).1
      have hj0 : j₀ = 0 := by omega
      rw [hj0, zero_add] at hw0_j
      have hwt_ge : ((p : ℤ) - 2) * (n : ℤ) ≤ (h₀ : ℤ) - (p : ℤ) * (n : ℤ) :=
        z258 hw0_j hw0_wt hw0_ne
      have hBU_le : BU p U ≤ 2 * (p - 1) * n := by
        simpa only [hdimU] using BU_le_top p U
      have hBU_leZ : (BU p U : ℤ) ≤ 2 * ((p : ℤ) - 1) * (n : ℤ) := by
        have h1 : (BU p U : ℤ) ≤ ((2 * (p - 1) * n : ℕ) : ℤ) := by exact_mod_cast hBU_le
        have h2 : ((2 * (p - 1) * n : ℕ) : ℤ) = 2 * ((p : ℤ) - 1) * (n : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_le]; push_cast; ring
        linarith
      linarith
    ·
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨w_bar, hw_bar_cyc, hw_bar_ann⟩ :=
        z111 hp u q r τ_Φ (h₀ : ℤ) z_Φ hvan_Φ hz_Φ_cyc hkill_Φ
      let D_bar := z0.z2 p (fun i a => MvPolynomial.C (u i a))
        (fun i => z13 K q r (τ_Φ i))
      let f_orig : MvPolynomial (Fin n) K := ∏ a ∈ S, l a
      let f_bar : MvPolynomial (Fin r) K := z13 K q r (Φ f_orig)
      have hf_not_mem : ∀ k : ℕ, f_bar ^ k ∉ z265 p D_bar ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar := by
        intro k hk
        rw [z195] at hk
        have h1 : f_bar ^ k = z13 K q r (Φ (f_orig ^ k)) := by
          simp [f_bar]
        rw [h1, hw_bar_ann, hbdry_Φ_iff] at hk
        let L_list : List (Fin m) := (List.replicate k S.toList).flatten
        have hL_mem : ∀ a ∈ L_list, a ∈ S := by
          intro a ha
          simp only [L_list, List.mem_flatten, List.mem_replicate] at ha
          rcases ha with ⟨t, ⟨_, rfl⟩, hat⟩
          exact Finset.mem_toList.mp hat
        have hL_prod : (L_list.map l).prod = f_orig ^ k := by
          simp only [L_list, List.map_flatten, List.prod_flatten, List.map_replicate,
            List.prod_replicate]
          congr 1
          change (S.toList.map l).prod = ∏ a ∈ S, l a
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [← hL_prod] at hk
        obtain ⟨a₀, y, ha₀S, hy_cyc, hy_nb, hy_ann, ha₀_kill⟩ :=
          z229 D (h₀ : ℤ) l z hz_cyc hz_nb S L_list hL_mem hk
        have hsub : I ⊆ killSet y := by
          intro a haI
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ a, hy_ann (Finset.mem_filter.mp haI).2⟩
        have ha₀_not_I : a₀ ∉ I := (Finset.mem_sdiff.mp ha₀S).2
        have ha₀_in_y : a₀ ∈ killSet y := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_kill⟩
        have hssub : I ⊂ killSet y := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => ha₀_not_I (heq ▸ ha₀_in_y)⟩
        have hlt := Finset.card_lt_card hssub
        have hle : (killSet y).card ≤ I.card := hz_max y hy_cyc hy_nb
        omega
      obtain ⟨P, hP_prime, hAnn_le, hf_notP⟩ :=
        z189 (z265 p D_bar ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar) f_bar hf_not_mem
      have : P.IsPrime := hP_prime
      let _ : CharP (MvPolynomial (Fin r) K) p := z167
      have hres_nz := z292 hp hp2
        (fun i a => MvPolynomial.C (u i a)) (fun i => z13 K q r (τ_Φ i))
        ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar hw_bar_cyc P hAnn_le
      let L_res := IsLocalRing.ResidueField (Localization.AtPrime P)
      let ψ_res : MvPolynomial (Fin r) K →+* L_res :=
        (IsLocalRing.residue (Localization.AtPrime P)).comp
          (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P))
      let L' : Type u := AlgebraicClosure L_res
      let ι_alg : L_res →+* L' := algebraMap L_res L'
      let ψ_r : MvPolynomial (Fin r) K →+* L' := ι_alg.comp ψ_res
      let ψ_full : MvPolynomial (Fin n) K →+* L' :=
        ψ_r.comp ((z13 K q r).comp Φ.toRingHom)
      let φ_K : K →+* L' := ψ_full.comp MvPolynomial.C
      let u_ext : Fin n → Fin m → L' := fun i a => φ_K (u i a)
      let lam : Fin n → L' := fun i => ψ_full (MvPolynomial.X i)
      let _ : CharP L' p :=
        ⟨fun k => by
          rw [← map_natCast φ_K, map_eq_zero_iff φ_K φ_K.injective, CharP.cast_eq_zero_iff K p k]⟩
      have hL'_nz : z55 p (z0.z2 p u_ext lam)
          ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) := by
        have h1 := z208 ι_alg hres_nz
        have hu_eq : (fun i a => ι_alg (ψ_res (MvPolynomial.C (u i a)))) = u_ext := by
          ext i a
          simp only [u_ext, φ_K, ψ_full, ψ_r, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, hΦ_C, z299]
        have hτ_eq : (fun i => ι_alg (ψ_res (z13 K q r (τ_Φ i)))) = lam := by
          ext i; rfl
        rwa [hu_eq, hτ_eq] at h1
      have hψ_I : ∀ a ∈ I, ψ_full (l a) = 0 := by
        intro a haI
        simp only [ψ_full, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          hdrop_I_zero a haI, map_zero]
      have hψ_f_ne : ψ_full f_orig ≠ 0 := by
        change ι_alg (ψ_res f_bar) ≠ 0
        intro h0
        have hres0 : ψ_res f_bar = 0 := ι_alg.injective (by rwa [map_zero])
        have hmem_max : algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P) f_bar ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
          (IsLocalRing.residue_eq_zero_iff _).mp hres0
        have hnot_unit : ¬ IsUnit (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P) f_bar) :=
          (IsLocalRing.mem_maximalIdeal _).mp hmem_max
        exact hnot_unit (IsLocalization.map_units (Localization.AtPrime P) (⟨f_bar, hf_notP⟩ : P.primeCompl))
      have hψ_S : ∀ a ∈ S, ψ_full (l a) ≠ 0 := by
        intro a haS h0
        apply hψ_f_ne
        simp only [f_orig, map_prod]
        exact Finset.prod_eq_zero haS h0
      have hroot : ∀ i : Fin n, ∃ β : L', β ^ p = lam i :=
        fun i => z209 hp (lam i)
      let β : Fin n → L' := fun i => Classical.choose (hroot i)
      have hβ_pow : ∀ i : Fin n, (β i) ^ p = lam i :=
        fun i => Classical.choose_spec (hroot i)
      let L_vec : Fin m → L' := fun a => ∑ i : Fin n, β i * u_ext i a
      have hL_pow : ∀ a : Fin m, (L_vec a) ^ p = ψ_full (l a) := by
        intro a
        rw [show L_vec a = ∑ i : Fin n, β i * u_ext i a from rfl, z282 hp]
        simp only [l, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, hβ_pow i, mul_comm]
        rfl
      have hS_eq : S = vecSupp L_vec := by
        ext a
        simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro haS h0
          apply hψ_S a haS
          rw [← hL_pow a, h0, zero_pow hp.ne_zero]
        · intro hne
          by_contra haS
          have haI : a ∈ I := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
            exact not_not.mp haS
          have hpow0 : (L_vec a) ^ p = 0 := by rw [hL_pow a, hψ_I a haI]
          exact hne (eq_zero_of_pow_eq_zero hpow0)
      have hβ_ne : ∃ i : Fin n, β i ≠ 0 := by
        rcases hS_ne with ⟨a, haS⟩
        rw [hS_eq, vecSupp, Finset.mem_filter] at haS
        by_contra hall
        push_neg at hall
        apply haS.2
        simp [L_vec, hall]
      have hu_ext_li : LinearIndependent L' u_ext := by
        have h1 := z114 φ_K (Matrix.of u) hli
        simpa only [Matrix.map_apply, Matrix.of_apply] using h1
      have hr_ext : r = Module.finrank L' (z16 (z11 (Matrix.of u_ext)) S) := by
        have h1 := z38 (Matrix.of u) hli S
        have h2 := z38 (Matrix.of u_ext) hu_ext_li S
        simp only [Matrix.of_apply] at h1 h2
        have hM_eq : (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : L') else u_ext i a) =
            (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K) else u i a).map φ_K := by
          ext i a; simp only [Matrix.of_apply, Matrix.map_apply, u_ext]; split_ifs <;> simp
        rw [hM_eq, z81] at h2
        change Module.finrank K (z16 (z11 (Matrix.of u)) S) = _
        omega
      have hr_pos : 1 ≤ r := by
        have hL_mem : L_vec ∈ z16 (z11 (Matrix.of u_ext)) S := by
          refine ⟨?_, fun a haS => ?_⟩
          · have hlin : L_vec = ∑ i : Fin n, β i • u_ext i := by
              ext a; simp [L_vec]
            rw [hlin]
            exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          · by_contra hne
            exact haS (hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        have hL_ne0 : L_vec ≠ 0 := by
          rcases hS_ne with ⟨a, haS⟩
          rw [hS_eq, vecSupp, Finset.mem_filter] at haS
          intro h0; exact haS.2 (congrFun h0 a)
        have hne_bot : z16 (z11 (Matrix.of u_ext)) S ≠ ⊥ := by
          intro hbot; rw [hbot, Submodule.mem_bot] at hL_mem; exact hL_ne0 hL_mem
        have hne0 : Module.finrank L' (z16 (z11 (Matrix.of u_ext)) S) ≠ 0 :=
          fun hz => hne_bot (Submodule.finrank_eq_zero.mp hz)
        omega
      let m' : ℕ := Fintype.card {a : Fin m // a ∉ S}
      let eI : Fin m' ≃ {a : Fin m // a ∉ S} := (Fintype.equivFin {a : Fin m // a ∉ S}).symm
      let projI : (Fin m → L') →ₗ[L'] (Fin m' → L') :=
        { toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let U_ext := z11 (Matrix.of u_ext)
      let U' := Submodule.map projI U_ext
      have hdimU_ext : Module.finrank L' U_ext = n := by
        rw [show U_ext = Submodule.span L' (Set.range u_ext) from rfl,
            finrank_span_eq_card hu_ext_li, Fintype.card_fin]
      have hdimU' : Module.finrank L' U' = n - r := by
        let g : U_ext →ₗ[L'] (Fin m' → L') := projI.domRestrict U_ext
        have hrg : LinearMap.range g = U' := by
          ext v; simp [g, U', Submodule.mem_map]
        have hkg : Submodule.map U_ext.subtype (LinearMap.ker g) = z16 U_ext S := by
          ext v
          simp only [Submodule.mem_map, LinearMap.mem_ker, g, LinearMap.domRestrict_apply,
            Submodule.coe_subtype]
          constructor
          · rintro ⟨⟨w, hwU⟩, hw0, rfl⟩
            refine ⟨hwU, fun a ha => ?_⟩
            have := congrFun hw0 (eI.symm ⟨a, ha⟩)
            simpa [projI] using this
          · intro ⟨hwU, hwS⟩
            refine ⟨⟨v, hwU⟩, ?_, rfl⟩
            ext j; exact hwS (eI j).1 (eI j).2
        have hfin_k : Module.finrank L' (LinearMap.ker g) = Module.finrank L' (z16 U_ext S) := by
          rw [← hkg]
          have hdom : LinearMap.range (U_ext.subtype.domRestrict (LinearMap.ker g)) =
              Submodule.map U_ext.subtype (LinearMap.ker g) := by
            ext v; simp [Submodule.mem_map]
          rw [← hdom]
          exact (LinearEquiv.ofInjective (U_ext.subtype.domRestrict (LinearMap.ker g))
            (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
        have hnull := LinearMap.finrank_range_add_finrank_ker g
        rw [hrg, hfin_k, ← hr_ext, hdimU_ext] at hnull
        omega
      let bU' : Module.Basis (Fin (n - r)) L' U' := Module.finBasisOfFinrankEq L' U' hdimU'
      let u' : Fin (n - r) → Fin m' → L' := fun k => (bU' k : Fin m' → L')
      have hu'_li : LinearIndependent L' u' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsub : ∑ k : Fin (n - r), c k • bU' k = 0 :=
          Subtype.ext (by simpa [Submodule.coe_sum, u'] using hc)
        exact Fintype.linearIndependent_iff.mp bU'.linearIndependent c hsub
      have hu'_span : z11 (Matrix.of u') = U' := by
        apply le_antisymm
        · rw [z11, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact (bU' k).2
        · intro v hv
          have hr := congrArg Subtype.val (bU'.sum_repr ⟨v, hv⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul] at hr
          rw [← hr]
          exact Submodule.sum_mem _ fun k _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hnr_lt : n - r < n := by omega
      have hIH_C0 := (ih (n - r) hnr_lt u' hu'_li).2
      have hL6 := lemma6_fiber hp hp2 u_ext hu_ext_li β hβ_ne S hS_eq hr_ext eI u' hu'_li hu'_span
        ((BU p (z11 (Matrix.of u')) : ℤ) - (p : ℤ) * ((n - r : ℕ) : ℤ)) hIH_C0
      have hL'_nz' : z55 p (z0.z2 p u_ext (fun i => (β i) ^ p))
          ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) := by
        have hlam_eq : (fun i => (β i) ^ p) = lam := funext hβ_pow
        rwa [hlam_eq]
      have hge : (S.card : ℤ) + ((BU p (z11 (Matrix.of u')) : ℤ) - (p : ℤ) * ((n - r : ℕ) : ℤ)) ≤
          (h₀ : ℤ) - (p : ℤ) * (q : ℤ) := by
        by_contra hlt
        push_neg at hlt
        exact (z78 _ _ _).mpr hL'_nz' (hL6 _ hlt)
      have hBU_ext : BU p U_ext = BU p U := by
        have hM : Matrix.of u_ext = (Matrix.of u).map φ_K := rfl
        rw [show U_ext = z11 (Matrix.of u_ext) from rfl, hM]
        exact z303 φ_K p (Matrix.of u) hli
      have hBU_le : BU p U ≤ S.card + BU p (z11 (Matrix.of u')) := by
        rw [← hBU_ext]
        exact z245 u_ext hu_ext_li S hr_ext eI u' hu'_li hu'_span
      have hBU_leZ : (BU p U : ℤ) ≤ (S.card : ℤ) + (BU p (z11 (Matrix.of u')) : ℤ) := by
        exact_mod_cast hBU_le
      have hq_eq : ((n - r : ℕ) : ℤ) = (q : ℤ) := rfl
      rw [hq_eq] at hge
      linarith
  exact ⟨hPart1, z262 hp u (BU p (z11 (Matrix.of u)) : ℤ) hPart1⟩

section ProdPow
def prodPow (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ} (u : Fin n → Fin m → R) :
    z1 R m :=
  ∏ i : Fin n, (z1.z3 (u i)) ^ (p - 1)
lemma z1.z14.prod {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) (f : ι → z1 R m)
    (hf : ∀ i ∈ s, z1.z14 (e i) (f i)) :
    z1.z14 (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact z1.z14.one
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
lemma prodPow_isHomog (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ} (u : Fin n → Fin m → R) :
    (prodPow p u).z14 (n * (p - 1)) := by
  have h := z1.z14.prod Finset.univ (fun _ : Fin n => (p - 1) * 1)
    (fun i : Fin n => (z1.z3 (u i)) ^ (p - 1))
    (fun i _ => (z1.z14.z3 (u i)).pow (p - 1))
  simpa [prodPow] using h
end ProdPow
section TargetPoly
def z140 (q : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) : MvPolynomial (Fin m) R :=
  ∏ i : Fin n, (∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j) ^ q
def z112 (q : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) : MvPolynomial (Fin m) R :=
  ∏ i : Fin n,
    (1 - (∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j - MvPolynomial.C (y i)) ^ q)
lemma z238 (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) :
    z1.toSqZero (z140 (p - 1) u) = prodPow p u := by
  simp only [z140, prodPow, map_prod, map_pow, z1.toSqZero_linForm]
lemma z192 (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (J : Finset (Fin m)) :
    (z140 (p - 1) u).coeff (z1.sqfreeDeg J) = (prodPow p u).coeff J := by
  rw [← z1.z203, z238]
private lemma z159 {R : Type*} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin m) R} {d : Fin m →₀ ℕ}
    (h : f.totalDegree < d.sum fun _ k => k) : f.coeff d = 0 := by
  by_contra hne
  have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : d.sum (fun _ k => k) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) hmem
  omega
private lemma z286 {R : Type*} [CommRing R] {m : ℕ}
    (a b : MvPolynomial (Fin m) R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add a (-b)).trans ?_
  have hneg : (-b).totalDegree ≤ b.totalDegree := by
    apply MvPolynomial.totalDegree_le_of_support_subset
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    simpa using hd
  exact max_le_max_left _ hneg
private lemma z237 {R : Type*} [CommRing R] {m : ℕ}
    (r : R) (j : Fin m) :
    (MvPolynomial.C r * MvPolynomial.X j : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hX : (MvPolynomial.X j : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    simp
  exact hX
private lemma z73 {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) :
    (∑ j : Fin m, MvPolynomial.C (v j) * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro j _
  exact z237 (v j) j
private lemma z166 {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    {q : ℕ} (hq : 1 ≤ q) (s : Finset ι)
    (H E : ι → MvPolynomial (Fin m) R)
    (hH : ∀ i ∈ s, (H i).totalDegree ≤ q)
    (hE : ∀ i ∈ s, (E i).totalDegree ≤ q - 1) :
    (∏ i ∈ s, (H i + E i)).totalDegree ≤ s.card * q ∧
    (∏ i ∈ s, H i).totalDegree ≤ s.card * q ∧
    ∀ d : Fin m →₀ ℕ, s.card * q ≤ (d.sum fun _ k => k) →
      (∏ i ∈ s, (H i + E i)).coeff d = (∏ i ∈ s, H i).coeff d := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_, ?_⟩
      · simp [MvPolynomial.totalDegree_one]
      · simp [MvPolynomial.totalDegree_one]
      · intro d _; simp
  | insert a s ha ih =>
      have hH' : ∀ i ∈ s, (H i).totalDegree ≤ q :=
        fun i hi => hH i (Finset.mem_insert_of_mem hi)
      have hE' : ∀ i ∈ s, (E i).totalDegree ≤ q - 1 :=
        fun i hi => hE i (Finset.mem_insert_of_mem hi)
      obtain ⟨hdegP, hdegQ, hcoeff⟩ := ih hH' hE'
      have hHa : (H a).totalDegree ≤ q := hH a (Finset.mem_insert_self a s)
      have hEa : (E a).totalDegree ≤ q - 1 := hE a (Finset.mem_insert_self a s)
      have hHEa : (H a + E a).totalDegree ≤ q := by
        refine (MvPolynomial.totalDegree_add _ _).trans ?_
        exact max_le hHa (by omega)
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul,
          Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨?_, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · intro d hd
        set P := ∏ i ∈ s, (H i + E i)
        set Q := ∏ i ∈ s, H i
        rw [add_mul]
        have hEP_deg : (E a * P).totalDegree < d.sum fun _ k => k := by
          have h1 := MvPolynomial.totalDegree_mul (E a) P
          omega
        have hEP0 : (E a * P).coeff d = 0 := z159 hEP_deg
        have hadd : (H a * P + E a * P).coeff d = (H a * P).coeff d + (E a * P).coeff d :=
          congrArg (fun f => f d) (AddMonoidAlgebra.coeff_add (H a * P) (E a * P))
        rw [hadd, hEP0, add_zero]
        have hdiff0 : (H a * (P - Q)).coeff d = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxadd : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hsum : (x.1.sum fun _ k => k) + (x.2.sum fun _ k => k) = d.sum fun _ k => k := by
            rw [← hxadd]
            exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
          by_cases h1 : (H a).coeff x.1 = 0
          · rw [h1, zero_mul]
          · have hmem1 : x.1 ∈ (H a).support := MvPolynomial.mem_support_iff.mpr h1
            have hle1 : (x.1.sum fun _ k => k) ≤ (H a).totalDegree :=
              Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ k => k) hmem1
            have hge2 : s.card * q ≤ x.2.sum fun _ k => k := by omega
            have hPQ : (P - Q).coeff x.2 = 0 := by
              rw [MvPolynomial.coeff_sub, hcoeff x.2 hge2, sub_self]
            rw [hPQ, mul_zero]
        have hsub : (H a * P).coeff d - (H a * Q).coeff d = 0 := by
          rw [← MvPolynomial.coeff_sub, ← mul_sub, hdiff0]
        exact sub_eq_zero.mp hsub
private lemma z295 {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) (r : R) :
    let L : MvPolynomial (Fin m) R := ∑ j : Fin m, MvPolynomial.C (v j) * MvPolynomial.X j
    ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L - MvPolynomial.C r) ^ q) = (-(L ^ q)) + E := by
  intro L
  let E : MvPolynomial (Fin m) R :=
    1 - ∑ k ∈ Finset.range q,
      L ^ k * (MvPolynomial.C (-r)) ^ (q - k) * ((q.choose k : ℕ) : MvPolynomial (Fin m) R)
  refine ⟨E, ?_, ?_⟩
  · refine (z286 _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_one]; omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro k hk
      have hklt : k < q := Finset.mem_range.mp hk
      have h1 : (L ^ k).totalDegree ≤ k := by
        refine (MvPolynomial.totalDegree_pow L k).trans ?_
        have hL := z73 v
        calc k * L.totalDegree ≤ k * 1 := Nat.mul_le_mul_left k hL
          _ = k := mul_one k
      have h2 : ((MvPolynomial.C (-r) : MvPolynomial (Fin m) R) ^ (q - k)).totalDegree = 0 := by
        rw [← map_pow, MvPolynomial.totalDegree_C]
      have h3 : (((q.choose k : ℕ) : MvPolynomial (Fin m) R)).totalDegree = 0 := by
        have : (((q.choose k : ℕ) : MvPolynomial (Fin m) R)) = MvPolynomial.C (q.choose k : R) := by
          simp
        rw [this, MvPolynomial.totalDegree_C]
      have hm1 := MvPolynomial.totalDegree_mul (L ^ k * (MvPolynomial.C (-r)) ^ (q - k))
        ((q.choose k : ℕ) : MvPolynomial (Fin m) R)
      have hm2 := MvPolynomial.totalDegree_mul (L ^ k) ((MvPolynomial.C (-r)) ^ (q - k))
      omega
  · have hpow : (L - MvPolynomial.C r) ^ q =
        (∑ k ∈ Finset.range q,
          L ^ k * (MvPolynomial.C (-r)) ^ (q - k) * ((q.choose k : ℕ) : MvPolynomial (Fin m) R)) +
          L ^ q := by
      have hsub : L - MvPolynomial.C r = L + MvPolynomial.C (-r) := by
        rw [map_neg, sub_eq_add_neg]
      rw [hsub, add_pow, Finset.sum_range_succ]
      simp
    rw [hpow]
    dsimp only [E]
    ring
lemma z204 {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) :
    (z112 q u y).totalDegree ≤ n * q := by
  let L : Fin n → MvPolynomial (Fin m) R :=
    fun i => ∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j
  have hex : ∀ i : Fin n, ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L i - MvPolynomial.C (y i)) ^ q) = (-(L i ^ q)) + E :=
    fun i => z295 hq (u i) (y i)
  choose E hEdeg hEeq using hex
  have hHdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (-(L i ^ q)).totalDegree ≤ q := by
    intro i _
    have hneg : (-(L i ^ q)).totalDegree ≤ (L i ^ q).totalDegree := by
      apply MvPolynomial.totalDegree_le_of_support_subset
      intro d hd
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      simpa using hd
    refine hneg.trans ((MvPolynomial.totalDegree_pow (L i) q).trans ?_)
    have hL := z73 (u i)
    calc q * (L i).totalDegree ≤ q * 1 := Nat.mul_le_mul_left q hL
      _ = q := mul_one q
  have hmain := z166 hq (Finset.univ : Finset (Fin n))
    (fun i => -(L i ^ q)) E hHdeg (fun i _ => hEdeg i)
  have hprod_eq : z112 q u y = ∏ i : Fin n, (-(L i ^ q) + E i) := by
    unfold z112
    refine Finset.prod_congr rfl fun i _ => hEeq i
  rw [hprod_eq]
  simpa using hmain.1
lemma z266 {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) {d : Fin m →₀ ℕ}
    (hd : n * q ≤ d.sum fun _ k => k) :
    (z112 q u y).coeff d = (-1 : R) ^ n * (z140 q u).coeff d := by
  let L : Fin n → MvPolynomial (Fin m) R :=
    fun i => ∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j
  have hex : ∀ i : Fin n, ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L i - MvPolynomial.C (y i)) ^ q) = (-(L i ^ q)) + E :=
    fun i => z295 hq (u i) (y i)
  choose E hEdeg hEeq using hex
  have hHdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (-(L i ^ q)).totalDegree ≤ q := by
    intro i _
    have hneg : (-(L i ^ q)).totalDegree ≤ (L i ^ q).totalDegree := by
      apply MvPolynomial.totalDegree_le_of_support_subset
      intro e he
      rw [MvPolynomial.mem_support_iff] at he ⊢
      simpa using he
    refine hneg.trans ((MvPolynomial.totalDegree_pow (L i) q).trans ?_)
    have hL := z73 (u i)
    calc q * (L i).totalDegree ≤ q * 1 := Nat.mul_le_mul_left q hL
      _ = q := mul_one q
  have hmain := z166 hq (Finset.univ : Finset (Fin n))
    (fun i => -(L i ^ q)) E hHdeg (fun i _ => hEdeg i)
  have hprod_eq : z112 q u y = ∏ i : Fin n, (-(L i ^ q) + E i) := by
    unfold z112
    refine Finset.prod_congr rfl fun i _ => hEeq i
  have hcard : (Finset.univ : Finset (Fin n)).card * q ≤ d.sum fun _ k => k := by
    simpa using hd
  rw [hprod_eq, hmain.2.2 d hcard]
  have hneg_prod : (∏ i : Fin n, -(L i ^ q)) =
      MvPolynomial.C ((-1 : R) ^ n) * z140 q u := by
    have h1 : (∏ i : Fin n, -(L i ^ q)) =
        ∏ i : Fin n, ((-1 : MvPolynomial (Fin m) R) * L i ^ q) := by
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hC : ((-1 : MvPolynomial (Fin m) R) ^ n) = MvPolynomial.C ((-1 : R) ^ n) := by
      simp
    rw [hC]
    rfl
  rw [hneg_prod, MvPolynomial.coeff_C_mul]
lemma z170 {p n m : ℕ} [Fact p.Prime]
    (v : Fin m → (Fin n → ZMod p)) (y : Fin n → ZMod p) (x : Fin m → ZMod p)
    (heval : MvPolynomial.eval x (z112 (p - 1) (fun i j => v j i) y) ≠ 0) :
    ∑ j : Fin m, x j • v j = y := by
  ext i
  have hi : MvPolynomial.eval x
      (1 - (∑ j : Fin m, MvPolynomial.C (v j i) * MvPolynomial.X j - MvPolynomial.C (y i)) ^
        (p - 1)) ≠ 0 := by
    intro h0
    apply heval
    unfold z112
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  simp only [map_sub, map_one, map_pow, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X] at hi
  set z : ZMod p := (∑ j : Fin m, v j i * x j) - y i
  have hz : z = 0 := by
    by_contra hzne
    have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hzne
    exact hi (by rw [hflt, sub_self])
  have heq : ∑ j : Fin m, v j i * x j = y i := sub_eq_zero.mp hz
  rw [← heq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm (x j) (v j i)
end TargetPoly
section Section2
private lemma z226 {R : Type*} [CommRing R] {α : Type*} (A : Finset α) :
    ∑ K ∈ A.powerset, (-1 : R) ^ (A.card - K.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
      rw [if_neg (Finset.insert_ne_empty a s)]
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun K hK => ?_
          have hKsub : K ⊆ s := Finset.mem_powerset.mp hK
          have haK : a ∉ K := fun h => ha (hKsub h)
          have hKle : K.card ≤ s.card := Finset.card_le_card hKsub
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haK]
          have h1 : s.card + 1 - K.card = (s.card - K.card) + 1 := by omega
          have h2 : s.card + 1 - (K.card + 1) = s.card - K.card := by omega
          rw [h1, h2, pow_succ]
          ring
        · intro K₁ hK₁ K₂ hK₂ heq
          have ha₁ : a ∉ K₁ := fun h => ha (Finset.mem_powerset.mp hK₁ h)
          have ha₂ : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha₁, ha₂]
          · have hmem := Finset.ext_iff.mp heq x
            simpa [Finset.mem_insert, hxa] using hmem
      · rw [Finset.disjoint_left]
        intro K hK1 hK2
        rcases Finset.mem_image.mp hK2 with ⟨K', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self a K'))
private lemma z288 {R : Type*} [CommRing R] {m : ℕ}
    (e : Fin m →₀ ℕ) (I : Finset (Fin m)) :
    (∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
      if e.support ⊆ I then 1 else 0 := by
  by_cases hsub : e.support ⊆ I
  · rw [if_pos hsub]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [if_pos (hsub hj), one_pow]
  · rw [if_neg hsub]
    rw [Finset.not_subset] at hsub
    obtain ⟨j, hj_supp, hjI⟩ := hsub
    refine Finset.prod_eq_zero hj_supp ?_
    rw [if_neg hjI]
    exact zero_pow (Finsupp.mem_support_iff.mp hj_supp)
private lemma z211 {R : Type*} [CommRing R] {m : ℕ}
    (J : Finset (Fin m)) (e : Fin m →₀ ℕ) :
    ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) *
        (∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
      if e.support = J then 1 else 0 := by
  simp_rw [z288]
  by_cases hsub : e.support ⊆ J
  · have hsum :
        ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) * (if e.support ⊆ I then (1 : R) else 0) =
        ∑ K ∈ (J \ e.support).powerset, (-1 : R) ^ ((J \ e.support).card - K.card) := by
      have h1 :
          ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) * (if e.support ⊆ I then (1 : R) else 0) =
          ∑ I ∈ J.powerset.filter (fun I => e.support ⊆ I), (-1 : R) ^ (J.card - I.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        split_ifs <;> simp
      rw [h1]
      refine Finset.sum_nbij' (fun I => I \ e.support) (fun K => e.support ∪ K)
        ?_ ?_ ?_ ?_ ?_
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hIJ, _⟩
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hIJ) (Finset.Subset.refl _))
      · intro K hK
        have hKsub : K ⊆ J \ e.support := Finset.mem_powerset.mp hK
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
        exact Finset.union_subset hsub (hKsub.trans Finset.sdiff_subset)
      · intro I hI
        exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2
      · intro K hK
        have hdisj : Disjoint e.support K :=
          Disjoint.mono_right (Finset.mem_powerset.mp hK) disjoint_sdiff_self_right
        exact Finset.union_sdiff_cancel_left hdisj
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hIJ, heI⟩
        have hIJ' : I ⊆ J := Finset.mem_powerset.mp hIJ
        have hc1 := Finset.card_sdiff_add_card_eq_card hsub
        have hc2 := Finset.card_sdiff_add_card_eq_card heI
        have hcard_eq : J.card - I.card = (J \ e.support).card - (I \ e.support).card := by omega
        rw [hcard_eq]
    rw [hsum, z226]
    by_cases heq : e.support = J
    · have hemp : J \ e.support = ∅ := by rw [heq, Finset.sdiff_self]
      rw [if_pos hemp, if_pos heq]
    · have hne : J \ e.support ≠ ∅ := by
        intro hemp
        exact heq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      rw [if_neg hne, if_neg heq]
  · have hne : e.support ≠ J := fun h => hsub (h ▸ Finset.Subset.refl J)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hnot : ¬ e.support ⊆ I := fun h => hsub (h.trans (Finset.mem_powerset.mp hI))
    rw [if_neg hnot, mul_zero]
lemma z181 {R : Type*} [CommRing R] {m : ℕ}
    (J : Finset (Fin m)) (P : MvPolynomial (Fin m) R) (hdeg : P.totalDegree ≤ J.card) :
    ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) *
        MvPolynomial.eval (fun j => if j ∈ I then (1 : R) else 0) P =
      P.coeff (z1.sqfreeDeg J) := by
  have heval : ∀ I : Finset (Fin m),
      MvPolynomial.eval (fun j => if j ∈ I then (1 : R) else 0) P =
        ∑ e ∈ P.support, P.coeff e *
          ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j) := by
    intro I
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    symm
    refine Finset.prod_subset (Finset.subset_univ e.support) fun j _ hj => ?_
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ P.support,
      ∑ I ∈ J.powerset,
          (-1 : R) ^ (J.card - I.card) *
            (P.coeff e * ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
        if e = z1.sqfreeDeg J then P.coeff e else 0 := by
    intro e he
    have hpull :
        ∑ I ∈ J.powerset,
            (-1 : R) ^ (J.card - I.card) *
              (P.coeff e * ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
          P.coeff e * ∑ I ∈ J.powerset,
            (-1 : R) ^ (J.card - I.card) *
              ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hpull, z211]
    have hle : (e.sum fun _ k => k) ≤ J.card :=
      (Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he).trans hdeg
    by_cases heq : e = z1.sqfreeDeg J
    · subst heq
      have hsupp : (z1.sqfreeDeg J).support = J := by
        ext j; simp [Finsupp.mem_support_iff, z1.z71]
      rw [if_pos hsupp, if_pos rfl, mul_one]
    · rw [if_neg heq]
      by_cases hsupp : e.support = J
      · exfalso
        apply heq
        have hsum_le : ∑ j ∈ e.support, e j ≤ ∑ _j ∈ e.support, (1 : ℕ) := by
          simpa [Finsupp.sum, hsupp] using hle
        have h1_le : ∀ j ∈ e.support, 1 ≤ e j := fun j hj =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hsum_ge : ∑ _j ∈ e.support, (1 : ℕ) ≤ ∑ j ∈ e.support, e j :=
          Finset.sum_le_sum h1_le
        have hsum_eq : ∑ j ∈ e.support, e j = ∑ _j ∈ e.support, (1 : ℕ) :=
          le_antisymm hsum_le hsum_ge
        have hall1 : ∀ j ∈ e.support, e j = 1 := by
          intro j hj
          have hlt_false : ¬ (1 < e j) := by
            intro hlt
            have hstrict : ∑ _k ∈ e.support, (1 : ℕ) < ∑ k ∈ e.support, e k :=
              Finset.sum_lt_sum h1_le ⟨j, hj, hlt⟩
            omega
          have := h1_le j hj
          omega
        ext j
        rw [z1.z71, ← hsupp]
        by_cases hj : j ∈ e.support
        · rw [if_pos hj, hall1 j hj]
        · rw [if_neg hj]
          exact Finsupp.notMem_support_iff.mp hj
      · rw [if_neg hsupp, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : z1.sqfreeDeg J ∈ P.support
  · rw [Finset.sum_eq_single (z1.sqfreeDeg J)]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro e he
      have hne : e ≠ z1.sqfreeDeg J := fun h => hmem (h ▸ he)
      simp [hne]
theorem z164 {p n m : ℕ} (hp : p.Prime)
    (v : Fin m → (Fin n → ZMod p))
    (hprod : prodPow p (fun i j => v j i) ≠ 0) :
    ∀ y : Fin n → ZMod p, ∃ I : Finset (Fin m), ∑ j ∈ I, v j = y := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hex : ∃ J : Finset (Fin m), (prodPow p (fun i j => v j i)).coeff J ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hprod
    apply z1.ext; intro S
    exact hall S
  obtain ⟨J, hJne⟩ := hex
  have hJcard : J.card = n * (p - 1) := by
    by_contra hne
    exact hJne (prodPow_isHomog p (fun i j => v j i) J hne)
  intro y
  let u : Fin n → Fin m → ZMod p := fun i j => v j i
  let Fy : MvPolynomial (Fin m) (ZMod p) := z112 (p - 1) u y
  have hdeg : Fy.totalDegree ≤ J.card := by
    rw [hJcard]
    exact z204 hq u y
  have hsum_deg : (z1.sqfreeDeg J).sum (fun _ k => k) = J.card := by
    have hsupp : (z1.sqfreeDeg J).support = J := by
      ext j; simp [Finsupp.mem_support_iff, z1.z71]
    rw [Finsupp.sum, hsupp]
    have h1 : ∀ j ∈ J, z1.sqfreeDeg J j = 1 := fun j hj => by
      rw [z1.z71, if_pos hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcoeff_ne : Fy.coeff (z1.sqfreeDeg J) ≠ 0 := by
    have htop := z266 hq u y (d := z1.sqfreeDeg J) (by omega)
    rw [htop, z192]
    refine mul_ne_zero (pow_ne_zero n ?_) hJne
    exact neg_ne_zero.mpr one_ne_zero
  have halt := z181 J Fy hdeg
  have hexI : ∃ I ∈ J.powerset,
      MvPolynomial.eval (fun j => if j ∈ I then (1 : ZMod p) else 0) Fy ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hzero : Fy.coeff (z1.sqfreeDeg J) = 0 := by
      rw [← halt]
      refine Finset.sum_eq_zero fun I hI => ?_
      rw [hall I hI, mul_zero]
    exact hcoeff_ne hzero
  obtain ⟨I, _, hIeval⟩ := hexI
  refine ⟨I, ?_⟩
  have hv_eq := z170 v y
    (fun j => if j ∈ I then (1 : ZMod p) else 0) (by simpa [Fy, u] using hIeval)
  rw [← hv_eq]
  have hf : Finset.univ.filter (fun j : Fin m => j ∈ I) = I := by ext j; simp
  calc ∑ j ∈ I, v j = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∈ I), v j := by rw [hf]
    _ = ∑ j : Fin m, if j ∈ I then v j else 0 := Finset.sum_filter _ _
    _ = ∑ j : Fin m, (if j ∈ I then (1 : ZMod p) else 0) • v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
end Section2
section SupportBridge
lemma z153 {F : Type*} [Field F] {n : ℕ}
    (b : Fin n → (Fin n → F)) (hb : LinearIndependent F b)
    (V : Submodule F (Fin n → F)) :
    Module.finrank F V ≤
      (Finset.univ.filter fun i : Fin n => ∃ v ∈ V, ∑ t : Fin n, v t * b i t ≠ 0).card := by
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => ∃ v ∈ V, ∑ t : Fin n, v t * b i t ≠ 0
  let φ : (Fin n → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v i => ∑ t : Fin n, v t * b i t
      map_add' := fun u v => by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  have hspan : Submodule.span F (Set.range b) = ⊤ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [eq_top_iff]
      intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      exact Submodule.zero_mem _
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hcard : Fintype.card (Fin n) = Module.finrank F (Fin n → F) := by
        rw [Fintype.card_fin, Module.finrank_fin_fun]
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
        (basisOfLinearIndependentOfCardEqFinrank hb hcard).span_eq
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext s
    have hs : (Pi.single s (1 : F) : Fin n → F) ∈ Submodule.span F (Set.range b) :=
      hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hs
    obtain ⟨c, hc⟩ := hs
    have h1 : v s = ∑ t : Fin n, v t * (Pi.single s (1 : F) : Fin n → F) t := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [Pi.single_eq_of_ne hts]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [h1, ← hc]
    calc
      ∑ t : Fin n, v t * (∑ i : Fin n, c i • b i) t
          = ∑ t : Fin n, ∑ i : Fin n, c i * (v t * b i t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, c i * (∑ t : Fin n, v t * b i t) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, c i * (φ v i) := rfl
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hv, Pi.zero_apply, mul_zero]
  let ψ : V →ₗ[F] ({i : Fin n // i ∈ S} → F) :=
    { toFun := fun v i => φ v.1 i.1
      map_add' := fun u v => by ext i; exact congrFun (φ.map_add u.1 v.1) i.1
      map_smul' := fun r v => by ext i; exact congrFun (φ.map_smul r v.1) i.1 }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    apply hφ_inj
    rw [Submodule.coe_zero, map_zero]
    ext i
    by_cases hi : i ∈ S
    · exact congrFun hv ⟨i, hi⟩
    · by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, v.1, v.2, hne⟩)
  have hfin := LinearMap.finrank_le_finrank_of_injective hψ_inj
  simpa [Module.finrank_pi, Fintype.card_coe] using hfin
lemma z146 {F : Type*} [Field F] {p n m : ℕ} (hp : 2 ≤ p)
    (M : Matrix (Fin n) (Fin m) F)
    (hcond : ∀ V : Submodule F (Fin n → F), V ≠ ⊥ →
      (2 * Module.finrank F V - 1) * (p - 1) ≤
        (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card) :
    LinearIndependent F (fun i : Fin n => fun j : Fin m => M i j) ∧
      2 * (p - 1) * n < BU p (z11 M) + p := by
  let f : (Fin n → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun v j => ∑ i : Fin n, v i * M i j
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hvne
    let V : Submodule F (Fin n → F) := Submodule.span F {v}
    have hVne : V ≠ ⊥ := by
      intro hbot
      have hmem : v ∈ V := Submodule.subset_span (Set.mem_singleton v)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hvne hmem
    have hVpos : 1 ≤ Module.finrank F V := by
      have hne0 : Module.finrank F V ≠ 0 := fun hz => hVne (Submodule.finrank_eq_zero.mp hz)
      omega
    have hge := hcond V hVne
    have hpos : 0 < (Finset.univ.filter fun j : Fin m =>
        ∃ w ∈ V, ∑ i : Fin n, w i * M i j ≠ 0).card := by
      have h3 : 0 < (2 * Module.finrank F V - 1) * (p - 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨w, hwV, hwne⟩ := (Finset.mem_filter.mp hj).2
    rw [Submodule.mem_span_singleton] at hwV
    obtain ⟨α, rfl⟩ := hwV
    apply hwne
    have hfj : f v j = 0 := congrFun hv j
    calc
      ∑ i : Fin n, (α • v) i * M i j = α * f v j := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [hfj, mul_zero]
  have hli : LinearIndependent F (fun i : Fin n => fun j : Fin m => M i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hfc : f c = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hc0 : c = 0 := hf_inj (by rw [hfc, map_zero])
    exact fun i => congrFun hc0 i
  have hrange : LinearMap.range f = z11 M := by
    ext w
    simp only [LinearMap.mem_range, z11, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext j
      simp [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext j
      simp [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfinU : Module.finrank F (z11 M) = n := by
    rw [z11, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hli, ?_⟩
  have hbu : 2 * (p - 1) * Module.finrank F (z11 M) < BU p (z11 M) + p := by
    rw [BU_gt_iff hp (z11 M)]
    intro W hWU hWne
    let V : Submodule F (Fin n → F) := W.comap f
    have hmap : Submodule.map f V = W := by
      ext w
      simp only [Submodule.mem_map, Submodule.mem_comap, V]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hw
        have hw_range : w ∈ LinearMap.range f := hrange ▸ hWU hw
        rcases hw_range with ⟨v, rfl⟩
        exact ⟨v, hw, rfl⟩
    have hVne : V ≠ ⊥ := by
      intro hbot
      apply hWne
      rw [← hmap, hbot, Submodule.map_bot]
    have hfinVW : Module.finrank F V = Module.finrank F W := by
      rw [← hmap]
      have hdom : LinearMap.range (f.domRestrict V) = Submodule.map f V := by
        ext w; simp [Submodule.mem_map]
      rw [← hdom]
      exact (LinearEquiv.ofInjective (f.domRestrict V)
        (fun a b h => Subtype.ext (hf_inj h))).finrank_eq
    have hsupp : z23 W =
        Finset.univ.filter (fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0) := by
      ext j
      simp only [z23, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, hwj⟩
        rw [← hmap, Submodule.mem_map] at hw
        rcases hw with ⟨v, hv, rfl⟩
        exact ⟨v, hv, hwj⟩
      · rintro ⟨v, hv, hvj⟩
        exact ⟨f v, hmap ▸ Submodule.mem_map_of_mem hv, hvj⟩
    rw [hsupp, ← hfinVW]
    exact hcond V hVne
  rwa [hfinU] at hbu
lemma z190 {p n m : ℕ} [Fact p.Prime]
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (del : Finset (Fin (2 * p - 2) × Fin n))
    (hdel : del.card ≤ p - 1)
    (e : Fin m ≃
      {q : Fin (2 * p - 2) × Fin n //
        q ∈ (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del}) :
    let M : Matrix (Fin n) (Fin m) (ZMod p) :=
      Matrix.of fun i j => B (e j).1.1 (e j).1.2 i
    LinearIndependent (ZMod p) (fun i : Fin n => fun j : Fin m => M i j) ∧
      2 * (p - 1) * n < BU p (z11 M) + p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro M
  refine z146 hp M fun V hVne => ?_
  set r := Module.finrank (ZMod p) V
  have hr : 1 ≤ r := by
    have hne0 : r ≠ 0 := fun hz => hVne (Submodule.finrank_eq_zero.mp hz)
    omega
  let Sall : Finset (Fin (2 * p - 2) × Fin n) :=
    Finset.univ.filter fun q => ∃ v ∈ V, ∑ i : Fin n, v i * B q.1 q.2 i ≠ 0
  have hSall_card : (2 * p - 2) * r ≤ Sall.card := by
    have hfib : Sall.card =
        ∑ b : Fin (2 * p - 2),
          (Finset.univ.filter fun t : Fin n =>
            ∃ v ∈ V, ∑ i : Fin n, v i * B b t i ≠ 0).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := Sall) (t := (Finset.univ : Finset (Fin (2 * p - 2))))
        (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS, hqb⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := (Finset.mem_filter.mp hqS).2
        simpa [hqb] using this
      · intro q₁ hq₁ q₂ hq₂ heq
        have hb₁ := (Finset.mem_filter.mp hq₁).2
        have hb₂ := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext (hb₁.trans hb₂.symm) heq
      · intro t ht
        refine ⟨(b, t), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, rfl⟩
    rw [hfib]
    calc
      (2 * p - 2) * r = ∑ _b : Fin (2 * p - 2), r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ b : Fin (2 * p - 2),
            (Finset.univ.filter fun t : Fin n =>
              ∃ v ∈ V, ∑ i : Fin n, v i * B b t i ≠ 0).card := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact le_trans (z153 (B b) (hB b) V) (le_of_eq (congrArg Finset.card (Finset.ext fun t => by simp)))
  have hsdiff_card : Sall.card ≤ (Sall \ del).card + del.card := by
    have hsub : Sall ⊆ (Sall \ del) ∪ del := by
      intro q hq
      by_cases hqd : q ∈ del
      · exact Finset.mem_union_right _ hqd
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hqd⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hrem_eq :
      (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card =
        (Sall \ del).card := by
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_sdiff.mp (e j).2).2⟩
      simpa [M] using (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqdel⟩
      have hqrem : q ∈ (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqdel⟩
      refine ⟨e.symm ⟨q, hqrem⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpair := (Finset.mem_filter.mp hqS).2
      simpa [M] using hpair
  have halg : (2 * r - 1) * (p - 1) + (p - 1) = (2 * p - 2) * r := by
    zify [hr, show 1 ≤ p by omega, show 1 ≤ 2 * r by omega, show 2 ≤ 2 * p by omega]
    ring
  have hgoal_eq :
      (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card =
        (Sall \ del).card := hrem_eq
  calc
    (2 * r - 1) * (p - 1) ≤ (Sall \ del).card := by omega
    _ = _ := by rw [← hgoal_eq]; congr 1; ext; simp
end SupportBridge

section Section7
def z62 (K : Type*) [CommRing K] (i : ℕ) :
    MvPolynomial (Fin (i + 1)) K →+* MvPolynomial (Fin i) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
@[simp] lemma evalLastHom_C (K : Type*) [CommRing K] (i : ℕ) (c : K) :
    z62 K i (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [z62]
@[simp] lemma z200 (K : Type*) [CommRing K] (i : ℕ) :
    z62 K i (MvPolynomial.X (Fin.last i)) = 0 := by
  simp [z62]
@[simp] lemma z243 (K : Type*) [CommRing K] (i : ℕ) (j : Fin i) :
    z62 K i (MvPolynomial.X j.castSucc) = MvPolynomial.X j := by
  simp [z62]
def z34 (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) : Fin n → MvPolynomial (Fin i) K :=
  fun j => if h : (j : ℕ) < i then MvPolynomial.X ⟨(j : ℕ), h⟩ else 0
lemma z242 (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) (j : Fin n) :
    z62 K i (z34 K (i + 1) j) = z34 K i j := by
  unfold z34
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) < i + 1 := by omega
    rw [dif_pos h2, dif_pos h1]
    have hcast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = (⟨(j : ℕ), h1⟩ : Fin i).castSucc := by
      ext; simp
    rw [hcast, z243]
  · by_cases h2 : (j : ℕ) < i + 1
    · rw [dif_pos h2, dif_neg h1]
      have hlast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = Fin.last i := by
        ext; simp; omega
      rw [hlast, z200]
    · rw [dif_neg h2, dif_neg h1, map_zero]
lemma z225 {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (i : ℕ) (hi : i ≤ n) :
    ∀ h : ℤ, h < (BU p (z11 (Matrix.of u)) : ℤ) - (p : ℤ) * ((n - i : ℕ) : ℤ) →
      z8 p
        (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i)) h := by
  have hC := (proposition7 hp hp2 n u hli).1
  let e_split : Fin n ≃ Fin ((n - i) + i) :=
    { toFun := fun j =>
        if h : (j : ℕ) < i then ⟨(n - i) + (j : ℕ), by omega⟩
        else ⟨(j : ℕ) - i, by omega⟩
      invFun := fun k =>
        if h : (k : ℕ) < n - i then ⟨i + (k : ℕ), by omega⟩
        else ⟨(k : ℕ) - (n - i), by omega⟩
      left_inv := fun j => by
        ext
        by_cases h : (j : ℕ) < i
        · simp only [dif_pos h]
          have hge : ¬ (n - i) + (j : ℕ) < n - i := by omega
          simp only [dif_neg hge]; omega
        · simp only [dif_neg h]
          have hlt : (j : ℕ) - i < n - i := by omega
          simp only [dif_pos hlt]; omega
      right_inv := fun k => by
        ext
        by_cases h : (k : ℕ) < n - i
        · simp only [dif_pos h]
          have hge : ¬ i + (k : ℕ) < i := by omega
          simp only [dif_neg hge]; omega
        · simp only [dif_neg h]
          have hlt : (k : ℕ) - (n - i) < i := by omega
          simp only [dif_pos hlt]; omega }
  let e := z17 K e_split
  have hC' : ∀ h' < (BU p (z11 (Matrix.of u)) : ℤ),
      z8 p
        (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (fun j => e (MvPolynomial.X j))) h' := by
    intro h' hh'
    have h1 := (z20 e (p := p)
      (u := fun j a => MvPolynomial.C (u j a)) (τ := MvPolynomial.X) (h := h')).mpr (hC h' hh')
    have hu : (fun j a => e (MvPolynomial.C (u j a))) = fun j a => MvPolynomial.C (u j a) := by
      ext j a; simp [e]
    simpa only [hu] using h1
  have hdrop := z110 hp u (n - i) i (fun j => e (MvPolynomial.X j))
    (BU p (z11 (Matrix.of u)) : ℤ) hC'
  have hτ_eq : (fun j => z13 K (n - i) i (e (MvPolynomial.X j))) = z34 K i := by
    funext j
    simp only [e, z40, z234, z34]
    by_cases hj : (j : ℕ) < i
    · have hej : (e_split j : ℕ) = (n - i) + (j : ℕ) := by simp [e_split, dif_pos hj]
      have hge : ¬ (e_split j : ℕ) < n - i := by omega
      rw [dif_neg hge, dif_pos hj]
      congr 1; ext; simp [hej]
    · have hej : (e_split j : ℕ) = (j : ℕ) - i := by simp [e_split, dif_neg hj]
      have hlt : (e_split j : ℕ) < n - i := by omega
      rw [dif_pos hlt, dif_neg hj]
  rwa [hτ_eq] at hdrop
private def z43 (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => i ≤ (j : ℕ)
private lemma tailSet_card {n i : ℕ} (hi : i ≤ n) : (z43 n i).card = n - i := by
  have hbij : (z43 n i).card = (Finset.univ : Finset (Fin (n - i))).card := by
    refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ z43 n i) =>
      (⟨(j : ℕ) - i, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - i)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : (a : ℕ) - i = (b : ℕ) - i := congrArg Fin.val hab
      ext; omega
    · intro b _
      refine ⟨⟨i + (b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext; simp
  simpa using hbij
private def z39 {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) (i : ℕ) : z1 K m :=
  f * ∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i),
        (z1.z3 (u j)) ^ (p - 1)
private lemma prefixProd_zero {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) :
    z39 p u f 0 = f := by
  unfold z39
  have hempty : (Finset.univ.filter fun j : Fin n => (j : ℕ) < 0) = ∅ := by
    ext j; simp
  rw [hempty, Finset.prod_empty, mul_one]
private lemma prefixProd_full {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) :
    z39 p u f n = f * prodPow p u := by
  unfold z39 prodPow
  have huniv : (Finset.univ.filter fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  rw [huniv]
private lemma prefixProd_succ {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : z1 K m) {i : ℕ} (hi : i < n) :
    z39 p u f (i + 1) =
      (z1.z3 (u ⟨i, hi⟩)) ^ (p - 1) * z39 p u f i := by
  unfold z39
  have hset : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1) =
      insert (⟨i, hi⟩ : Fin n) (Finset.univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i) := by
    simp
  rw [hset, Finset.prod_insert hnot]
  ring
private lemma z289 {K : Type*} [CommRing K] {m n : ℕ} (p k : ℕ)
    (u : Fin n → Fin m → K) {f : z1 K m} (hf : f.z14 k) {i : ℕ} (hi : i ≤ n) :
    (z39 p u f i).z14 (k + i * (p - 1)) := by
  unfold z39
  have hcard : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).card = i := by
    have hbij : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).card =
        (Finset.univ : Finset (Fin i)).card := by
      refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < i) =>
        (⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩ : Fin i))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a _ b _ hab
        exact Fin.ext (congrArg (fun x : Fin i => (x : ℕ)) hab)
      · intro b _
        refine ⟨⟨(b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, by ext; simp⟩
    simpa using hbij
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i),
      (z1.z3 (u j)) ^ (p - 1)).z14 (i * (p - 1)) := by
    have h1 := z1.z14.prod
      (Finset.univ.filter fun j : Fin n => (j : ℕ) < i)
      (fun _ => p - 1)
      (fun j => (z1.z3 (u j)) ^ (p - 1))
      (fun j _ => by simpa using (z1.z14.z3 (u j)).pow (p - 1))
    simpa [Finset.sum_const, smul_eq_mul, hcard] using h1
  exact hf.mul hprod
private def z27 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) (I : Finset (Fin n)) : z0 (MvPolynomial (Fin d) K) m n :=
  fun q => if q.2 = I then MvPolynomial.C (a.coeff q.1) else 0
private lemma z301 {K : Type*} [CommRing K] {m n p e : ℕ} (d : ℕ)
    {a : z1 K m} (ha : a.z14 e) (I : Finset (Fin n)) :
    z0.z6 p (2 * (e : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ)) (z27 d a I) := by
  intro S J hne
  simp only [z27]
  split_ifs with hJI
  · subst hJI
    have hSe : S.card ≠ e := by
      intro hcard
      apply hne
      unfold z0.z18
      rw [hcard]
    rw [ha S hSe, map_zero]
  · rfl
private lemma z178 {K : Type*} [CommRing K] {m n : ℕ} (i : ℕ)
    (a : z1 K m) (I : Finset (Fin n)) :
    z0.z19 (z62 K i) (z27 (i + 1) a I) = z27 i a I := by
  ext ⟨S, J⟩
  simp only [z0.z56, z27]
  split_ifs <;> simp
private lemma z272 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (b a : z1 K m) (I : Finset (Fin n)) :
    z0.mulA (z1.map MvPolynomial.C b) (z27 d a I) = z27 d (b * a) I := by
  ext ⟨S, J⟩
  simp only [z0.z35, z1.map_coeff, z27, z1.mul_coeff, map_sum,
    map_mul]
  split_ifs with hJI
  · rfl
  · simp
private lemma z270 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) :
    z0.eps j (z27 d a I) = 0 := by
  ext ⟨S, J⟩
  simp only [z0.eps_apply, z27, Pi.zero_apply]
  split_ifs with hjJ hJI
  · exfalso
    have hnot : j ∉ J.erase j := Finset.notMem_erase j J
    rw [hJI] at hnot
    exact hnot hj
  · simp
  · rfl
private lemma z218 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I) :
    z0.iota j (z27 d a I) = 0 := by
  ext ⟨S, J⟩
  simp only [z0.z52, z27, Pi.zero_apply]
  by_cases hjJ : j ∉ J
  · rw [if_pos hjJ]
    have hne : insert j J ≠ I := fun heq => hj (heq ▸ Finset.mem_insert_self j J)
    rw [if_neg hne, mul_zero]
  · rw [if_neg hjJ]
private lemma z240 {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : z1 K m) {i : ℕ} (hi : i < n) :
    z0.iota (⟨i, hi⟩ : Fin n) (z27 d a (z43 n i)) =
      z27 d a (z43 n (i + 1)) := by
  ext ⟨S, J⟩
  simp only [z0.z52, z27]
  have hins : insert (⟨i, hi⟩ : Fin n) (z43 n (i + 1)) = z43 n i := by
    ext x
    simp only [Finset.mem_insert, z43, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  have hnot_mem : (⟨i, hi⟩ : Fin n) ∉ z43 n (i + 1) := by
    simp [z43]
  by_cases hJ : J = z43 n (i + 1)
  · subst hJ
    rw [if_pos hnot_mem, if_pos hins, if_pos rfl]
    have hfilt : ((z43 n (i + 1)).filter (· < (⟨i, hi⟩ : Fin n))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, z43, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hx hlt
      have : (x : ℕ) < i := hlt
      omega
    have hsign : z0.extSign (⟨i, hi⟩ : Fin n) (z43 n (i + 1)) = 1 := by
      unfold z0.extSign
      rw [hfilt, Finset.card_empty, pow_zero]
    rw [hsign, Int.cast_one, one_mul]
  · rw [if_neg hJ]
    by_cases hjJ : (⟨i, hi⟩ : Fin n) ∉ J
    · rw [if_pos hjJ]
      have hne : insert (⟨i, hi⟩ : Fin n) J ≠ z43 n i := by
        intro heq
        apply hJ
        have h1 := congrArg (fun T : Finset (Fin n) => T.erase (⟨i, hi⟩ : Fin n)) heq
        rw [Finset.erase_insert hjJ, ← hins, Finset.erase_insert hnot_mem] at h1
        exact h1
      rw [if_neg hne, mul_zero]
    · rw [if_neg hjJ]
private lemma z206 {K : Type*} [CommRing K] {m n p : ℕ}
    [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (f : z1 K m) {i : ℕ} (hi : i < n) :
    z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1))
      (z27 (i + 1) (z39 p u f i) (z43 n i)) =
    (MvPolynomial.X (Fin.last i) : MvPolynomial (Fin (i + 1)) K) •
      z27 (i + 1) (z39 p u f (i + 1)) (z43 n (i + 1)) := by
  rw [z0.z21]
  have heps_zero : ∀ j : Fin n,
      z0.mulA (z1.z3 (fun a => MvPolynomial.C (u j a)))
        (z0.eps j (z27 (i + 1) (z39 p u f i) (z43 n i))) = 0 := by
    intro j
    by_cases hji : (j : ℕ) < i
    ·
      rw [← z0.eps_mulA, ← z1.z92 MvPolynomial.C (u j), z272]
      have hmul0 : z1.z3 (u j) * z39 p u f i = 0 := by
        unfold z39
        have hjmem : j ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
        rw [← Finset.mul_prod_erase _ _ hjmem]
        have hpow0 : z1.z3 (u j) * (z1.z3 (u j)) ^ (p - 1) = 0 := by
          rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
          exact z1.z68 hp (u j)
        calc z1.z3 (u j) *
              (f * ((z1.z3 (u j)) ^ (p - 1) *
                ∏ k ∈ (Finset.univ.filter fun k : Fin n => (k : ℕ) < i).erase j,
                  (z1.z3 (u k)) ^ (p - 1)))
            = (z1.z3 (u j) * (z1.z3 (u j)) ^ (p - 1)) *
              (f * ∏ k ∈ (Finset.univ.filter fun k : Fin n => (k : ℕ) < i).erase j,
                (z1.z3 (u k)) ^ (p - 1)) := by ring
          _ = 0 := by rw [hpow0, zero_mul]
      rw [hmul0]
      have hconst0 : z27 (i + 1) (0 : z1 K m) (z43 n i) = 0 := by
        ext ⟨S, J⟩; simp [z27]
      rw [hconst0, map_zero]
    ·
      have hjmem : j ∈ z43 n i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
      rw [z270 (i + 1) _ hjmem, z0.z25]
  have hsum_single :
      ∑ j : Fin n,
        (z0.mulA (z1.z3 (fun a => MvPolynomial.C (u j a)))
          (z0.eps j (z27 (i + 1) (z39 p u f i) (z43 n i))) +
        z34 K (i + 1) j •
          z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u j a))) ^ (p - 1))
            (z0.iota j (z27 (i + 1) (z39 p u f i) (z43 n i)))) =
      z34 K (i + 1) ⟨i, hi⟩ •
        z0.mulA ((z1.z3 (fun a => MvPolynomial.C (u ⟨i, hi⟩ a))) ^ (p - 1))
          (z0.iota ⟨i, hi⟩ (z27 (i + 1) (z39 p u f i) (z43 n i))) := by
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · rw [heps_zero, zero_add]
    · intro j _ hjne
      rw [heps_zero, zero_add]
      by_cases hlt : (j : ℕ) < i
      · have hnot : j ∉ z43 n i := by simp [z43]; omega
        rw [z218 (i + 1) _ hnot, z0.z25, smul_zero]
      · have hge : ¬ (j : ℕ) < i + 1 := by
          have : (j : ℕ) ≠ i := fun h => hjne (Fin.ext h)
          omega
        simp only [z34, dif_neg hge, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum_single]
  have hτ_last : z34 K (i + 1) ⟨i, hi⟩ = MvPolynomial.X (Fin.last i) := by
    simp only [z34, dif_pos (Nat.lt_succ_self i)]
    rfl
  rw [hτ_last, z240 (i + 1) _ hi,
      ← z1.z92 MvPolynomial.C (u ⟨i, hi⟩), ← map_pow,
      z272, ← prefixProd_succ p u f hi]
private lemma z121 {K : Type*} [CommRing K] {m n p : ℕ}
    (u : Fin n → Fin m → K) (f : z1 K m) (h : ℤ)
    (hbdry : z5 p
      (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K 0)) h
      (z27 0 f (z43 n 0))) :
    f ∈ Ideal.span (Set.range fun j : Fin n => z1.z3 (u j)) := by
  rcases hbdry with ⟨y, _, hDy⟩
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  have htail0 : z43 n 0 = Finset.univ := by ext j; simp [z43]
  have hτ0 : z34 K (n := n) 0 = fun (_ : Fin n) => (0 : MvPolynomial (Fin 0) K) := by
    funext j; simp [z34]
  let y_comp : Fin n → z1 K m := fun j =>
    ⟨fun S => e0 (y (S, (Finset.univ : Finset (Fin n)).erase j))⟩
  have he0_C : ∀ c : K, e0 (MvPolynomial.C c) = c := fun c => by change MvPolynomial.coeff 0 (MvPolynomial.C c) = c; rw [MvPolynomial.coeff_C, if_pos rfl]
  have hf_eq : f = ∑ j : Fin n,
      (((z0.extSign j Finset.univ : ℤ) : K) • y_comp j) * z1.z3 (u j) := by
    apply z1.ext; intro S
    have hq := congrArg e0 (congrFun hDy (S, Finset.univ))
    rw [z0.z21] at hq
    simp only [z27, htail0, ite_true, he0_C] at hq
    rw [← hq]
    simp only [Finset.sum_apply, hτ0, zero_smul, add_zero, z0.z35,
      z0.eps_apply, Finset.mem_univ, ite_true, z1.sum_coeff,
      z1.mul_coeff, z1.z76, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm : ∑ J ∈ S.powerset,
        e0 ((z1.z3 (fun a => MvPolynomial.C (u j a))).coeff J) *
        (e0 ((z0.extSign j Finset.univ : ℤ) : MvPolynomial (Fin 0) K) *
          e0 (y (S \ J, Finset.univ.erase j))) =
        ∑ J ∈ S.powerset,
          ((z0.extSign j Finset.univ : ℤ) : K) * (y_comp j).coeff (S \ J) *
            (z1.z3 (u j)).coeff J := by
      refine Finset.sum_congr rfl fun J _ => ?_
      have hlin : e0 ((z1.z3 (fun a => MvPolynomial.C (u j a))).coeff J) =
          (z1.z3 (u j)).coeff J := by
        rw [← z1.z92 MvPolynomial.C (u j), z1.map_coeff, he0_C]
      have hsign : e0 ((z0.extSign j Finset.univ : ℤ) : MvPolynomial (Fin 0) K) =
          ((z0.extSign j Finset.univ : ℤ) : K) := by
        rw [map_intCast]
      rw [hlin, hsign]
      change _ = ((z0.extSign j Finset.univ : ℤ) : K) *
        e0 (y (S \ J, Finset.univ.erase j)) * _
      ring
    rw [hcomm]
    refine Finset.sum_nbij' (fun J => S \ J) (fun J => S \ J) ?_ ?_ ?_ ?_ ?_
    · intro J _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro J _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
    · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
    · intro J hJ
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)]
  rw [hf_eq]
  refine Ideal.sum_mem _ fun j _ => ?_
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
theorem theorem2_general {K : Type*} [Field K] {m n p k : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (f : z1 K m) (hf : f.z14 k)
    (hBU : 2 * (p - 1) * n + 2 * k < BU p (z11 (Matrix.of u)) + p)
    (hf_not_mem : f ∉ Ideal.span (Set.range fun j : Fin n => z1.z3 (u j))) :
    f * prodPow p u ≠ 0 := by
  let h : ℕ → ℤ := fun i => 2 * (k : ℤ) + ((p : ℤ) - 2) * (n : ℤ) + (p : ℤ) * (i : ℤ)
  have hstep : ∀ i ≤ n,
      ¬ z5 p
        (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i))
        (h i)
        (z27 i (z39 p u f i) (z43 n i)) := by
    intro i
    induction i with
    | zero =>
      intro _ hbdry
      rw [prefixProd_zero] at hbdry
      exact hf_not_mem (z121 u f (h 0) hbdry)
    | succ i ih =>
      intro hi1
      have hi : i < n := hi1
      have hnot_i := ih (Nat.le_of_lt hi)
      have hcomm : ∀ x, z0.z19 (z62 K i)
          (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1)) x) =
          z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i)
            (z0.z19 (z62 K i) x) := by
        intro x
        have h1 := z0.z31 (z62 K i) p
          (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1)) x
        simp only [evalLastHom_C, z242] at h1
        exact h1
      have hvan : z8 p
          (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K (i + 1)))
          (h i) := by
        apply z225 hp hp2 u hli (i + 1) hi1
        have hBUZ : (2 * (p - 1) * n + 2 * k : ℤ) < (BU p (z11 (Matrix.of u)) : ℤ) + (p : ℤ) := by
          have h1 : ((2 * (p - 1) * n + 2 * k : ℕ) : ℤ) < ((BU p (z11 (Matrix.of u)) + p : ℕ) : ℤ) := by
            exact_mod_cast hBU
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub hp.one_le] at h1
          simpa using h1
        have hsubZ : ((n - (i + 1) : ℕ) : ℤ) = (n : ℤ) - ((i : ℤ) + 1) := by
          rw [Nat.cast_sub hi1]; push_cast; ring
        rw [hsubZ]
        dsimp only [h]
        linarith
      have hz_wt : z0.z6 p (h i)
          (z27 (i + 1) (z39 p u f i) (z43 n i)) := by
        have hw := z301 (p := p) (i + 1)
          (z289 p k u hf (Nat.le_of_lt hi)) (z43 n i)
        rw [tailSet_card (Nat.le_of_lt hi)] at hw
        have heq : 2 * ((k + i * (p - 1) : ℕ) : ℤ) + ((p : ℤ) - 2) * ((n - i : ℕ) : ℤ) = h i := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub (Nat.le_of_lt hi)]
          dsimp only [h]; push_cast; ring
        rwa [heq] at hw
      have hDz := z206 hp u f hi
      have hnot_map : ¬ z5 p
          (z0.z2 p (fun j a => MvPolynomial.C (u j a)) (z34 K i))
          (h i)
          (z0.z19 (z62 K i) (z27 (i + 1) (z39 p u f i) (z43 n i))) := by
        rwa [z178]
      have hnext := z254
        (z62 K i) (MvPolynomial.X (Fin.last i)) (z200 K i)
        _ _ hcomm hvan hz_wt hDz hnot_map
      have hhi : h i + (p : ℤ) = h (i + 1) := by dsimp only [h]; push_cast; ring
      rwa [hhi] at hnext
  have hwn_nb := hstep n le_rfl
  intro hprod0
  apply hwn_nb
  rw [prefixProd_full, hprod0]
  have hconst0 : z27 n (0 : z1 K m) (z43 n n) = 0 := by
    ext ⟨S, J⟩; simp [z27]
  rw [hconst0]
  exact z5.zero
theorem z214 {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (hBU : 2 * (p - 1) * n < BU p (z11 (Matrix.of u)) + p) :
    prodPow p u ≠ 0 := by
  have h1_not_mem : (1 : z1 K m) ∉
      Ideal.span (Set.range fun j : Fin n => z1.z3 (u j)) := by
    intro hmem
    have hcoeff0 : ∀ a ∈ Ideal.span (Set.range fun j : Fin n => z1.z3 (u j)),
        a.coeff ∅ = 0 := by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨j, rfl⟩
        exact z1.z7 (u j) (by simp)
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro r x _ hx
        change (r * x).coeff ∅ = 0
        simp [z1.mul_coeff, hx]
    have h0 := hcoeff0 1 hmem
    simp at h0
  have hne := theorem2_general hp hp2 u hli 1 z1.z14.one (by omega) h1_not_mem
  rwa [one_mul] at hne
end Section7

end z145

theorem OMA_green26_root : type_of% @Green26.green_26.variants.open := by
  intro p hp_fact
  have hp : p.Prime := hp_fact.out
  refine ⟨2 * p - 2, ?_⟩
  intro n A hA
  ext v
  simp only [Set.mem_univ, iff_true]
  choose φ hφ using hA
  have hsum_mem : ∀ S : Finset (Fin (2 * p - 2) × Fin n),
      (∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p))) ∈ ∑ i : Fin (2 * p - 2), A i := by
    intro S
    let g : Fin (2 * p - 2) → 𝔽 p n := fun i =>
      φ i (fun j => if (i, j) ∈ S then (1 : ZMod p) else 0)
    have hmem : (∑ i : Fin (2 * p - 2), g i) ∈ ∑ i : Fin (2 * p - 2), A i := by
      refine Set.finsetSum_mem_finsetSum Finset.univ A g fun i _ => ?_
      rw [hφ i]
      refine ⟨fun j => if (i, j) ∈ S then (1 : ZMod p) else 0, ?_, rfl⟩
      intro j
      by_cases h : (i, j) ∈ S
      · right; simp [h]
      · left; simp [h]
    have hsum_eq : ∑ i : Fin (2 * p - 2), g i = ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) := by
      have hg : ∀ i : Fin (2 * p - 2),
          g i = ∑ j : Fin n, if (i, j) ∈ S then φ i (Pi.single j (1 : ZMod p)) else 0 := by
        intro i
        have hvec : (fun j : Fin n => if (i, j) ∈ S then (1 : ZMod p) else 0) =
            ∑ j : Fin n, if (i, j) ∈ S then Pi.single j (1 : ZMod p) else 0 := by
          ext k
          simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single k]
          · by_cases h : (i, k) ∈ S <;> simp [h]
          · intro j _ hjk
            by_cases h : (i, j) ∈ S <;> simp [h, Pi.single_eq_of_ne (Ne.symm hjk)]
          · intro h; exact absurd (Finset.mem_univ k) h
        change φ i (fun j => if (i, j) ∈ S then (1 : ZMod p) else 0) = _
        rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (i, j) ∈ S <;> simp [h]
      calc ∑ i : Fin (2 * p - 2), g i
          = ∑ i : Fin (2 * p - 2), ∑ j : Fin n,
              if (i, j) ∈ S then φ i (Pi.single j (1 : ZMod p)) else 0 :=
                Finset.sum_congr rfl fun i _ => hg i
        _ = ∑ x : Fin (2 * p - 2) × Fin n,
              if x ∈ S then φ x.1 (Pi.single x.2 (1 : ZMod p)) else 0 :=
                (Fintype.sum_prod_type
                  (fun x : Fin (2 * p - 2) × Fin n =>
                    if x ∈ S then φ x.1 (Pi.single x.2 (1 : ZMod p)) else 0)).symm
        _ = ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) := by
              rw [← Finset.sum_filter]
              have hf : (Finset.univ.filter fun x : Fin (2 * p - 2) × Fin n => x ∈ S) = S := by
                ext x; simp
              rw [hf]
    rwa [← hsum_eq]
  by_cases hn : n = 0
  · subst hn
    have hv0 : v = ∑ x ∈ (∅ : Finset (Fin (2 * p - 2) × Fin 0)),
        φ x.1 (Pi.single x.2 (1 : ZMod p)) := Subsingleton.elim _ _
    rw [hv0]
    exact hsum_mem ∅
  · by_cases hp2 : p = 2
    · subst hp2
      let e0 : Fin (2 * 2 - 2) := ⟨0, by omega⟩
      let u : Fin n → ZMod 2 := (φ e0).symm v
      let S : Finset (Fin (2 * 2 - 2) × Fin n) :=
        (Finset.univ.filter fun j : Fin n => u j = 1).image (fun j => (e0, j))
      have hS_eq : ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod 2)) = v := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => (Prod.mk.inj h).2)]
        dsimp only
        rw [← map_sum]
        have hu_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => u j = 1),
            Pi.single j (1 : ZMod 2) = u := by
          ext k
          simp only [Finset.sum_apply]
          by_cases hk : u k = 1
          · rw [Finset.sum_eq_single k]
            · simp [hk]
            · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) h
          · rw [Finset.sum_eq_zero]
            · match hval : u k with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => exact absurd hval hk
            · intro j hj
              have hjk : k ≠ j := fun h => hk (h ▸ (Finset.mem_filter.mp hj).2)
              simp [Pi.single_eq_of_ne hjk]
        rw [hu_eq, LinearEquiv.apply_symm_apply]
      rw [← hS_eq]
      exact hsum_mem S
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      let B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p) :=
        fun i j => φ i (Pi.single j (1 : ZMod p))
      have hB : ∀ i : Fin (2 * p - 2), LinearIndependent (ZMod p) (B i) := fun i => by
        simpa [B, Function.comp_def, Pi.basisFun_apply] using
          ((Pi.basisFun (ZMod p) (Fin n)).linearIndependent).map' (φ i).toLinearMap (φ i).ker
      let rem := (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ ∅
      let m := Fintype.card {q : Fin (2 * p - 2) × Fin n // q ∈ rem}
      let e : Fin m ≃ {q : Fin (2 * p - 2) × Fin n // q ∈ rem} :=
        (Fintype.equivFin {q : Fin (2 * p - 2) × Fin n // q ∈ rem}).symm
      obtain ⟨hli, hBU⟩ := z145.z190 B hB ∅ (Nat.zero_le _) e
      have hprod : z145.prodPow p (fun i j => B (e j).1.1 (e j).1.2 i) ≠ 0 :=
        z145.z214 hp hp_gt2 (fun i j => B (e j).1.1 (e j).1.2 i) hli hBU
      obtain ⟨I₀, hI₀sum⟩ :=
        z145.z164 hp (fun j => B (e j).1.1 (e j).1.2) hprod v
      have hinj : Function.Injective (fun j : Fin m => (e j).1) :=
        fun j₁ j₂ h => e.injective (Subtype.ext h)
      let S : Finset (Fin (2 * p - 2) × Fin n) := I₀.image (fun j => (e j).1)
      have hS_eq : ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) = v := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        exact hI₀sum
      rw [← hS_eq]
      exact hsum_mem S


theorem OMA.solution : OMA.R_Green26_green_26_variants_open_R2.H2 := by
  unfold OMA.R_Green26_green_26_variants_open_R2.H2
  intro p hp _
  obtain ⟨C, hC⟩ := OMA_green26_root p
  refine ⟨C, 1, ?_⟩
  intro n A hA
  rw [hC n A hA, one_mul, Set.ncard_univ]

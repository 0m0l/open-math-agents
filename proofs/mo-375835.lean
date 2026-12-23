-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_375835

namespace MO375835

open OMA.S_mo_375835
open scoped commutatorElement

abbrev Vec (p : ℕ) := Fin 4 → ZMod p
abbrev Mat (p : ℕ) := Matrix (Fin 4) (Fin 4) (ZMod p)

def E {p : ℕ} (i j : Fin 4) : Mat p :=
  fun r c => if r = i ∧ c = j then 1 else 0

@[simp]
lemma E_apply {p : ℕ} (i j r c : Fin 4) :
    E (p := p) i j r c = if r = i ∧ c = j then 1 else 0 := rfl

lemma E_mul_E {p : ℕ} (i j k l : Fin 4) :
    E (p := p) i j * E k l = if j = k then E i l else 0 := by
  ext r c
  simp only [Matrix.mul_apply, E_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, E_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hri : r = i <;> by_cases hcl : c = l <;> simp [hri, hcl]
    · intro x _ hxj
      simp [hxj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · rw [if_neg hjk, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxj : x = j
    · subst hxj; simp [hjk]
    · simp [hxj]

lemma E_mulVec {p : ℕ} (i j : Fin 4) (v : Vec p) :
    (E (p := p) i j).mulVec v = fun r => if r = i then v j else 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, E_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hri : r = i <;> simp [hri]
  · intro x _ hxj; simp [hxj]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (j : Fin 4) : P j := by
  fin_cases j <;> assumption

lemma zmod2_det_ne_zero (x y : ZMod 2) (h : ¬(x = 0 ∧ y = 0)) : x * (x + y) - y * y ≠ 0 := by
  revert x y h; decide

lemma zmod2_ne_zero_eq_one (z : ZMod 2) (h : z ≠ 0) : z = 1 := by
  revert z h; decide

lemma zmod2_tr_eq_one (z : ZMod 2) (h : (1 : ZMod 2) ^ 2 - z * 1 + 1 ≠ 0) : z = 1 := by
  revert z h; decide

lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

lemma two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hge : 2 ≤ p := hp.out.two_le
  exact hp2 (le_antisymm hle hge)

lemma one_ne_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (1 : ZMod p) ≠ -1 := by
  intro h
  apply two_ne_zero_zmod hp2
  calc (2 : ZMod p) = 1 + 1 := by ring
    _ = 1 + (-1) := by rw [← h]
    _ = 0 := by ring

lemma exists_nonsquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ x : ZMod p, x ^ 2 ≠ d := by
  let f : (ZMod p)ˣ → (ZMod p)ˣ := fun x => x ^ 2
  have hni : ¬ Function.Injective f := by
    intro hinj
    have h1 : f (-1) = f 1 := by simp [f]
    have h2 : (-1 : (ZMod p)ˣ) = 1 := hinj h1
    have h3 : (-1 : ZMod p) = 1 := congrArg Units.val h2
    exact one_ne_neg_one_zmod hp2 h3.symm
  have hns : ¬ Function.Surjective f := fun hs => hni (Finite.injective_iff_surjective.mpr hs)
  rw [Function.Surjective] at hns
  push Not at hns
  rcases hns with ⟨u, hu⟩
  refine ⟨u.val, u.ne_zero, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; simp at hx; exact u.ne_zero hx.symm
  apply hu (Units.mk0 x hx0)
  ext
  simpa [f] using hx

lemma nonsquare_ratio_is_square {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {d a : ZMod p} (hd0 : d ≠ 0) (hd : ∀ x : ZMod p, x ^ 2 ≠ d)
    (ha0 : a ≠ 0) (ha : ∀ x : ZMod p, x ^ 2 ≠ a) :
    ∃ c : ZMod p, c ≠ 0 ∧ c ^ 2 * d = a := by
  let f : (ZMod p)ˣ → (ZMod p)ˣ := fun x => x ^ 2
  let S : Finset (ZMod p)ˣ := Finset.univ.image f
  have hcard : 2 * S.card = Fintype.card (ZMod p)ˣ := by
    have hfib : ∀ y ∈ S, (Finset.univ.filter (fun x => f x = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
      have hset : Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ 2 = x₀ ^ 2) = {x₀, -x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          have hval : (x : ZMod p) ^ 2 = (x₀ : ZMod p) ^ 2 := congrArg Units.val h
          have hmul : ((x : ZMod p) - x₀) * ((x : ZMod p) + x₀) = 0 := by
            linear_combination hval
          rcases mul_eq_zero.mp hmul with h1 | h1
          · left; ext; exact sub_eq_zero.mp h1
          · right; ext; exact eq_neg_of_add_eq_zero_left h1
        · rintro (rfl | rfl) <;> simp
      rw [hset, Finset.card_pair]
      intro h
      have hval : (x₀ : ZMod p) = -(x₀ : ZMod p) := congrArg Units.val h
      have h2 : (2 : ZMod p) * x₀ = 0 := by linear_combination hval
      rcases mul_eq_zero.mp h2 with h20 | hx0
      · exact two_ne_zero_zmod hp2 h20
      · exact x₀.ne_zero hx0
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S)
      (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  let u : (ZMod p)ˣ := Units.mk0 d hd0
  let T : Finset (ZMod p)ˣ := S.image (u * ·)
  have hTcard : T.card = S.card :=
    Finset.card_image_of_injective S (mul_right_injective u)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro y hyS hyT
    rcases Finset.mem_image.mp hyS with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hyT with ⟨y', hy'S, hy'eq⟩
    rcases Finset.mem_image.mp hy'S with ⟨x₂, _, rfl⟩
    have hux : u = (x₁ * x₂⁻¹) ^ 2 := by
      have h1 : u * x₂ ^ 2 = x₁ ^ 2 := hy'eq
      rw [mul_pow, inv_pow, ← h1]
      group
    have hval : ((x₁ * x₂⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 = d := by
      have h2 := congrArg Units.val hux
      change d = ((x₁ * x₂⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 at h2
      exact h2.symm
    exact hd (x₁ * x₂⁻¹ : (ZMod p)ˣ).val hval
  have huniv : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hTcard, ← two_mul, hcard]
  let v : (ZMod p)ˣ := Units.mk0 a ha0
  have hv_mem : v ∈ S ∪ T := by rw [huniv]; exact Finset.mem_univ v
  rcases Finset.mem_union.mp hv_mem with hvS | hvT
  · rcases Finset.mem_image.mp hvS with ⟨x, _, hx⟩
    have hval : (x : ZMod p) ^ 2 = a := by
      have h2 := congrArg Units.val hx
      exact h2
    exact (ha x.val hval).elim
  · rcases Finset.mem_image.mp hvT with ⟨y, hyS, hy⟩
    rcases Finset.mem_image.mp hyS with ⟨x, _, rfl⟩
    refine ⟨x.val, x.ne_zero, ?_⟩
    have hval := congrArg Units.val hy
    change d * (x : ZMod p) ^ 2 = a at hval
    rwa [mul_comm] at hval

noncomputable def nonSq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ZMod p :=
  Classical.choose (exists_nonsquare (p := p) hp2)

lemma nonSq_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : nonSq p hp2 ≠ 0 :=
  (Classical.choose_spec (exists_nonsquare (p := p) hp2)).1

lemma sq_ne_nonSq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    x ^ 2 ≠ nonSq p hp2 :=
  (Classical.choose_spec (exists_nonsquare (p := p) hp2)).2 x

noncomputable def nonSqOrZero (p : ℕ) [Fact p.Prime] : ZMod p :=
  if h : p = 2 then 0 else nonSq p h

lemma nonSqOrZero_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    nonSqOrZero p = nonSq p hp2 := by
  simp [nonSqOrZero, hp2]

lemma one_add_pow_prime {p : ℕ} [hp : Fact p.Prime] (X : Mat p) :
    (1 + X) ^ p = 1 + X ^ p := by
  rw [(Commute.one_left X).add_pow]
  have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk0 | hkp
    · rw [hk0]; exact Finset.mem_range.mpr (Nat.succ_pos p)
    · rw [hkp]; exact Finset.mem_range.mpr (Nat.lt_succ_self p)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hp.out.ne_zero.symm]
    simp [add_comm]
  · intro k hk hnot
    have hkp : k < p + 1 := Finset.mem_range.mp hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hk0 : k ≠ 0 := hnot.1
    have hklt : k < p := by omega
    have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self hk0 hklt
    have hcz : ((p.choose k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hz : ((p.choose k : ℕ) : Mat p) = 0 := by
      ext i j
      simp [Matrix.natCast_apply, hcz]
    rw [hz, mul_zero]

lemma sub_one_pow_prime {p : ℕ} [Fact p.Prime] (A : Mat p) :
    (A - 1) ^ p = A ^ p - 1 := by
  have h1 : A = 1 + (A - 1) := by abel
  have h2 := one_add_pow_prime (A - 1)
  rw [← h1] at h2
  exact eq_sub_of_add_eq' h2.symm

lemma pow_eq_zero_of_le {p : ℕ} {X : Mat p} {k m : ℕ} (h : X ^ k = 0) (hle : k ≤ m) :
    X ^ m = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, h, zero_mul]

lemma one_add_pow_of_sq_zero {p : ℕ} {X : Mat p} (hX : X ^ 2 = 0) (n : ℕ) :
    (1 + X) ^ n = 1 + (n : ZMod p) • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc,
      ← sq, hX, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel

lemma one_add_pow_of_cube_zero {p : ℕ} {X : Mat p} (hX : X ^ 3 = 0) (n : ℕ) :
    (1 + X) ^ n = 1 + (n : ZMod p) • X + (n.choose 2 : ZMod p) • X ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have hX2X : X ^ 2 * X = 0 := by rw [← pow_succ, hX]
    have hXX : X * X = X ^ 2 := (sq X).symm
    have hch : ((n + 1).choose 2 : ZMod p) = (n.choose 2 : ZMod p) + (n : ZMod p) := by
      have h1 : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [← Nat.cast_add]; exact congrArg Nat.cast h1
    calc (1 + (n : ZMod p) • X + (n.choose 2 : ZMod p) • X ^ 2) * (1 + X)
        = (1 + (n : ZMod p) • X + (n.choose 2 : ZMod p) • X ^ 2) +
          (X + (n : ZMod p) • (X * X) + (n.choose 2 : ZMod p) • (X ^ 2 * X)) := by
          simp only [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc]
      _ = 1 + ((n : ZMod p) + 1) • X + ((n.choose 2 : ZMod p) + (n : ZMod p)) • X ^ 2 := by
          rw [hXX, hX2X, smul_zero, add_zero, add_smul, add_smul, one_smul]
          abel
      _ = 1 + ((n + 1 : ℕ) : ZMod p) • X + (((n + 1).choose 2 : ℕ) : ZMod p) • X ^ 2 := by
          rw [hch]; push_cast; rfl

lemma one_add_pow_of_four_zero {p : ℕ} {X : Mat p} (hX : X ^ 4 = 0) (n : ℕ) :
    (1 + X) ^ n = 1 + (n : ZMod p) • X + (n.choose 2 : ZMod p) • X ^ 2 +
      (n.choose 3 : ZMod p) • X ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have hX3X : X ^ 3 * X = 0 := by rw [← pow_succ, hX]
    have hX2X : X ^ 2 * X = X ^ 3 := (pow_succ X 2).symm
    have hXX : X * X = X ^ 2 := (sq X).symm
    have hch2 : ((n + 1).choose 2 : ZMod p) = (n.choose 2 : ZMod p) + (n : ZMod p) := by
      have h1 : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [← Nat.cast_add]; exact congrArg Nat.cast h1
    have hch3 : ((n + 1).choose 3 : ZMod p) = (n.choose 3 : ZMod p) + (n.choose 2 : ZMod p) := by
      have h1 : (n + 1).choose 3 = n.choose 3 + n.choose 2 := by
        rw [Nat.choose_succ_succ, add_comm]
      rw [← Nat.cast_add]; exact congrArg Nat.cast h1
    calc (1 + (n : ZMod p) • X + (n.choose 2 : ZMod p) • X ^ 2 +
            (n.choose 3 : ZMod p) • X ^ 3) * (1 + X)
        = (1 + (n : ZMod p) • X + (n.choose 2 : ZMod p) • X ^ 2 +
            (n.choose 3 : ZMod p) • X ^ 3) +
          (X + (n : ZMod p) • (X * X) + (n.choose 2 : ZMod p) • (X ^ 2 * X) +
            (n.choose 3 : ZMod p) • (X ^ 3 * X)) := by
          simp only [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc]
      _ = 1 + ((n : ZMod p) + 1) • X + ((n.choose 2 : ZMod p) + (n : ZMod p)) • X ^ 2 +
          ((n.choose 3 : ZMod p) + (n.choose 2 : ZMod p)) • X ^ 3 := by
          rw [hXX, hX2X, hX3X, smul_zero, add_zero, add_smul, add_smul, add_smul, one_smul]
          abel
      _ = 1 + ((n + 1 : ℕ) : ZMod p) • X + (((n + 1).choose 2 : ℕ) : ZMod p) • X ^ 2 +
          (((n + 1).choose 3 : ℕ) : ZMod p) • X ^ 3 := by
          rw [hch2, hch3]; push_cast; rfl

lemma nilpotent_pow_four {p : ℕ} [hp : Fact p.Prime] {X : Mat p} (hX : X ^ p = 0) :
    X ^ 4 = 0 := by
  let K : ℕ → Submodule (ZMod p) (Vec p) := fun k => LinearMap.ker (Matrix.toLin' (X ^ k))
  have hKp : K p = ⊤ := by
    ext v
    simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply, hX, Matrix.zero_mulVec,
      Submodule.mem_top]
  have hmono : ∀ k, K k ≤ K (k + 1) := by
    intro k v hv
    simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hstab : ∀ k, K k = K (k + 1) → ∀ m ≥ k, K m = K k := by
    intro k hk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      apply le_antisymm
      · intro v hv
        have hXv : X.mulVec v ∈ K (k + d) := by
          simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
          rw [Matrix.mulVec_mulVec, ← pow_succ]
          simpa [Nat.add_assoc] using hv
        rw [ih (Nat.le_add_right k d)] at hXv
        have hv1 : v ∈ K (k + 1) := by
          simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply] at hXv ⊢
          rw [pow_succ, ← Matrix.mulVec_mulVec]
          exact hXv
        rwa [← hk] at hv1
      · exact (ih (Nat.le_add_right k d)).symm.le.trans (hmono (k + d))
  have htop : K 4 = ⊤ := by
    by_cases h0 : K 0 = K 1
    · have hK0 : K 0 = ⊤ := (hstab 0 h0 p (Nat.zero_le p)).symm.trans hKp
      exact le_antisymm le_top (hK0 ▸ (hmono 0).trans ((hmono 1).trans ((hmono 2).trans (hmono 3))))
    · by_cases h1 : K 1 = K 2
      · have hK1 : K 1 = ⊤ := (hstab 1 h1 p hp.out.one_le).symm.trans hKp
        exact le_antisymm le_top (hK1 ▸ (hmono 1).trans ((hmono 2).trans (hmono 3)))
      · by_cases h2 : K 2 = K 3
        · have hK2 : K 2 = ⊤ := (hstab 2 h2 p hp.out.two_le).symm.trans hKp
          exact le_antisymm le_top (hK2 ▸ (hmono 2).trans (hmono 3))
        · by_cases h3 : K 3 = K 4
          · by_cases hp3 : 3 ≤ p
            · have hK3 : K 3 = ⊤ := (hstab 3 h3 p hp3).symm.trans hKp
              exact le_antisymm le_top (hK3 ▸ hmono 3)
            · have hp2 : p = 2 := by have := hp.out.two_le; omega
              have hX4 : X ^ 4 = 0 := pow_eq_zero_of_le hX (by omega)
              ext v
              simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply, hX4, Matrix.zero_mulVec,
                Submodule.mem_top]
          · have hf0 : Module.finrank (ZMod p) (K 0) < Module.finrank (ZMod p) (K 1) :=
              Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono 0) h0)
            have hf1 : Module.finrank (ZMod p) (K 1) < Module.finrank (ZMod p) (K 2) :=
              Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono 1) h1)
            have hf2 : Module.finrank (ZMod p) (K 2) < Module.finrank (ZMod p) (K 3) :=
              Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono 2) h2)
            have hf3 : Module.finrank (ZMod p) (K 3) < Module.finrank (ZMod p) (K 4) :=
              Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono 3) h3)
            have hf4 : Module.finrank (ZMod p) (K 4) ≤ Module.finrank (ZMod p) (Vec p) :=
              Submodule.finrank_le (K 4)
            have hfv : Module.finrank (ZMod p) (Vec p) = 4 := by simp [Vec]
            exact Submodule.eq_top_of_finrank_eq (by omega)
  ext i j
  have hv : Pi.single j (1 : ZMod p) ∈ K 4 := by rw [htop]; trivial
  simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply] at hv
  have := congrFun hv i
  simpa [Matrix.mulVec_single] using this

def toMat {p : ℕ} (u : MulAut (V p)) : Mat p :=
  fun i j => Multiplicative.toAdd (u (Multiplicative.ofAdd (Pi.single j 1))) i

lemma toAdd_aut_apply {p : ℕ} [Fact p.Prime] (u : MulAut (V p)) (v : Vec p) :
    Multiplicative.toAdd (u (Multiplicative.ofAdd v)) = (toMat u).mulVec v := by
  let g : Vec p →+ Vec p :=
    { toFun := fun x => Multiplicative.toAdd (u (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y => by simp [ofAdd_add] }
  have hv : v = ∑ j : Fin 4, (v j).val • (Pi.single j 1 : Vec p) := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ZMod.natCast_zmod_val, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hg : g v = ∑ j : Fin 4, (v j).val • g (Pi.single j 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => map_nsmul g (v j).val (Pi.single j 1)
  change g v = (toMat u).mulVec v
  rw [hg]
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val,
    Matrix.mulVec, dotProduct, toMat, g]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

def matAutEquiv (p : ℕ) [Fact p.Prime] : (Mat p)ˣ ≃* MulAut (V p) where
  toFun M :=
    { toFun := fun x => Multiplicative.ofAdd (M.val.mulVec (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd ((M⁻¹ : (Mat p)ˣ).val.mulVec (Multiplicative.toAdd x))
      left_inv := fun x => by simp [Matrix.mulVec_mulVec]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec]
      map_mul' := fun x y => by simp [toAdd_mul, Matrix.mulVec_add, ofAdd_add] }
  invFun u :=
    { val := toMat u
      inv := toMat u⁻¹
      val_inv := by
        ext i j
        have h1 : (toMat u * toMat u⁻¹).mulVec (Pi.single j 1) = Pi.single j 1 := by
          rw [← Matrix.mulVec_mulVec, ← toAdd_aut_apply, ← toAdd_aut_apply]
          simp
        have h2 := congrFun h1 i
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
      inv_val := by
        ext i j
        have h1 : (toMat u⁻¹ * toMat u).mulVec (Pi.single j 1) = Pi.single j 1 := by
          rw [← Matrix.mulVec_mulVec, ← toAdd_aut_apply, ← toAdd_aut_apply]
          simp
        have h2 := congrFun h1 i
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h2 }
  left_inv M := by
    ext i j
    simp [toMat, Matrix.mulVec_single]
  right_inv u := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd ((toMat u).mulVec (Multiplicative.toAdd x)) = u x
    rw [← toAdd_aut_apply]
    simp
  map_mul' M N := by
    apply MulEquiv.ext
    intro x
    simp [Matrix.mulVec_mulVec]

lemma toMat_matAutEquiv {p : ℕ} [Fact p.Prime] (M : (Mat p)ˣ) :
    toMat (matAutEquiv p M) = M.val := by
  have := (matAutEquiv p).left_inv M
  exact congrArg Units.val this

lemma toMat_mul {p : ℕ} [Fact p.Prime] (u v : MulAut (V p)) :
    toMat (u * v) = toMat u * toMat v := by
  have := (matAutEquiv p).symm.map_mul u v
  exact congrArg Units.val this

lemma toMat_one {p : ℕ} [Fact p.Prime] : toMat (1 : MulAut (V p)) = 1 := by
  have := (matAutEquiv p).symm.map_one
  exact congrArg Units.val this

lemma toMat_inv {p : ℕ} [Fact p.Prime] (u : MulAut (V p)) :
    toMat u⁻¹ = ((matAutEquiv p).symm u)⁻¹.val := by
  have := (matAutEquiv p).symm.map_inv u
  exact congrArg Units.val this

lemma toMat_pow {p : ℕ} [Fact p.Prime] (u : MulAut (V p)) (n : ℕ) :
    toMat (u ^ n) = (toMat u) ^ n := by
  induction n with
  | zero => simp [toMat_one]
  | succ n ih => rw [pow_succ, pow_succ, toMat_mul, ih]

lemma toMat_injective {p : ℕ} [Fact p.Prime] : Function.Injective (toMat (p := p)) := by
  intro u v h
  apply (matAutEquiv p).symm.injective
  ext i j
  exact congrFun (congrFun h i) j

def h0 (p : ℕ) : H p := Multiplicative.ofAdd ![1, 0]
def h1 (p : ℕ) : H p := Multiplicative.ofAdd ![0, 1]

lemma H_eq_pow_mul_pow {p : ℕ} [Fact p.Prime] (h : H p) :
    h = (h0 p) ^ ((Multiplicative.toAdd h) 0).val *
        (h1 p) ^ ((Multiplicative.toAdd h) 1).val := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> simp [h0, h1, toAdd_mul, toAdd_pow]

lemma H_pow_p {p : ℕ} [Fact p.Prime] (h : H p) : h ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  ext i
  simp [toAdd_pow]

lemma H_closure_gens {p : ℕ} [Fact p.Prime] :
    Subgroup.closure ({h0 p, h1 p} : Set (H p)) = ⊤ := by
  rw [eq_top_iff]
  intro h _
  rw [H_eq_pow_mul_pow h]
  exact Subgroup.mul_mem _
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

lemma card_H {p : ℕ} [Fact p.Prime] : Nat.card (H p) = p ^ 2 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Multiplicative (Fin 2 → ZMod p)) = p ^ 2
  rw [Fintype.card_congr Multiplicative.toAdd]
  simp [ZMod.card]

lemma pow_mod_eq {M : Type*} [Monoid M] {x : M} {p : ℕ} (hx : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

def unitOfPowOne {p : ℕ} [hp : Fact p.Prime] {A : Mat p} (hA : A ^ p = 1) : (Mat p)ˣ where
  val := A
  inv := A ^ (p - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel hp.out.pos, hA]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hA]

def mkAction {p : ℕ} [hp : Fact p.Prime] (A B : Mat p)
    (hA : A ^ p = 1) (hB : B ^ p = 1) (hAB : A * B = B * A)
    (hinj : ∀ a b : ZMod p, A ^ a.val * B ^ b.val = 1 → a = 0 ∧ b = 0) : Action p :=
  let Au : (Mat p)ˣ := unitOfPowOne hA
  let Bu : (Mat p)ˣ := unitOfPowOne hB
  let hAu : Au ^ p = 1 := by ext i j; exact congrFun (congrFun hA i) j
  let hBu : Bu ^ p = 1 := by ext i j; exact congrFun (congrFun hB i) j
  let hcomm : Commute Au Bu := by ext i j; exact congrFun (congrFun hAB i) j
  let hom : H p →* (Mat p)ˣ :=
    { toFun := fun h =>
        Au ^ ((Multiplicative.toAdd h) 0).val * Bu ^ ((Multiplicative.toAdd h) 1).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Pi.add_apply]
        have h0eq : Au ^ ((Multiplicative.toAdd x 0 + Multiplicative.toAdd y 0).val) =
            Au ^ (Multiplicative.toAdd x 0).val * Au ^ (Multiplicative.toAdd y 0).val := by
          rw [ZMod.val_add, pow_mod_eq hAu, pow_add]
        have h1eq : Bu ^ ((Multiplicative.toAdd x 1 + Multiplicative.toAdd y 1).val) =
            Bu ^ (Multiplicative.toAdd x 1).val * Bu ^ (Multiplicative.toAdd y 1).val := by
          rw [ZMod.val_add, pow_mod_eq hBu, pow_add]
        rw [h0eq, h1eq]
        have hc : Commute (Au ^ (Multiplicative.toAdd y 0).val)
            (Bu ^ (Multiplicative.toAdd x 1).val) :=
          (hcomm.pow_left _).pow_right _
        calc Au ^ (Multiplicative.toAdd x 0).val * Au ^ (Multiplicative.toAdd y 0).val *
              (Bu ^ (Multiplicative.toAdd x 1).val * Bu ^ (Multiplicative.toAdd y 1).val)
            = Au ^ (Multiplicative.toAdd x 0).val *
              (Au ^ (Multiplicative.toAdd y 0).val * Bu ^ (Multiplicative.toAdd x 1).val) *
              Bu ^ (Multiplicative.toAdd y 1).val := by group
          _ = Au ^ (Multiplicative.toAdd x 0).val *
              (Bu ^ (Multiplicative.toAdd x 1).val * Au ^ (Multiplicative.toAdd y 0).val) *
              Bu ^ (Multiplicative.toAdd y 1).val := by rw [hc.eq]
          _ = _ := by group }
  ⟨(matAutEquiv p).toMonoidHom.comp hom, by
    intro x y hxy
    have hxy' : hom x = hom y := (matAutEquiv p).injective hxy
    have h1 : hom (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy', mul_inv_cancel]
    have hmat : A ^ ((Multiplicative.toAdd (x * y⁻¹)) 0).val *
        B ^ ((Multiplicative.toAdd (x * y⁻¹)) 1).val = 1 := by
      have := congrArg Units.val h1
      simpa [hom, Au, Bu, unitOfPowOne] using this
    obtain ⟨ha0, hb0⟩ := hinj _ _ hmat
    have hxy1 : x * y⁻¹ = 1 := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i <;> simp [ha0, hb0]
    exact eq_of_mul_inv_eq_one hxy1⟩

lemma toMat_mkAction {p : ℕ} [Fact p.Prime] (A B : Mat p)
    (hA : A ^ p = 1) (hB : B ^ p = 1) (hAB : A * B = B * A)
    (hinj : ∀ a b : ZMod p, A ^ a.val * B ^ b.val = 1 → a = 0 ∧ b = 0) (h : H p) :
    toMat ((mkAction A B hA hB hAB hinj).val h) =
      A ^ ((Multiplicative.toAdd h) 0).val * B ^ ((Multiplicative.toAdd h) 1).val := by
  change toMat ((matAutEquiv p) ((unitOfPowOne hA) ^ ((Multiplicative.toAdd h) 0).val *
    (unitOfPowOne hB) ^ ((Multiplicative.toAdd h) 1).val)) = _
  rw [toMat_matAutEquiv]
  simp [unitOfPowOne]

lemma toMat_mkAction_h0 {p : ℕ} [Fact p.Prime] (A B : Mat p)
    (hA : A ^ p = 1) (hB : B ^ p = 1) (hAB : A * B = B * A)
    (hinj : ∀ a b : ZMod p, A ^ a.val * B ^ b.val = 1 → a = 0 ∧ b = 0) :
    toMat ((mkAction A B hA hB hAB hinj).val (h0 p)) = A := by
  rw [toMat_mkAction]
  have hv : (1 : ZMod p).val = 1 := ZMod.val_one p
  simp [h0, hv]

lemma toMat_mkAction_h1 {p : ℕ} [Fact p.Prime] (A B : Mat p)
    (hA : A ^ p = 1) (hB : B ^ p = 1) (hAB : A * B = B * A)
    (hinj : ∀ a b : ZMod p, A ^ a.val * B ^ b.val = 1 → a = 0 ∧ b = 0) :
    toMat ((mkAction A B hA hB hAB hinj).val (h1 p)) = B := by
  rw [toMat_mkAction]
  have hv : (1 : ZMod p).val = 1 := ZMod.val_one p
  simp [h1, hv]

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let ι : A → B := fun a => ⟨a.1, hle a.2⟩
  have hinj : Function.Injective ι := fun a₁ a₂ h => Subtype.ext (congrArg (fun x : B => x.1) h)
  have hfc : Fintype.card A = Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
  have hsurj : Function.Surjective ι :=
    ((Fintype.bijective_iff_injective_and_card ι).mpr ⟨hinj, hfc⟩).2
  apply le_antisymm hle
  intro b hb
  obtain ⟨⟨a, ha⟩, hab⟩ := hsurj ⟨b, hb⟩
  have : a = b := congrArg Subtype.val hab
  rwa [← this]

lemma imageClass_refl {p : ℕ} (f : Action p) : f ∈ imageClass p f := by
  refine ⟨1, ?_⟩
  ext x
  simp [Subgroup.mem_map]

lemma imageClass_symm {p : ℕ} {f g : Action p} (h : g ∈ imageClass p f) :
    f ∈ imageClass p g := by
  rcases h with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  rw [← hu, Subgroup.map_map]
  have hc : (MulAut.conj u⁻¹).toMonoidHom.comp (MulAut.conj u).toMonoidHom = MonoidHom.id _ := by
    ext x; simp [MulAut.conj_apply]
  rw [hc, Subgroup.map_id]

lemma imageClass_trans {p : ℕ} {f g k : Action p}
    (h1 : g ∈ imageClass p f) (h2 : k ∈ imageClass p g) :
    k ∈ imageClass p f := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨v * u, ?_⟩
  have hc : (MulAut.conj (v * u)).toMonoidHom =
      (MulAut.conj v).toMonoidHom.comp (MulAut.conj u).toMonoidHom := by
    ext x; simp [MulAut.conj_apply, mul_assoc]
  rw [hc, ← Subgroup.map_map, hu, hv]

lemma imageClass_eq_iff {p : ℕ} {f g : Action p} :
    imageClass p f = imageClass p g ↔ g ∈ imageClass p f := by
  constructor
  · intro h; rw [h]; exact imageClass_refl g
  · intro h
    ext k
    exact ⟨fun hk => imageClass_trans (imageClass_symm h) hk,
           fun hk => imageClass_trans h hk⟩

lemma abstractClass_refl {p : ℕ} (f : Action p) : f ∈ abstractClass p f :=
  ⟨MulEquiv.refl _⟩

lemma abstractClass_symm {p : ℕ} {f g : Action p} (h : g ∈ abstractClass p f) :
    f ∈ abstractClass p g :=
  let ⟨e⟩ := h; ⟨e.symm⟩

lemma abstractClass_trans {p : ℕ} {f g k : Action p}
    (h1 : g ∈ abstractClass p f) (h2 : k ∈ abstractClass p g) :
    k ∈ abstractClass p f :=
  let ⟨e1⟩ := h1; let ⟨e2⟩ := h2; ⟨e1.trans e2⟩

lemma abstractClass_eq_iff {p : ℕ} {f g : Action p} :
    abstractClass p f = abstractClass p g ↔ g ∈ abstractClass p f := by
  constructor
  · intro h; rw [h]; exact abstractClass_refl g
  · intro h
    ext k
    exact ⟨fun hk => abstractClass_trans (abstractClass_symm h) hk,
           fun hk => abstractClass_trans h hk⟩

lemma imageClass_subset_abstractClass {p : ℕ} {f g : Action p}
    (h : g ∈ imageClass p f) : g ∈ abstractClass p f := by
  rcases h with ⟨u, hu⟩
  let ef : H p ≃* f.val.range :=
    MulEquiv.ofBijective f.val.rangeRestrict
      ⟨fun a b hab => f.property (congrArg Subtype.val hab), f.val.rangeRestrict_surjective⟩
  let eg : H p ≃* g.val.range :=
    MulEquiv.ofBijective g.val.rangeRestrict
      ⟨fun a b hab => g.property (congrArg Subtype.val hab), g.val.rangeRestrict_surjective⟩
  let econj : f.val.range ≃* g.val.range :=
    ((MulAut.conj u).subgroupMap f.val.range).trans (MulEquiv.subgroupCongr hu)
  let φ : H p ≃* H p := (ef.trans econj).trans eg.symm
  have hφ : ∀ x : H p, g.val (φ x) = MulAut.conj u (f.val x) := by
    intro x
    have h1 : eg (φ x) = econj (ef x) := by simp [φ]
    exact congrArg Subtype.val h1
  refine ⟨{
    toFun := fun z => ⟨u z.left, φ z.right⟩
    invFun := fun z => ⟨u⁻¹ z.left, φ.symm z.right⟩
    left_inv := fun z => by cases z; simp
    right_inv := fun z => by cases z; simp
    map_mul' := fun x y => by
      ext
      · simp only [SemidirectProduct.mul_left, map_mul]
        rw [hφ x.right, MulAut.conj_apply]
        simp
      · simp [SemidirectProduct.mul_right] }⟩

lemma card_classes_eq {p : ℕ} {ι : Type} [Fintype ι] (rep : ι → Action p)
    (hexh : ∀ f : Action p, ∃ i : ι, f ∈ imageClass p (rep i))
    (hinj : ∀ i j : ι, rep j ∈ abstractClass p (rep i) → i = j) :
    Nat.card (Set.range (abstractClass p)) = Fintype.card ι ∧
    Nat.card (Set.range (imageClass p)) = Fintype.card ι := by
  have habs : Function.Bijective (fun i : ι => (⟨abstractClass p (rep i), ⟨rep i, rfl⟩⟩ :
      Set.range (abstractClass p))) := by
    constructor
    · intro i j hij
      have h1 : abstractClass p (rep i) = abstractClass p (rep j) := congrArg Subtype.val hij
      exact hinj i j (abstractClass_eq_iff.mp h1)
    · rintro ⟨_, f, rfl⟩
      rcases hexh f with ⟨i, hi⟩
      refine ⟨i, Subtype.ext ?_⟩
      exact abstractClass_eq_iff.mpr (imageClass_subset_abstractClass hi)
  have himg : Function.Bijective (fun i : ι => (⟨imageClass p (rep i), ⟨rep i, rfl⟩⟩ :
      Set.range (imageClass p))) := by
    constructor
    · intro i j hij
      have h1 : imageClass p (rep i) = imageClass p (rep j) := congrArg Subtype.val hij
      exact hinj i j (imageClass_subset_abstractClass (imageClass_eq_iff.mp h1))
    · rintro ⟨_, f, rfl⟩
      rcases hexh f with ⟨i, hi⟩
      refine ⟨i, Subtype.ext ?_⟩
      exact imageClass_eq_iff.mpr hi
  exact ⟨(Nat.card_congr (Equiv.ofBijective _ habs)).symm.trans (Nat.card_eq_fintype_card),
         (Nat.card_congr (Equiv.ofBijective _ himg)).symm.trans (Nat.card_eq_fintype_card)⟩

lemma mem_imageClass_of_basis {p : ℕ} [Fact p.Prime] {f g : Action p}
    (e : Fin 4 → Vec p) (hli : LinearIndependent (ZMod p) e) (k0 k1 : H p)
    (h0eq : ∀ j : Fin 4, (toMat (f.val k0) - 1).mulVec (e j) =
        ∑ r : Fin 4, (toMat (g.val (h0 p)) - 1) r j • e r)
    (h1eq : ∀ j : Fin 4, (toMat (f.val k1) - 1).mulVec (e j) =
        ∑ r : Fin 4, (toMat (g.val (h1 p)) - 1) r j • e r) :
    f ∈ imageClass p g := by
  let P : Mat p := fun r j => e j r
  have hP_single : ∀ j : Fin 4, P.mulVec (Pi.single j 1) = e j := by
    intro j; ext r
    simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hP_inj : Function.Injective (Matrix.toLin' P) := by
    intro x y hxy
    have h0 : P.mulVec (x - y) = 0 := by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_sub, sub_eq_zero] using hxy
    have hsum : ∑ j : Fin 4, (x j - y j) • e j = 0 := by
      ext r
      have hr := congrFun h0 r
      simpa [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr
    have hzero := (Fintype.linearIndependent_iff.mp hli) (fun j => x j - y j) hsum
    ext j
    exact sub_eq_zero.mp (hzero j)
  have hP_bij : Function.Bijective (Matrix.toLin' P) :=
    ⟨hP_inj, Finite.injective_iff_surjective.mp hP_inj⟩
  let eLin : Vec p ≃ₗ[ZMod p] Vec p := LinearEquiv.ofBijective (Matrix.toLin' P) hP_bij
  let Q : Mat p := LinearMap.toMatrix' eLin.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    exact eLin.apply_symm_apply v
  have hQP : Q * P = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    exact eLin.symm_apply_apply v
  let Pu : (Mat p)ˣ := ⟨P, Q, hPQ, hQP⟩
  let u : MulAut (V p) := matAutEquiv p Pu
  have hconj_eq : ∀ (a : MulAut (V p)) (b : MulAut (V p)),
      (∀ j : Fin 4, (toMat b - 1).mulVec (e j) = ∑ r : Fin 4, (toMat a - 1) r j • e r) →
      MulAut.conj u a = b := by
    intro a b hab
    apply toMat_injective
    have hmat : P * toMat a = toMat b * P := by
      have hsub : P * (toMat a - 1) = (toMat b - 1) * P := by
        ext r j
        have h1 : (P * (toMat a - 1)).mulVec (Pi.single j 1) =
            ((toMat b - 1) * P).mulVec (Pi.single j 1) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_single, hab j]
          ext s
          simp [P, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply, mul_comm]
        have h2 := congrFun h1 r
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
      have hsub2 : P * toMat a - P = toMat b * P - P := by
        simpa [mul_sub, sub_mul] using hsub
      exact sub_left_inj.mp hsub2
    rw [MulAut.conj_apply, toMat_mul, toMat_mul, toMat_matAutEquiv, toMat_inv]
    have hinv : ((matAutEquiv p).symm u)⁻¹.val = Q := by
      simp [u, Pu]
    rw [hinv]
    change P * toMat a * Q = toMat b
    rw [hmat, mul_assoc, hPQ, mul_one]
  have h0c : MulAut.conj u (g.val (h0 p)) = f.val k0 := hconj_eq _ _ h0eq
  have h1c : MulAut.conj u (g.val (h1 p)) = f.val k1 := hconj_eq _ _ h1eq
  have hle : g.val.range.map (MulAut.conj u).toMonoidHom ≤ f.val.range := by
    rw [Subgroup.map_le_iff_le_comap]
    rintro _ ⟨h, rfl⟩
    have hmem : h ∈ Subgroup.closure ({h0 p, h1 p} : Set (H p)) := by
      rw [H_closure_gens]; trivial
    refine Subgroup.closure_induction (p := fun x _ => MulAut.conj u (g.val x) ∈ f.val.range)
      ?_ ?_ ?_ ?_ hmem
    · rintro x (rfl | rfl)
      · rw [h0c]; exact ⟨k0, rfl⟩
      · rw [h1c]; exact ⟨k1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_mul, map_mul]
      exact f.val.range.mul_mem hx hy
    · intro x _ hx
      rw [map_inv, map_inv]
      exact f.val.range.inv_mem hx
  have hcard1 : Nat.card (g.val.range.map (MulAut.conj u).toMonoidHom) = p ^ 2 := by
    have e1 : H p ≃ g.val.range :=
      Equiv.ofBijective g.val.rangeRestrict
        ⟨fun a b hab => g.property (congrArg Subtype.val hab), g.val.rangeRestrict_surjective⟩
    have e2 : g.val.range ≃ g.val.range.map (MulAut.conj u).toMonoidHom :=
      ((MulAut.conj u).subgroupMap g.val.range).toEquiv
    rw [← Nat.card_congr (e1.trans e2), card_H]
  have hcard2 : Nat.card f.val.range = p ^ 2 := by
    have e1 : H p ≃ f.val.range :=
      Equiv.ofBijective f.val.rangeRestrict
        ⟨fun a b hab => f.property (congrArg Subtype.val hab), f.val.rangeRestrict_surjective⟩
    rw [← Nat.card_congr e1, card_H]
  have : Finite (MulAut (V p)) := Finite.of_equiv (Mat p)ˣ (matAutEquiv p).toEquiv
  exact ⟨u, subgroup_eq_of_le_of_card_eq hle (hcard1.trans hcard2.symm)⟩

/-! ### Part 2: The 12 Explicit Representatives -/

inductive ClassTag
  | c211Row
  | c211Col
  | c22Split
  | c22Unip
  | c22Irred
  | c31QSplit
  | c31Fix1
  | c31Fix2C2
  | c31Fix2C3
  | c31QAniso
  | c4Cube
  | c4Sq
  deriving DecidableEq

instance : Fintype ClassTag where
  elems := {.c211Row, .c211Col, .c22Split, .c22Unip, .c22Irred, .c31QSplit,
            .c31Fix1, .c31Fix2C2, .c31Fix2C3, .c31QAniso, .c4Cube, .c4Sq}
  complete := fun t => by cases t <;> simp

def active (p : ℕ) : ClassTag → Bool
  | .c211Row | .c211Col | .c22Split | .c22Unip | .c22Irred | .c31QSplit => true
  | .c31Fix1 | .c31Fix2C2 | .c31Fix2C3 | .c31QAniso => decide (3 ≤ p)
  | .c4Cube | .c4Sq => decide (5 ≤ p)

abbrev ActiveClass (p : ℕ) := {t : ClassTag // active p t = true}

lemma card_activeClass {p : ℕ} (hp : p.Prime) :
    Fintype.card (ActiveClass p) = if p = 2 then 6 else if p = 3 then 10 else 12 := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  · by_cases hp3 : p = 3
    · subst hp3; decide
    · have hp5 : 5 ≤ p := by
        have h2 := hp.two_le
        have hp4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      have hall : ∀ t : ClassTag, active p t = true := by
        intro t
        cases t <;> simp [active] <;> omega
      rw [if_neg hp2, if_neg hp3]
      have e : ActiveClass p ≃ ClassTag :=
        { toFun := Subtype.val
          invFun := fun t => ⟨t, hall t⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]
      decide

noncomputable def repX (p : ℕ) [Fact p.Prime] : ClassTag → Mat p
  | .c211Row   => E 0 1
  | .c211Col   => E 0 1
  | .c22Split  => E 0 2
  | .c22Unip   => E 0 2 + E 1 3
  | .c22Irred  => E 0 2 + E 1 3
  | .c31QSplit => E 1 3 + E 0 2
  | .c31Fix1   => E 0 1 + E 1 2
  | .c31Fix2C2 => E 0 1 + E 1 2
  | .c31Fix2C3 => E 0 1 + E 1 2
  | .c31QAniso => E 0 1 + E 1 2
  | .c4Cube    => E 0 1 + E 1 2 + E 2 3
  | .c4Sq      => E 0 1 + E 1 2 + E 2 3

noncomputable def repY (p : ℕ) [Fact p.Prime] : ClassTag → Mat p
  | .c211Row   => E 0 2
  | .c211Col   => E 2 1
  | .c22Split  => E 1 3
  | .c22Unip   => E 0 3
  | .c22Irred  => if p = 2 then E 0 3 + E 1 2 + E 1 3 else nonSqOrZero p • E 0 3 + E 1 2
  | .c31QSplit => E 2 3 + E 0 1
  | .c31Fix1   => E 0 3
  | .c31Fix2C2 => E 0 2
  | .c31Fix2C3 => E 3 2
  | .c31QAniso => (-nonSqOrZero p) • E 0 3 + E 3 2
  | .c4Cube    => E 0 3
  | .c4Sq      => E 0 2 + E 1 3

lemma repX_comm_repY {p : ℕ} [Fact p.Prime] (t : ClassTag) :
    repX p t * repY p t = repY p t * repX p t := by
  cases t with
  | c22Irred =>
    by_cases hp2 : p = 2 <;>
    simp [repX, repY, hp2, mul_add, add_mul, E_mul_E]
  | _ =>
    simp [repX, repY, mul_add, add_mul, E_mul_E]

lemma repX_pow_p {p : ℕ} [hp : Fact p.Prime] (t : ActiveClass p) :
    (repX p t.1) ^ p = 0 := by
  rcases t with ⟨t, ht⟩
  cases t with
  | c211Row | c211Col | c22Split | c22Unip | c22Irred | c31QSplit =>
    refine pow_eq_zero_of_le ?_ hp.out.two_le
    simp [sq, repX, mul_add, add_mul, E_mul_E]
  | c31Fix1 | c31Fix2C2 | c31Fix2C3 | c31QAniso =>
    have hp3 : 3 ≤ p := by simpa [active] using ht
    refine pow_eq_zero_of_le ?_ hp3
    simp [pow_succ, repX, mul_add, add_mul, E_mul_E]
  | c4Cube | c4Sq =>
    have hp5 : 5 ≤ p := by simpa [active] using ht
    refine pow_eq_zero_of_le ?_ (by omega : 4 ≤ p)
    simp [pow_succ, repX, mul_add, add_mul, E_mul_E]

lemma repY_pow_p {p : ℕ} [hp : Fact p.Prime] (t : ActiveClass p) :
    (repY p t.1) ^ p = 0 := by
  rcases t with ⟨t, ht⟩
  cases t with
  | c22Irred =>
    refine pow_eq_zero_of_le ?_ hp.out.two_le
    by_cases hp2 : p = 2 <;>
    simp [sq, repY, hp2, mul_add, add_mul, E_mul_E]
  | c31QAniso =>
    have hp3 : 3 ≤ p := by simpa [active] using ht
    refine pow_eq_zero_of_le ?_ hp3
    simp [pow_succ, repY, mul_add, add_mul, E_mul_E]
  | c211Row | c211Col | c22Split | c22Unip | c31QSplit | c31Fix1 | c31Fix2C2 | c31Fix2C3
  | c4Cube | c4Sq =>
    refine pow_eq_zero_of_le ?_ hp.out.two_le
    simp [sq, repY, mul_add, add_mul, E_mul_E]

lemma rep_pow_formula {p : ℕ} [Fact p.Prime] (t : ActiveClass p) (a b : ZMod p) :
    (1 + repX p t.1) ^ a.val * (1 + repY p t.1) ^ b.val =
    match t.1 with
    | .c211Row => 1 + a • E 0 1 + b • E 0 2
    | .c211Col => 1 + a • E 0 1 + b • E 2 1
    | .c22Split => 1 + a • E 0 2 + b • E 1 3
    | .c22Unip => 1 + a • (E 0 2 + E 1 3) + b • E 0 3
    | .c22Irred => 1 + a • (E 0 2 + E 1 3) +
        b • (if p = 2 then E 0 3 + E 1 2 + E 1 3 else nonSqOrZero p • E 0 3 + E 1 2)
    | .c31QSplit => 1 + a • (E 1 3 + E 0 2) + b • (E 2 3 + E 0 1) + (a * b) • E 0 3
    | .c31Fix1 => 1 + a • (E 0 1 + E 1 2) + (a.val.choose 2 : ZMod p) • E 0 2 + b • E 0 3
    | .c31Fix2C2 => 1 + a • (E 0 1 + E 1 2) + ((a.val.choose 2 : ZMod p) + b) • E 0 2
    | .c31Fix2C3 => 1 + a • (E 0 1 + E 1 2) + (a.val.choose 2 : ZMod p) • E 0 2 + b • E 3 2
    | .c31QAniso => 1 + a • (E 0 1 + E 1 2) +
        ((a.val.choose 2 : ZMod p) - nonSqOrZero p * (b.val.choose 2 : ZMod p)) • E 0 2 +
        b • ((-nonSqOrZero p) • E 0 3 + E 3 2)
    | .c4Cube => 1 + a • (E 0 1 + E 1 2 + E 2 3) + (a.val.choose 2 : ZMod p) • (E 0 2 + E 1 3) +
        ((a.val.choose 3 : ZMod p) + b) • E 0 3
    | .c4Sq => 1 + a • (E 0 1 + E 1 2 + E 2 3) +
        ((a.val.choose 2 : ZMod p) + b) • (E 0 2 + E 1 3) +
        ((a.val.choose 3 : ZMod p) + a * b) • E 0 3 := by
  rcases t with ⟨t, ht⟩
  cases t with
  | c211Row =>
    have hx2 : (repX p .c211Row) ^ 2 = 0 := by simp [sq, repX, E_mul_E]
    have hy2 : (repY p .c211Row) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    rw [one_add_pow_of_sq_zero hx2, one_add_pow_of_sq_zero hy2]
    simp [repX, repY, mul_add, add_mul, E_mul_E]
  | c211Col =>
    have hx2 : (repX p .c211Col) ^ 2 = 0 := by simp [sq, repX, E_mul_E]
    have hy2 : (repY p .c211Col) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    rw [one_add_pow_of_sq_zero hx2, one_add_pow_of_sq_zero hy2]
    simp [repX, repY, mul_add, add_mul, E_mul_E]
  | c22Split =>
    have hx2 : (repX p .c22Split) ^ 2 = 0 := by simp [sq, repX, E_mul_E]
    have hy2 : (repY p .c22Split) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    rw [one_add_pow_of_sq_zero hx2, one_add_pow_of_sq_zero hy2]
    simp [repX, repY, mul_add, add_mul, E_mul_E]
  | c22Unip =>
    have hx2 : (repX p .c22Unip) ^ 2 = 0 := by simp [sq, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c22Unip) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    rw [one_add_pow_of_sq_zero hx2, one_add_pow_of_sq_zero hy2]
    simp [repX, repY, mul_add, add_mul, E_mul_E]
  | c22Irred =>
    have hx2 : (repX p .c22Irred) ^ 2 = 0 := by simp [sq, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c22Irred) ^ 2 = 0 := by
      by_cases hp2 : p = 2 <;>
      simp [sq, repY, hp2, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_sq_zero hx2, one_add_pow_of_sq_zero hy2]
    by_cases hp2 : p = 2 <;>
    simp [repX, repY, hp2, mul_add, add_mul, E_mul_E]
  | c31QSplit =>
    have hx2 : (repX p .c31QSplit) ^ 2 = 0 := by simp [sq, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c31QSplit) ^ 2 = 0 := by simp [sq, repY, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_sq_zero hx2, one_add_pow_of_sq_zero hy2]
    simp [repX, repY, mul_add, add_mul, E_mul_E, smul_smul, add_assoc]
    rw [mul_comm b a]; abel
  | c31Fix1 =>
    have hx3 : (repX p .c31Fix1) ^ 3 = 0 := by simp [pow_succ, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c31Fix1) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    have hx2 : (repX p .c31Fix1) ^ 2 = E 0 2 := by simp [sq, repX, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_cube_zero hx3, one_add_pow_of_sq_zero hy2, hx2]
    simp [repX, repY, mul_add, add_mul, E_mul_E, add_assoc]
  | c31Fix2C2 =>
    have hx3 : (repX p .c31Fix2C2) ^ 3 = 0 := by simp [pow_succ, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c31Fix2C2) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    have hx2 : (repX p .c31Fix2C2) ^ 2 = E 0 2 := by simp [sq, repX, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_cube_zero hx3, one_add_pow_of_sq_zero hy2, hx2]
    simp only [ZMod.natCast_zmod_val, repX, repY, mul_add, add_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, E_mul_E, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero]
    rw [add_smul]; abel
  | c31Fix2C3 =>
    have hx3 : (repX p .c31Fix2C3) ^ 3 = 0 := by simp [pow_succ, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c31Fix2C3) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    have hx2 : (repX p .c31Fix2C3) ^ 2 = E 0 2 := by simp [sq, repX, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_cube_zero hx3, one_add_pow_of_sq_zero hy2, hx2]
    simp [repX, repY, mul_add, add_mul, E_mul_E, add_assoc]
  | c31QAniso =>
    have hx3 : (repX p .c31QAniso) ^ 3 = 0 := by simp [pow_succ, repX, mul_add, add_mul, E_mul_E]
    have hy3 : (repY p .c31QAniso) ^ 3 = 0 := by
      simp [pow_succ, repY, mul_add, add_mul, E_mul_E]
    have hx2 : (repX p .c31QAniso) ^ 2 = E 0 2 := by simp [sq, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c31QAniso) ^ 2 = (-nonSqOrZero p) • E 0 2 := by
      simp [sq, repY, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_cube_zero hx3, one_add_pow_of_cube_zero hy3, hx2, hy2]
    simp only [ZMod.natCast_zmod_val, repX, repY, mul_add, add_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, E_mul_E, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero, smul_smul]
    rw [sub_smul]
    have : (b.val.choose 2 : ZMod p) * -nonSqOrZero p = -(nonSqOrZero p * (b.val.choose 2 : ZMod p)) := by
      ring
    rw [this]; simp only [neg_smul]
    abel
  | c4Cube =>
    have hx4 : (repX p .c4Cube) ^ 4 = 0 := by simp [pow_succ, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c4Cube) ^ 2 = 0 := by simp [sq, repY, E_mul_E]
    have hx2 : (repX p .c4Cube) ^ 2 = E 0 2 + E 1 3 := by
      simp [sq, repX, mul_add, add_mul, E_mul_E]
    have hx3 : (repX p .c4Cube) ^ 3 = E 0 3 := by
      rw [pow_succ, hx2]; simp [repX, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_four_zero hx4, one_add_pow_of_sq_zero hy2, hx2, hx3]
    simp only [ZMod.natCast_zmod_val, repX, repY, mul_add, add_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, E_mul_E, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero]
    rw [add_smul]; abel
  | c4Sq =>
    have hx4 : (repX p .c4Sq) ^ 4 = 0 := by simp [pow_succ, repX, mul_add, add_mul, E_mul_E]
    have hy2 : (repY p .c4Sq) ^ 2 = 0 := by simp [sq, repY, mul_add, add_mul, E_mul_E]
    have hx2 : (repX p .c4Sq) ^ 2 = E 0 2 + E 1 3 := by
      simp [sq, repX, mul_add, add_mul, E_mul_E]
    have hx3 : (repX p .c4Sq) ^ 3 = E 0 3 := by
      rw [pow_succ, hx2]; simp [repX, mul_add, add_mul, E_mul_E]
    rw [one_add_pow_of_four_zero hx4, one_add_pow_of_sq_zero hy2, hx2, hx3]
    simp only [ZMod.natCast_zmod_val, repX, repY, mul_add, add_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, E_mul_E, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero]
    simp only [smul_add, add_smul, smul_smul]
    rw [mul_comm b a]; abel

lemma rep_inj_aux {p : ℕ} [Fact p.Prime] (t : ActiveClass p) (a b : ZMod p)
    (h : (1 + repX p t.1) ^ a.val * (1 + repY p t.1) ^ b.val = 1) :
    a = 0 ∧ b = 0 := by
  rw [rep_pow_formula t a b] at h
  rcases t with ⟨t, ht⟩
  cases t with
  | c211Row =>
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    simp [E_apply] at h01 h02
    exact ⟨h01, h02⟩
  | c211Col =>
    have h01 := congrFun (congrFun h 0) 1
    have h21 := congrFun (congrFun h 2) 1
    simp [E_apply] at h01 h21
    exact ⟨h01, h21⟩
  | c22Split =>
    have h02 := congrFun (congrFun h 0) 2
    have h13 := congrFun (congrFun h 1) 3
    simp [E_apply] at h02 h13
    exact ⟨h02, h13⟩
  | c22Unip =>
    have h02 := congrFun (congrFun h 0) 2
    have h03 := congrFun (congrFun h 0) 3
    simp [E_apply] at h02 h03
    exact ⟨h02, h03⟩
  | c22Irred =>
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    by_cases hp2 : p = 2 <;> simp [hp2, E_apply] at h02 h12
    · exact ⟨h02, h12⟩
    · exact ⟨h02, h12⟩
  | c31QSplit =>
    have h13 := congrFun (congrFun h 1) 3
    have h23 := congrFun (congrFun h 2) 3
    simp [E_apply] at h13 h23
    exact ⟨h13, h23⟩
  | c31Fix1 =>
    have h01 := congrFun (congrFun h 0) 1
    have h03 := congrFun (congrFun h 0) 3
    simp [E_apply] at h01 h03
    exact ⟨h01, h03⟩
  | c31Fix2C2 =>
    have h01 := congrFun (congrFun h 0) 1
    simp [E_apply] at h01
    subst h01
    have h02 := congrFun (congrFun h 0) 2
    simp [E_apply] at h02
    exact ⟨rfl, h02⟩
  | c31Fix2C3 =>
    have h01 := congrFun (congrFun h 0) 1
    have h32 := congrFun (congrFun h 3) 2
    simp [E_apply] at h01 h32
    exact ⟨h01, h32⟩
  | c31QAniso =>
    have h01 := congrFun (congrFun h 0) 1
    have h32 := congrFun (congrFun h 3) 2
    simp [E_apply] at h01 h32
    exact ⟨h01, h32⟩
  | c4Cube =>
    have h01 := congrFun (congrFun h 0) 1
    simp [E_apply] at h01
    subst h01
    have h03 := congrFun (congrFun h 0) 3
    simp [E_apply] at h03
    exact ⟨rfl, h03⟩
  | c4Sq =>
    have h01 := congrFun (congrFun h 0) 1
    simp [E_apply] at h01
    subst h01
    have h02 := congrFun (congrFun h 0) 2
    simp [E_apply] at h02
    exact ⟨rfl, h02⟩

noncomputable def repAction (p : ℕ) [Fact p.Prime] (t : ActiveClass p) : Action p :=
  mkAction (1 + repX p t.1) (1 + repY p t.1)
    (by rw [one_add_pow_prime, repX_pow_p t, add_zero])
    (by rw [one_add_pow_prime, repY_pow_p t, add_zero])
    (by simp [mul_add, add_mul, repX_comm_repY t.1]; abel)
    (rep_inj_aux t)

lemma toMat_repAction_h0 {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    toMat ((repAction p t).val (h0 p)) = 1 + repX p t.1 :=
  toMat_mkAction_h0 _ _ _ _ _ _

lemma toMat_repAction_h1 {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    toMat ((repAction p t).val (h1 p)) = 1 + repY p t.1 :=
  toMat_mkAction_h1 _ _ _ _ _ _

lemma toMat_repAction_sub_one {p : ℕ} [Fact p.Prime] (t : ActiveClass p) (h : H p) :
    toMat ((repAction p t).val h) - 1 =
      (1 + repX p t.1) ^ ((Multiplicative.toAdd h) 0).val *
        (1 + repY p t.1) ^ ((Multiplicative.toAdd h) 1).val - 1 := by
  rw [repAction, toMat_mkAction]

/-! ### Part 3: Abstract Group Invariants and Non-Isomorphism -/

def g2 (G : Type*) [Group G] : Subgroup G := commutator G
def g3 (G : Type*) [Group G] : Subgroup G := ⁅g2 G, (⊤ : Subgroup G)⁆
def g4 (G : Type*) [Group G] : Subgroup G := ⁅g3 G, (⊤ : Subgroup G)⁆

noncomputable def z1Card (G : Type*) [Group G] : ℕ := Nat.card (Subgroup.center G)
noncomputable def g2Card (G : Type*) [Group G] : ℕ := Nat.card (g2 G)
noncomputable def g3Card (G : Type*) [Group G] : ℕ := Nat.card (g3 G)
noncomputable def g4Card (G : Type*) [Group G] : ℕ := Nat.card (g4 G)
noncomputable def z2Card (G : Type*) [Group G] : ℕ :=
  Nat.card {x : G | ∀ y : G, ⁅x, y⁆ ∈ Subgroup.center G}
noncomputable def cent5Card (G : Type*) [Group G] (p : ℕ) : ℕ :=
  Nat.card {x : G | Nat.card {y : G | x * y = y * x} = p ^ 5}
def kSet (G : Type*) [Group G] (p : ℕ) : Set G :=
  {x : G | p ^ 5 ≤ Nat.card {y : G | ⁅x, y⁆ ∈ g3 G}}
def hasIsotropicH (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ h ∈ kSet G p, h ∉ (g2 G : Set G) ∧ ∃ g, g ∉ kSet G p ∧ ⁅⁅g, h⁆, h⁆ = 1

lemma mulEquiv_map_center {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (Subgroup.center G₁).map e.toMonoidHom = Subgroup.center G₂ := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hx, rfl⟩ g
    have := hx (e.symm g)
    have := congrArg e this
    simpa using this
  · intro hy
    refine ⟨e.symm y, fun g => ?_, e.apply_symm_apply y⟩
    have := hy (e g)
    have := congrArg e.symm this
    simpa using this

lemma mulEquiv_map_commutator {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (A B : Subgroup G₁) :
    ⁅A, B⁆.map e.toMonoidHom = ⁅A.map e.toMonoidHom, B.map e.toMonoidHom⁆ := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
    intro a ha b hb
    change e ⁅a, b⁆ ∈ ⁅A.map e.toMonoidHom, B.map e.toMonoidHom⁆
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  · rw [Subgroup.commutator_le]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator ha hb, ?_⟩
    exact map_commutatorElement e a b

lemma mulEquiv_map_top {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (⊤ : Subgroup G₁).map e.toMonoidHom = ⊤ := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true, MulEquiv.coe_toMonoidHom]
  exact ⟨e.symm y, e.apply_symm_apply y⟩

lemma mulEquiv_map_g2 {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (g2 G₁).map e.toMonoidHom = g2 G₂ := by
  change (⁅(⊤ : Subgroup G₁), (⊤ : Subgroup G₁)⁆ : Subgroup G₁).map e.toMonoidHom =
    ⁅(⊤ : Subgroup G₂), (⊤ : Subgroup G₂)⁆
  rw [mulEquiv_map_commutator, mulEquiv_map_top]

lemma mulEquiv_map_g3 {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (g3 G₁).map e.toMonoidHom = g3 G₂ := by
  simp only [g3, mulEquiv_map_commutator, mulEquiv_map_g2, mulEquiv_map_top]

lemma mulEquiv_map_g4 {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (g4 G₁).map e.toMonoidHom = g4 G₂ := by
  simp only [g4, mulEquiv_map_commutator, mulEquiv_map_g3, mulEquiv_map_top]

lemma mulEquiv_z1Card {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    z1Card G₁ = z1Card G₂ :=
  Nat.card_congr (((e.subgroupMap _).trans (MulEquiv.subgroupCongr (mulEquiv_map_center e))).toEquiv)

lemma mulEquiv_g2Card {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    g2Card G₁ = g2Card G₂ :=
  Nat.card_congr (((e.subgroupMap _).trans (MulEquiv.subgroupCongr (mulEquiv_map_g2 e))).toEquiv)

lemma mulEquiv_g3Card {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    g3Card G₁ = g3Card G₂ :=
  Nat.card_congr (((e.subgroupMap _).trans (MulEquiv.subgroupCongr (mulEquiv_map_g3 e))).toEquiv)

lemma mulEquiv_g4Card {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    g4Card G₁ = g4Card G₂ :=
  Nat.card_congr (((e.subgroupMap _).trans (MulEquiv.subgroupCongr (mulEquiv_map_g4 e))).toEquiv)

lemma mulEquiv_mem_center {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (x : G₁) :
    e x ∈ Subgroup.center G₂ ↔ x ∈ Subgroup.center G₁ := by
  rw [← mulEquiv_map_center e]
  exact ⟨fun ⟨a, ha, hax⟩ => e.injective hax ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩

lemma mulEquiv_mem_g2 {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (x : G₁) :
    e x ∈ g2 G₂ ↔ x ∈ g2 G₁ := by
  rw [← mulEquiv_map_g2 e]
  exact ⟨fun ⟨a, ha, hax⟩ => e.injective hax ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩

lemma mulEquiv_mem_g3 {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (x : G₁) :
    e x ∈ g3 G₂ ↔ x ∈ g3 G₁ := by
  rw [← mulEquiv_map_g3 e]
  exact ⟨fun ⟨a, ha, hax⟩ => e.injective hax ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩

lemma mulEquiv_z2Card {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    z2Card G₁ = z2Card G₂ := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv e.toEquiv fun x => by
    constructor
    · intro hx y
      have h1 := hx (e.symm y)
      rw [← mulEquiv_mem_center e, map_commutatorElement] at h1
      simpa using h1
    · intro hx y
      have h1 : ⁅e x, e y⁆ ∈ Subgroup.center G₂ := hx (e y)
      rw [← map_commutatorElement, mulEquiv_mem_center] at h1
      exact h1

lemma mulEquiv_cent5Card {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (p : ℕ) :
    cent5Card G₁ p = cent5Card G₂ p := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv fun x => ?_
  have hcard : Nat.card {y : G₁ | x * y = y * x} = Nat.card {y : G₂ | e x * y = y * e x} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e.toEquiv fun y => ?_
    change x * y = y * x ↔ e x * e y = e y * e x
    rw [← map_mul, ← map_mul, e.injective.eq_iff]
  change Nat.card {y : G₁ | x * y = y * x} = p ^ 5 ↔
    Nat.card {y : G₂ | e x * y = y * e x} = p ^ 5
  rw [hcard]

lemma mulEquiv_mem_kSet {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (p : ℕ) (x : G₁) :
    e x ∈ kSet G₂ p ↔ x ∈ kSet G₁ p := by
  have hcard : Nat.card {y : G₁ | ⁅x, y⁆ ∈ g3 G₁} = Nat.card {y : G₂ | ⁅e x, y⁆ ∈ g3 G₂} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e.toEquiv fun y => ?_
    change ⁅x, y⁆ ∈ g3 G₁ ↔ ⁅e x, e y⁆ ∈ g3 G₂
    rw [← map_commutatorElement, mulEquiv_mem_g3]
  simp only [kSet, Set.mem_ofPred_eq, hcard]

lemma mulEquiv_hasIsotropicH {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (p : ℕ) :
    hasIsotropicH G₁ p ↔ hasIsotropicH G₂ p := by
  constructor
  · rintro ⟨h, hk, hng2, g, hgnk, hcomm⟩
    refine ⟨e h, (mulEquiv_mem_kSet e p h).mpr hk, ?_, e g, ?_, ?_⟩
    · intro hm; exact hng2 ((mulEquiv_mem_g2 e h).mp hm)
    · intro hm; exact hgnk ((mulEquiv_mem_kSet e p g).mp hm)
    · rw [← map_commutatorElement, ← map_commutatorElement, hcomm, map_one]
  · rintro ⟨h, hk, hng2, g, hgnk, hcomm⟩
    refine ⟨e.symm h, (mulEquiv_mem_kSet e.symm p h).mpr hk, ?_, e.symm g, ?_, ?_⟩
    · intro hm; exact hng2 ((mulEquiv_mem_g2 e.symm h).mp hm)
    · intro hm; exact hgnk ((mulEquiv_mem_kSet e.symm p g).mp hm)
    · rw [← map_commutatorElement, ← map_commutatorElement, hcomm, map_one]

/-! ### Semidirect Product Commutator and Coordinate Subspace Engine -/

def actN {p : ℕ} (f : Action p) (h : H p) : Mat p := toMat (f.val h) - 1

lemma sdp_commutator {p : ℕ} [Fact p.Prime] (f : Action p) (x y : V p ⋊[f.val] H p) :
    ⁅x, y⁆ = ⟨Multiplicative.ofAdd
      ((actN f x.right).mulVec (Multiplicative.toAdd y.left) -
       (actN f y.right).mulVec (Multiplicative.toAdd x.left)), 1⟩ := by
  rw [commutatorElement_def]
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, one_mul, map_one,
      MulAut.one_apply]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    have hx : Multiplicative.toAdd ((f.val x.right) y.left) =
        (toMat (f.val x.right)).mulVec (Multiplicative.toAdd y.left) := by
      have := toAdd_aut_apply (f.val x.right) (Multiplicative.toAdd y.left)
      simpa using this
    have hy : Multiplicative.toAdd ((f.val y.right) x.left) =
        (toMat (f.val y.right)).mulVec (Multiplicative.toAdd x.left) := by
      have := toAdd_aut_apply (f.val y.right) (Multiplicative.toAdd x.left)
      simpa using this
    rw [hx, hy]
    simp only [actN, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  · simp only [SemidirectProduct.mul_right, one_mul]
    exact mul_comm x.right y.right

lemma sdp_commute_iff {p : ℕ} [Fact p.Prime] (f : Action p) (x y : V p ⋊[f.val] H p) :
    x * y = y * x ↔
      (actN f x.right).mulVec (Multiplicative.toAdd y.left) =
      (actN f y.right).mulVec (Multiplicative.toAdd x.left) := by
  have h1 : x * y = y * x ↔ ⁅x, y⁆ = 1 := by
    rw [commutatorElement_def]
    constructor
    · intro h; rw [h]; group
    · intro h
      have h2 := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp h)
      simpa using h2
  rw [h1, sdp_commutator]
  constructor
  · intro h
    have hl : Multiplicative.ofAdd
        ((actN f x.right).mulVec (Multiplicative.toAdd y.left) -
         (actN f y.right).mulVec (Multiplicative.toAdd x.left)) = 1 :=
      congrArg SemidirectProduct.left h
    have h0 : (actN f x.right).mulVec (Multiplicative.toAdd y.left) -
        (actN f y.right).mulVec (Multiplicative.toAdd x.left) = 0 := by
      have := congrArg Multiplicative.toAdd hl
      simpa using this
    exact sub_eq_zero.mp h0
  · intro h
    apply SemidirectProduct.ext
    · simp [h]
    · rfl

lemma sdp_mem_center_iff {p : ℕ} [Fact p.Prime] (f : Action p) (x : V p ⋊[f.val] H p) :
    x ∈ Subgroup.center (V p ⋊[f.val] H p) ↔
      x.right = 1 ∧
      (actN f (h0 p)).mulVec (Multiplicative.toAdd x.left) = 0 ∧
      (actN f (h1 p)).mulVec (Multiplicative.toAdd x.left) = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have hxr : x.right = 1 := by
      have hall : ∀ w : Vec p, (actN f x.right).mulVec w = 0 := by
        intro w
        have hc := (sdp_commute_iff f x ⟨Multiplicative.ofAdd w, 1⟩).mp (hx _).symm
        simpa [actN, toMat_one] using hc
      have hmat : toMat (f.val x.right) = toMat (f.val 1) := by
        rw [map_one, toMat_one]
        apply sub_eq_zero.mp
        ext i j
        have := congrFun (hall (Pi.single j 1)) i
        simpa [actN, Matrix.mulVec_single] using this
      exact f.property (toMat_injective hmat)
    have h0v : (actN f (h0 p)).mulVec (Multiplicative.toAdd x.left) = 0 := by
      have hc := (sdp_commute_iff f ⟨1, h0 p⟩ x).mp (hx ⟨1, h0 p⟩)
      simpa [hxr, actN, toMat_one] using hc
    have h1v : (actN f (h1 p)).mulVec (Multiplicative.toAdd x.left) = 0 := by
      have hc := (sdp_commute_iff f ⟨1, h1 p⟩ x).mp (hx ⟨1, h1 p⟩)
      simpa [hxr, actN, toMat_one] using hc
    exact ⟨hxr, h0v, h1v⟩
  · rintro ⟨hxr, h0v, h1v⟩ y
    rw [sdp_commute_iff]
    have hyr : (actN f y.right).mulVec (Multiplicative.toAdd x.left) = 0 := by
      have hmem : y.right ∈ Subgroup.closure ({h0 p, h1 p} : Set (H p)) := by
        rw [H_closure_gens]; trivial
      have hfix : ∀ k : H p, k ∈ Subgroup.closure ({h0 p, h1 p} : Set (H p)) →
          (toMat (f.val k)).mulVec (Multiplicative.toAdd x.left) = Multiplicative.toAdd x.left := by
        intro k hk
        refine Subgroup.closure_induction
          (p := fun k _ => (toMat (f.val k)).mulVec (Multiplicative.toAdd x.left) =
            Multiplicative.toAdd x.left) ?_ ?_ ?_ ?_ hk
        · rintro k (rfl | rfl)
          · exact sub_eq_zero.mp (by simpa [actN, Matrix.sub_mulVec] using h0v)
          · exact sub_eq_zero.mp (by simpa [actN, Matrix.sub_mulVec] using h1v)
        · simp [toMat_one]
        · intro a b _ _ ha hb
          rw [map_mul, toMat_mul, ← Matrix.mulVec_mulVec, hb, ha]
        · intro a _ ha
          have hinv : (toMat (f.val a⁻¹) * toMat (f.val a)).mulVec (Multiplicative.toAdd x.left) =
              Multiplicative.toAdd x.left := by
            rw [← toMat_mul, ← map_mul, inv_mul_cancel, map_one, toMat_one, Matrix.one_mulVec]
          rw [← Matrix.mulVec_mulVec, ha] at hinv
          exact hinv
      simpa [actN, Matrix.sub_mulVec, sub_eq_zero] using hfix y.right hmem
    have h1 : actN f 1 = 0 := by simp [actN, toMat_one]
    simp [hxr, h1, hyr]

def coordSub (p : ℕ) (S : Finset (Fin 4)) : Submodule (ZMod p) (Vec p) where
  carrier := {v | ∀ i : Fin 4, i ∉ S → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c _ hv i hi := by simp [hv i hi]

def coordSubgroup {p : ℕ} (f : Action p) (S : Finset (Fin 4)) : Subgroup (V p ⋊[f.val] H p) where
  carrier := {x | x.right = 1 ∧ Multiplicative.toAdd x.left ∈ coordSub p S}
  mul_mem' := by
    rintro x y ⟨hxr, hxl⟩ ⟨hyr, hyl⟩
    refine ⟨by simp [hxr, hyr], ?_⟩
    simp only [SemidirectProduct.mul_left, hxr, map_one, MulAut.one_apply, toAdd_mul]
    exact (coordSub p S).add_mem hxl hyl
  one_mem' := ⟨rfl, (coordSub p S).zero_mem⟩
  inv_mem' := by
    rintro x ⟨hxr, hxl⟩
    have hinv : x⁻¹ = ⟨x.left⁻¹, 1⟩ := by
      apply inv_eq_of_mul_eq_one_right
      ext
      · simp [hxr]
      · simp [hxr]
    rw [hinv]
    refine ⟨rfl, ?_⟩
    simpa [toAdd_inv] using (coordSub p S).neg_mem hxl

lemma card_coordSubgroup {p : ℕ} [Fact p.Prime] (f : Action p) (S : Finset (Fin 4)) :
    Nat.card (coordSubgroup f S) = p ^ S.card := by
  let e : coordSubgroup f S ≃ (S → ZMod p) :=
    { toFun := fun x i => Multiplicative.toAdd x.val.left i.val
      invFun := fun w =>
        ⟨⟨Multiplicative.ofAdd (fun i => if h : i ∈ S then w ⟨i, h⟩ else 0), 1⟩,
         ⟨rfl, fun i hi => by simp [hi]⟩⟩
      left_inv := fun ⟨⟨v, h⟩, ⟨hr, hv⟩⟩ => by
        apply Subtype.ext
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          ext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp [hi, hv i hi]
        · exact hr.symm
      right_inv := fun w => by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [ZMod.card]

lemma coordSubgroup_le_of_basis {p : ℕ} [Fact p.Prime] (f : Action p)
    (S : Finset (Fin 4)) (K : Subgroup (V p ⋊[f.val] H p))
    (hbasis : ∀ i ∈ S, (⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩ : V p ⋊[f.val] H p) ∈ K) :
    coordSubgroup f S ≤ K := by
  rintro ⟨v, h⟩ ⟨hr, hv⟩
  change h = 1 at hr
  subst hr
  have hpow : ∀ (i : Fin 4) (n : ℕ),
      (⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩ : V p ⋊[f.val] H p) ^ n =
      ⟨Multiplicative.ofAdd (n • (Pi.single i 1 : Vec p)), 1⟩ := by
    intro i n
    induction n with
    | zero => apply SemidirectProduct.ext <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      apply SemidirectProduct.ext
      · simp [SemidirectProduct.mul_left, ofAdd_add, add_smul]
      · simp
  let term : Fin 4 → V p ⋊[f.val] H p := fun i =>
    if i ∈ S then
      (⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩ : V p ⋊[f.val] H p) ^ (Multiplicative.toAdd v i).val
    else 1
  have hterm_mem : ∀ i : Fin 4, term i ∈ K := by
    intro i
    by_cases hi : i ∈ S
    · simp only [term, hi, ↓reduceIte]
      exact K.pow_mem (hbasis i hi) _
    · simp only [term, hi, ↓reduceIte]
      exact K.one_mem
  have hterm_val : ∀ i : Fin 4, term i =
      ⟨Multiplicative.ofAdd ((Multiplicative.toAdd v i).val • (Pi.single i 1 : Vec p)), 1⟩ := by
    intro i
    by_cases hi : i ∈ S
    · simp only [term, hi, ↓reduceIte, hpow]
    · simp only [term, hi, ↓reduceIte, hv i hi, ZMod.val_zero, zero_smul]
      apply SemidirectProduct.ext <;> simp
  have hprod : (⟨v, 1⟩ : V p ⋊[f.val] H p) = term 0 * term 1 * term 2 * term 3 := by
    have hpt : ∀ (i j : Fin 4),
        ((Multiplicative.toAdd v i).val • (Pi.single i (1 : ZMod p) : Vec p)) j =
          if j = i then Multiplicative.toAdd v i else 0 := by
      intro i j
      rw [Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp [nsmul_eq_mul]
    simp only [hterm_val]
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext j
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_one, map_one,
        MulAut.one_apply, toAdd_mul, toAdd_ofAdd, Pi.add_apply, hpt]
      fin_cases j <;> simp
    · simp
  rw [hprod]
  exact K.mul_mem (K.mul_mem (K.mul_mem (hterm_mem 0) (hterm_mem 1)) (hterm_mem 2)) (hterm_mem 3)

lemma center_eq_coordSubgroup {p : ℕ} [Fact p.Prime] (f : Action p) (S : Finset (Fin 4))
    (hiff : ∀ v : Vec p, ((actN f (h0 p)).mulVec v = 0 ∧ (actN f (h1 p)).mulVec v = 0) ↔
      v ∈ coordSub p S) :
    Subgroup.center (V p ⋊[f.val] H p) = coordSubgroup f S := by
  ext x
  rw [sdp_mem_center_iff, hiff]
  rfl

lemma g2_eq_coordSubgroup {p : ℕ} [Fact p.Prime] (f : Action p) (S : Finset (Fin 4))
    (hle : ∀ (h : H p) (v : Vec p) (i : Fin 4), i ∉ S → (actN f h).mulVec v i = 0)
    (hgen : ∀ i ∈ S, ∃ (h : H p) (v : Vec p), (actN f h).mulVec v = Pi.single i 1) :
    g2 (V p ⋊[f.val] H p) = coordSubgroup f S := by
  apply le_antisymm
  · change ⁅(⊤ : Subgroup (V p ⋊[f.val] H p)), (⊤ : Subgroup (V p ⋊[f.val] H p))⁆ ≤ coordSubgroup f S
    rw [Subgroup.commutator_le]
    intro x _ y _
    rw [sdp_commutator]
    refine ⟨rfl, fun i hi => ?_⟩
    simp [hle x.right _ i hi, hle y.right _ i hi]
  · apply coordSubgroup_le_of_basis
    intro i hi
    rcases hgen i hi with ⟨h, v, hv⟩
    have hc : ⁅(⟨1, h⟩ : V p ⋊[f.val] H p), (⟨Multiplicative.ofAdd v, 1⟩ : V p ⋊[f.val] H p)⁆ =
        (⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩ : V p ⋊[f.val] H p) := by
      rw [sdp_commutator]
      apply SemidirectProduct.ext
      · have h1 : actN f 1 = 0 := by simp [actN, toMat_one]
        simp [h1, hv]
      · rfl
    rw [← hc]
    exact Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) trivial trivial

lemma g3_eq_coordSubgroup {p : ℕ} [Fact p.Prime] (f : Action p) (S₂ S₃ : Finset (Fin 4))
    (hg2 : g2 (V p ⋊[f.val] H p) = coordSubgroup f S₂)
    (hle : ∀ (v : Vec p), v ∈ coordSub p S₂ → ∀ (k : H p) (i : Fin 4), i ∉ S₃ →
      (actN f k).mulVec v i = 0)
    (hgen : ∀ i ∈ S₃, ∃ v ∈ coordSub p S₂, ∃ k : H p, (actN f k).mulVec v = Pi.single i 1) :
    g3 (V p ⋊[f.val] H p) = coordSubgroup f S₃ := by
  apply le_antisymm
  · rw [g3, hg2, Subgroup.commutator_le]
    rintro x ⟨hxr, hxv⟩ y _
    rw [sdp_commutator]
    refine ⟨rfl, fun i hi => ?_⟩
    have h1 : actN f 1 = 0 := by simp [actN, toMat_one]
    simp [hxr, h1, hle _ hxv y.right i hi]
  · apply coordSubgroup_le_of_basis
    intro i hi
    rcases hgen i hi with ⟨v, hvS, k, hkv⟩
    have hc : ⁅(⟨Multiplicative.ofAdd (-v), 1⟩ : V p ⋊[f.val] H p), (⟨1, k⟩ : V p ⋊[f.val] H p)⁆ =
        (⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩ : V p ⋊[f.val] H p) := by
      rw [sdp_commutator]
      apply SemidirectProduct.ext
      · have h1 : actN f 1 = 0 := by simp [actN, toMat_one]
        simp [h1, Matrix.mulVec_neg, hkv]
      · rfl
    rw [← hc, g3, hg2]
    exact Subgroup.commutator_mem_commutator (H₁ := coordSubgroup f S₂) (H₂ := ⊤)
      ⟨rfl, (coordSub p S₂).neg_mem hvS⟩ trivial

lemma g4_eq_coordSubgroup {p : ℕ} [Fact p.Prime] (f : Action p) (S₃ S₄ : Finset (Fin 4))
    (hg3 : g3 (V p ⋊[f.val] H p) = coordSubgroup f S₃)
    (hle : ∀ (v : Vec p), v ∈ coordSub p S₃ → ∀ (k : H p) (i : Fin 4), i ∉ S₄ →
      (actN f k).mulVec v i = 0)
    (hgen : ∀ i ∈ S₄, ∃ v ∈ coordSub p S₃, ∃ k : H p, (actN f k).mulVec v = Pi.single i 1) :
    g4 (V p ⋊[f.val] H p) = coordSubgroup f S₄ := by
  apply le_antisymm
  · rw [g4, hg3, Subgroup.commutator_le]
    rintro x ⟨hxr, hxv⟩ y _
    rw [sdp_commutator]
    refine ⟨rfl, fun i hi => ?_⟩
    have h1 : actN f 1 = 0 := by simp [actN, toMat_one]
    simp [hxr, h1, hle _ hxv y.right i hi]
  · apply coordSubgroup_le_of_basis
    intro i hi
    rcases hgen i hi with ⟨v, hvS, k, hkv⟩
    have hc : ⁅(⟨Multiplicative.ofAdd (-v), 1⟩ : V p ⋊[f.val] H p), (⟨1, k⟩ : V p ⋊[f.val] H p)⁆ =
        (⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩ : V p ⋊[f.val] H p) := by
      rw [sdp_commutator]
      apply SemidirectProduct.ext
      · have h1 : actN f 1 = 0 := by simp [actN, toMat_one]
        simp [h1, Matrix.mulVec_neg, hkv]
      · rfl
    rw [← hc, g4, hg3]
    exact Subgroup.commutator_mem_commutator (H₁ := coordSubgroup f S₃) (H₂ := ⊤)
      ⟨rfl, (coordSub p S₃).neg_mem hvS⟩ trivial

/-! ### Explicit Invariants of the 12 Representatives -/

def z1Target : ClassTag → Finset (Fin 4)
  | .c211Row   => {0, 3}
  | .c211Col   => {0, 2, 3}
  | .c22Split  => {0, 1}
  | .c22Unip   => {0, 1}
  | .c22Irred  => {0, 1}
  | .c31QSplit => {0}
  | .c31Fix1   => {0}
  | .c31Fix2C2 => {0, 3}
  | .c31Fix2C3 => {0, 3}
  | .c31QAniso => {0}
  | .c4Cube    => {0}
  | .c4Sq      => {0}

def g2Target : ClassTag → Finset (Fin 4)
  | .c211Row   => {0}
  | .c211Col   => {0, 2}
  | .c22Split  => {0, 1}
  | .c22Unip   => {0, 1}
  | .c22Irred  => {0, 1}
  | .c31QSplit => {0, 1, 2}
  | .c31Fix1   => {0, 1}
  | .c31Fix2C2 => {0, 1}
  | .c31Fix2C3 => {0, 1, 3}
  | .c31QAniso => {0, 1, 3}
  | .c4Cube    => {0, 1, 2}
  | .c4Sq      => {0, 1, 2}

def g3Target : ClassTag → Finset (Fin 4)
  | .c211Row   => ∅
  | .c211Col   => ∅
  | .c22Split  => ∅
  | .c22Unip   => ∅
  | .c22Irred  => ∅
  | .c31QSplit => {0}
  | .c31Fix1   => {0}
  | .c31Fix2C2 => {0}
  | .c31Fix2C3 => {0}
  | .c31QAniso => {0}
  | .c4Cube    => {0, 1}
  | .c4Sq      => {0, 1}

def g4Target : ClassTag → Finset (Fin 4)
  | .c4Cube    => {0}
  | .c4Sq      => {0}
  | _          => ∅

lemma actN_repAction_h0 {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    actN (repAction p t) (h0 p) = repX p t.1 := by
  simp [actN, toMat_repAction_h0]

lemma actN_repAction_h1 {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    actN (repAction p t) (h1 p) = repY p t.1 := by
  simp [actN, toMat_repAction_h1]

lemma rep_center_eq {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    Subgroup.center (V p ⋊[(repAction p t).val] H p) =
      coordSubgroup (repAction p t) (z1Target t.1) := by
  apply center_eq_coordSubgroup
  intro v
  rw [actN_repAction_h0, actN_repAction_h1]
  rcases t with ⟨t, ht⟩
  cases t with
  | c211Row =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, E_mulVec]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h2 0; simpa using this
      · simp at hi
    · intro hv
      constructor <;> (ext r; fin_cases r <;> simp [hv 1 (by decide), hv 2 (by decide)])
  | c211Col =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, E_mulVec]
    constructor
    · rintro ⟨h1, _⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · simp at hi
      · simp at hi
    · intro hv
      constructor <;> (ext r; fin_cases r <;> simp [hv 1 (by decide)])
  | c22Split =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, E_mulVec]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h2 1; simpa using this
    · intro hv
      constructor <;> (ext r; fin_cases r <;> simp [hv 2 (by decide), hv 3 (by decide)])
  | c22Unip =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, _⟩ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
    · intro hv
      constructor <;> (ext r; fin_cases r <;> simp [hv 2 (by decide), hv 3 (by decide)])
  | c22Irred =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, _⟩ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
    · intro hv
      constructor
      · ext r; fin_cases r <;> simp [hv 2 (by decide), hv 3 (by decide)]
      · by_cases hp2 : p = 2 <;>
        (ext r; fin_cases r <;>
          simp [hp2, Matrix.add_mulVec, Matrix.smul_mulVec, E_mulVec,
            hv 2 (by decide), hv 3 (by decide)])
  | c31QSplit =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h2 0; simpa using this
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
    · intro hv
      constructor <;> (ext r; fin_cases r <;>
        simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)])
  | c31Fix1 =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
      · have := congrFun h2 0; simpa using this
    · intro hv
      constructor <;> (ext r; fin_cases r <;>
        simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)])
  | c31Fix2C2 =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, _⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
      · simp at hi
    · intro hv
      constructor <;> (ext r; fin_cases r <;> simp [hv 1 (by decide), hv 2 (by decide)])
  | c31Fix2C3 =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, _⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
      · simp at hi
    · intro hv
      constructor <;> (ext r; fin_cases r <;> simp [hv 1 (by decide), hv 2 (by decide)])
  | c31QAniso =>
    have hp3 : 3 ≤ p := by simpa [active] using ht
    have hp2 : p ≠ 2 := by omega
    have hd0 : nonSqOrZero p ≠ 0 := by rw [nonSqOrZero_eq hp2]; exact nonSq_ne_zero hp2
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, Matrix.smul_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
      · have h20 := congrFun h2 0
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ↓reduceIte,
          Fin.reduceEq, add_zero, neg_mul, neg_eq_zero, mul_eq_zero] at h20
        exact h20.resolve_left hd0
    · intro hv
      constructor <;> (ext r; fin_cases r <;>
        simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)])
  | c4Cube =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, _⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
      · have := congrFun h1 2; simpa using this
    · intro hv
      constructor <;> (ext r; fin_cases r <;>
        simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)])
  | c4Sq =>
    simp only [repX, repY, z1Target, coordSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.add_mulVec, E_mulVec]
    constructor
    · rintro ⟨h1, _⟩ i hi
      fin_cases i
      · simp at hi
      · have := congrFun h1 0; simpa using this
      · have := congrFun h1 1; simpa using this
      · have := congrFun h1 2; simpa using this
    · intro hv
      constructor <;> (ext r; fin_cases r <;>
        simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)])

lemma actN_repAction_mulVec {p : ℕ} [Fact p.Prime] (t : ActiveClass p) (h : H p) (v : Vec p) :
    (actN (repAction p t) h).mulVec v =
      let a := (Multiplicative.toAdd h) 0
      let b := (Multiplicative.toAdd h) 1
      match t.1 with
      | .c211Row => ![a * v 1 + b * v 2, 0, 0, 0]
      | .c211Col => ![a * v 1, 0, b * v 1, 0]
      | .c22Split => ![a * v 2, b * v 3, 0, 0]
      | .c22Unip => ![a * v 2 + b * v 3, a * v 3, 0, 0]
      | .c22Irred =>
        if p = 2 then ![a * v 2 + b * v 3, b * v 2 + (a + b) * v 3, 0, 0]
        else ![a * v 2 + b * nonSqOrZero p * v 3, b * v 2 + a * v 3, 0, 0]
      | .c31QSplit => ![b * v 1 + a * v 2 + a * b * v 3, a * v 3, b * v 3, 0]
      | .c31Fix1 => ![a * v 1 + (a.val.choose 2 : ZMod p) * v 2 + b * v 3, a * v 2, 0, 0]
      | .c31Fix2C2 => ![a * v 1 + ((a.val.choose 2 : ZMod p) + b) * v 2, a * v 2, 0, 0]
      | .c31Fix2C3 => ![a * v 1 + (a.val.choose 2 : ZMod p) * v 2, a * v 2, 0, b * v 2]
      | .c31QAniso =>
        ![a * v 1 + ((a.val.choose 2 : ZMod p) - nonSqOrZero p * (b.val.choose 2 : ZMod p)) * v 2 -
            b * nonSqOrZero p * v 3,
          a * v 2, 0, b * v 2]
      | .c4Cube =>
        ![a * v 1 + (a.val.choose 2 : ZMod p) * v 2 + ((a.val.choose 3 : ZMod p) + b) * v 3,
          a * v 2 + (a.val.choose 2 : ZMod p) * v 3, a * v 3, 0]
      | .c4Sq =>
        ![a * v 1 + ((a.val.choose 2 : ZMod p) + b) * v 2 + ((a.val.choose 3 : ZMod p) + a * b) * v 3,
          a * v 2 + ((a.val.choose 2 : ZMod p) + b) * v 3, a * v 3, 0] := by
  rw [actN, toMat_repAction_sub_one, rep_pow_formula]
  rcases t with ⟨t, ht⟩
  cases t with
  | c22Irred =>
    by_cases hp2 : p = 2 <;>
    · ext r; fin_cases r <;>
      simp [hp2, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, E_mulVec] <;> ring
  | c31QAniso =>
    ext r; fin_cases r <;>
    (simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, E_mulVec, smul_smul]; try ring)
  | _ =>
    ext r; fin_cases r <;>
    simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, E_mulVec] <;> ring

lemma rep_g2_eq {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    g2 (V p ⋊[(repAction p t).val] H p) =
      coordSubgroup (repAction p t) (g2Target t.1) := by
  apply g2_eq_coordSubgroup
  · intro h v i hi
    rw [actN_repAction_mulVec]
    rcases t with ⟨t, ht⟩
    cases t with
    | c22Irred =>
      by_cases hp2 : p = 2 <;>
      · fin_cases i <;> simp [g2Target, hp2] at hi ⊢
    | _ =>
      fin_cases i <;> simp [g2Target] at hi ⊢
  · intro i hi
    rcases t with ⟨t, ht⟩
    cases t with
    | c211Row =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · simp [g2Target] at hi
      · simp [g2Target] at hi
      · simp [g2Target] at hi
    | c211Col =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · simp [g2Target] at hi
      · refine ⟨h1 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h1]
      · simp [g2Target] at hi
    | c22Split =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h1 p, Pi.single 3 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h1]
      · simp [g2Target] at hi
      · simp [g2Target] at hi
    | c22Unip =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 3 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · simp [g2Target] at hi
      · simp [g2Target] at hi
    | c22Irred =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        by_cases hp2 : p = 2 <;> (ext r; fin_cases r <;> simp [h0, hp2])
      · refine ⟨h0 p, Pi.single 3 1, ?_⟩
        rw [actN_repAction_mulVec]
        by_cases hp2 : p = 2 <;> (ext r; fin_cases r <;> simp [h0, hp2])
      · simp [g2Target] at hi
      · simp [g2Target] at hi
    | c31QSplit =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 3 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h1 p, Pi.single 3 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h1]
      · simp [g2Target] at hi
    | c31Fix1 =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · simp [g2Target] at hi
      · simp [g2Target] at hi
    | c31Fix2C2 =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · simp [g2Target] at hi
      · simp [g2Target] at hi
    | c31Fix2C3 =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · simp [g2Target] at hi
      · refine ⟨h1 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h1]
    | c31QAniso =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · simp [g2Target] at hi
      · refine ⟨h1 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [MO375835.h1, h1]
    | c4Cube =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · refine ⟨h0 p, Pi.single 3 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        have hc2 : (1 : ℕ).choose 2 = 0 := by decide
        have hc3 : (1 : ℕ).choose 3 = 0 := by decide
        ext r; fin_cases r <;> simp [h0, h1, hc3]
      · simp [g2Target] at hi
    | c4Sq =>
      fin_cases i
      · refine ⟨h0 p, Pi.single 1 1, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨h0 p, Pi.single 2 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · refine ⟨h0 p, Pi.single 3 1, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        have hc2 : (1 : ℕ).choose 2 = 0 := by decide
        have hc3 : (1 : ℕ).choose 3 = 0 := by decide
        ext r; fin_cases r <;> simp [h0, h1, hc3]
      · simp [g2Target] at hi

lemma rep_g3_eq {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    g3 (V p ⋊[(repAction p t).val] H p) =
      coordSubgroup (repAction p t) (g3Target t.1) := by
  apply g3_eq_coordSubgroup _ (g2Target t.1) (g3Target t.1) (rep_g2_eq t)
  · intro v hv k i hi
    rw [actN_repAction_mulVec]
    rcases t with ⟨t, ht⟩
    cases t with
    | c211Row =>
      have hv1 : v 1 = 0 := hv 1 (by simp [g2Target])
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      fin_cases i <;> simp [hv1, hv2]
    | c211Col =>
      have hv1 : v 1 = 0 := hv 1 (by simp [g2Target])
      fin_cases i <;> simp [hv1]
    | c22Split =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      have hv3 : v 3 = 0 := hv 3 (by simp [g2Target])
      fin_cases i <;> simp [hv2, hv3]
    | c22Unip =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      have hv3 : v 3 = 0 := hv 3 (by simp [g2Target])
      fin_cases i <;> simp [hv2, hv3]
    | c22Irred =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      have hv3 : v 3 = 0 := hv 3 (by simp [g2Target])
      by_cases hp2 : p = 2 <;> (fin_cases i <;> simp [hp2, hv2, hv3])
    | c31QSplit =>
      have hv3 : v 3 = 0 := hv 3 (by simp [g2Target])
      fin_cases i <;> simp [g3Target, hv3] at hi ⊢
    | c31Fix1 =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      have hv3 : v 3 = 0 := hv 3 (by simp [g2Target])
      fin_cases i <;> simp [g3Target, hv2, hv3] at hi ⊢
    | c31Fix2C2 =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      fin_cases i <;> simp [g3Target, hv2] at hi ⊢
    | c31Fix2C3 =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      fin_cases i <;> simp [g3Target, hv2] at hi ⊢
    | c31QAniso =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g2Target])
      fin_cases i <;> simp [g3Target, hv2] at hi ⊢
    | c4Cube =>
      have hv3 : v 3 = 0 := hv 3 (by simp [g2Target])
      fin_cases i <;> simp [g3Target, hv3] at hi ⊢
    | c4Sq =>
      have hv3 : v 3 = 0 := hv 3 (by simp [g2Target])
      fin_cases i <;> simp [g3Target, hv3] at hi ⊢
  · intro i hi
    rcases t with ⟨t, ht⟩
    cases t with
    | c211Row | c211Col | c22Split | c22Unip | c22Irred =>
      simp [g3Target] at hi
    | c31QSplit =>
      fin_cases i
      · refine ⟨Pi.single 2 1, fun j hj => by fin_cases j <;> simp [g2Target] at hj ⊢, h0 p, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · simp [g3Target] at hi
      · simp [g3Target] at hi
      · simp [g3Target] at hi
    | c31Fix1 | c31Fix2C2 | c31Fix2C3 | c31QAniso =>
      fin_cases i
      · refine ⟨Pi.single 1 1, fun j hj => by fin_cases j <;> simp [g2Target] at hj ⊢, h0 p, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · simp [g3Target] at hi
      · simp [g3Target] at hi
      · simp [g3Target] at hi
    | c4Cube =>
      fin_cases i
      · refine ⟨Pi.single 1 1, fun j hj => by fin_cases j <;> simp [g2Target] at hj ⊢, h0 p, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨Pi.single 2 1, fun j hj => by fin_cases j <;> simp [g2Target] at hj ⊢, h0 p, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · simp [g3Target] at hi
      · simp [g3Target] at hi
    | c4Sq =>
      fin_cases i
      · refine ⟨Pi.single 1 1, fun j hj => by fin_cases j <;> simp [g2Target] at hj ⊢, h0 p, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · refine ⟨Pi.single 2 1, fun j hj => by fin_cases j <;> simp [g2Target] at hj ⊢, h0 p, ?_⟩
        rw [actN_repAction_mulVec]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        ext r; fin_cases r <;> simp [h0, h1]
      · simp [g3Target] at hi
      · simp [g3Target] at hi

lemma rep_g4_eq {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    g4 (V p ⋊[(repAction p t).val] H p) =
      coordSubgroup (repAction p t) (g4Target t.1) := by
  apply g4_eq_coordSubgroup _ (g3Target t.1) (g4Target t.1) (rep_g3_eq t)
  · intro v hv k i hi
    rw [actN_repAction_mulVec]
    rcases t with ⟨t, ht⟩
    cases t with
    | c211Row | c211Col | c22Split | c22Unip | c22Irred =>
      have hv0 : v 0 = 0 := hv 0 (by simp [g3Target])
      have hv1 : v 1 = 0 := hv 1 (by simp [g3Target])
      have hv2 : v 2 = 0 := hv 2 (by simp [g3Target])
      have hv3 : v 3 = 0 := hv 3 (by simp [g3Target])
      by_cases hp2 : p = 2 <;> (fin_cases i <;> simp [hp2, hv1, hv2, hv3])
    | c31QSplit | c31Fix1 | c31Fix2C2 | c31Fix2C3 | c31QAniso =>
      have hv1 : v 1 = 0 := hv 1 (by simp [g3Target])
      have hv2 : v 2 = 0 := hv 2 (by simp [g3Target])
      have hv3 : v 3 = 0 := hv 3 (by simp [g3Target])
      fin_cases i <;> simp [hv1, hv2, hv3]
    | c4Cube | c4Sq =>
      have hv2 : v 2 = 0 := hv 2 (by simp [g3Target])
      have hv3 : v 3 = 0 := hv 3 (by simp [g3Target])
      fin_cases i <;> simp [g4Target, hv2, hv3] at hi ⊢
  · intro i hi
    rcases t with ⟨t, ht⟩
    cases t with
    | c4Cube | c4Sq =>
      fin_cases i
      · refine ⟨Pi.single 1 1, fun j hj => by fin_cases j <;> simp [g3Target] at hj ⊢, h0 p, ?_⟩
        rw [actN_repAction_mulVec]; ext r; fin_cases r <;> simp [h0]
      · simp [g4Target] at hi
      · simp [g4Target] at hi
      · simp [g4Target] at hi
    | _ => simp [g4Target] at hi

lemma rep_cards {p : ℕ} [Fact p.Prime] (t : ActiveClass p) :
    z1Card (V p ⋊[(repAction p t).val] H p) = p ^ (z1Target t.1).card ∧
    g2Card (V p ⋊[(repAction p t).val] H p) = p ^ (g2Target t.1).card ∧
    g3Card (V p ⋊[(repAction p t).val] H p) = p ^ (g3Target t.1).card ∧
    g4Card (V p ⋊[(repAction p t).val] H p) = p ^ (g4Target t.1).card := by
  exact ⟨by rw [z1Card, rep_center_eq, card_coordSubgroup],
         by rw [g2Card, rep_g2_eq, card_coordSubgroup],
         by rw [g3Card, rep_g3_eq, card_coordSubgroup],
         by rw [g4Card, rep_g4_eq, card_coordSubgroup]⟩

/-! ### Tie-breaker 1: cent5Card for c22Split, c22Unip, c22Irred -/

def sdpCoordEquiv (p : ℕ) (f : Action p) :
    (V p ⋊[f.val] H p) ≃ (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) where
  toFun x := (Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1,
              Multiplicative.toAdd x.left 2, Multiplicative.toAdd x.left 3,
              Multiplicative.toAdd x.right 0, Multiplicative.toAdd x.right 1)
  invFun c := ⟨Multiplicative.ofAdd ![c.1, c.2.1, c.2.2.1, c.2.2.2.1],
               Multiplicative.ofAdd ![c.2.2.2.2.1, c.2.2.2.2.2]⟩
  left_inv x := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
    · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
  right_inv c := by
    rcases c with ⟨v0, v1, v2, v3, a, b⟩
    rfl

instance sdpFinite {p : ℕ} [Fact p.Prime] (φ : H p →* MulAut (V p)) : Finite (V p ⋊[φ] H p) :=
  Finite.of_equiv (V p × H p)
    { toFun := fun ⟨v, h⟩ => ⟨v, h⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma card_linear_eq_pair {p : ℕ} [Fact p.Prime] (a v : ZMod p) :
    Nat.card {q : ZMod p × ZMod p | a * q.1 = q.2 * v} = if a = 0 ∧ v = 0 then p ^ 2 else p := by
  by_cases h : a = 0 ∧ v = 0
  · rw [if_pos h]
    have e : {q : ZMod p × ZMod p | a * q.1 = q.2 * v} ≃ (ZMod p × ZMod p) :=
      { toFun := Subtype.val
        invFun := fun q => ⟨q, by simp [h.1, h.2]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp [ZMod.card, sq]
  · rw [if_neg h]
    by_cases ha : a = 0
    · have hv : v ≠ 0 := fun h0 => h ⟨ha, h0⟩
      let e : {q : ZMod p × ZMod p | a * q.1 = q.2 * v} ≃ ZMod p :=
        { toFun := fun q => q.1.1
          invFun := fun w => ⟨(w, 0), by simp [ha]⟩
          left_inv := fun ⟨⟨w, a'⟩, hq⟩ => by
            apply Subtype.ext
            simp only [ha, zero_mul, zero_eq_mul] at hq
            have ha' : a' = 0 := hq.resolve_right hv
            simp [ha']
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
    · let e : {q : ZMod p × ZMod p | a * q.1 = q.2 * v} ≃ ZMod p :=
        { toFun := fun q => q.1.2
          invFun := fun a' => ⟨(a⁻¹ * (a' * v), a'), by simp [← mul_assoc, mul_inv_cancel₀ ha]⟩
          left_inv := fun ⟨⟨w, a'⟩, hq⟩ => by
            apply Subtype.ext
            have hw : w = a⁻¹ * (a' * v) := by
              rw [← hq, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
            simp [hw]
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

lemma card_ne_zero_pair {p : ℕ} [Fact p.Prime] :
    Nat.card {q : ZMod p × ZMod p | ¬(q.1 = 0 ∧ q.2 = 0)} = p ^ 2 - 1 := by
  classical
  let e : {q : ZMod p × ZMod p | ¬(q.1 = 0 ∧ q.2 = 0)} ≃
      {q : ZMod p × ZMod p // q ≠ (0, 0)} :=
    Equiv.subtypeEquivRight (fun q => by simp [Prod.ext_iff])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : (Finset.univ.filter fun q : ZMod p × ZMod p => q ≠ (0, 0)) =
      Finset.univ.erase (0, 0) := by
    ext ⟨a, b⟩; simp
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [ZMod.card, sq]

lemma cent5Card_c22Split {p : ℕ} [hp : Fact p.Prime] :
    cent5Card (V p ⋊[(repAction p ⟨.c22Split, rfl⟩).val] H p) p = 2 * p ^ 2 * (p ^ 2 - 1) := by
  let f := repAction p ⟨.c22Split, rfl⟩
  have hcent : ∀ x : V p ⋊[f.val] H p,
      Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} =
        p ^ 2 * (if Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 2 = 0
                 then p ^ 2 else p) *
                (if Multiplicative.toAdd x.right 1 = 0 ∧ Multiplicative.toAdd x.left 3 = 0
                 then p ^ 2 else p) := by
    intro x
    let a := Multiplicative.toAdd x.right 0
    let b := Multiplicative.toAdd x.right 1
    let v2 := Multiplicative.toAdd x.left 2
    let v3 := Multiplicative.toAdd x.left 3
    let e : {y : V p ⋊[f.val] H p | x * y = y * x} ≃
        ((ZMod p × ZMod p) × ({q : ZMod p × ZMod p | a * q.1 = q.2 * v2} ×
          {q : ZMod p × ZMod p | b * q.1 = q.2 * v3})) :=
      { toFun := fun ⟨y, hy⟩ =>
          have hc : a * Multiplicative.toAdd y.left 2 = Multiplicative.toAdd y.right 0 * v2 ∧
                    b * Multiplicative.toAdd y.left 3 = Multiplicative.toAdd y.right 1 * v3 := by
            rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec] at hy
            exact ⟨congrFun hy 0, congrFun hy 1⟩
          ((Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1),
           ⟨(Multiplicative.toAdd y.left 2, Multiplicative.toAdd y.right 0), hc.1⟩,
           ⟨(Multiplicative.toAdd y.left 3, Multiplicative.toAdd y.right 1), hc.2⟩)
        invFun := fun ⟨(w0, w1), ⟨(w2, a'), h1⟩, ⟨(w3, b'), h2⟩⟩ =>
          ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3], Multiplicative.ofAdd ![a', b']⟩, by
            rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec]
            ext r; fin_cases r
            · simpa [a, v2] using h1
            · simpa [b, v3] using h2
            · rfl
            · rfl⟩
        left_inv := fun ⟨y, _⟩ => by
          apply Subtype.ext; apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
        right_inv := fun ⟨(w0, w1), ⟨(w2, a'), _⟩, ⟨(w3, b'), _⟩⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      card_linear_eq_pair, card_linear_eq_pair]
    have hp1 : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hp1]; ring
  have hp2 : 2 ≤ p := hp.out.two_le
  have hiff : ∀ x : V p ⋊[f.val] H p,
      Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 5 ↔
        ((Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 2 = 0) ∧
         ¬(Multiplicative.toAdd x.right 1 = 0 ∧ Multiplicative.toAdd x.left 3 = 0)) ∨
        (¬(Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 2 = 0) ∧
         (Multiplicative.toAdd x.right 1 = 0 ∧ Multiplicative.toAdd x.left 3 = 0)) := by
    intro x
    rw [hcent x]
    by_cases h1 : Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 2 = 0 <;>
    by_cases h2 : Multiplicative.toAdd x.right 1 = 0 ∧ Multiplicative.toAdd x.left 3 = 0
    · rw [if_pos h1, if_pos h2]
      simp [h1, h2]
      have : p ^ 2 * p ^ 2 * p ^ 2 = p ^ 6 := by ring
      rw [this]; intro heq
      have := Nat.pow_right_injective hp2 heq; omega
    · rw [if_pos h1, if_neg h2]
      simp [h1, h2]
      ring
    · rw [if_neg h1, if_pos h2]
      simp [h1, h2]
      ring
    · rw [if_neg h1, if_neg h2]
      simp [h1, h2]
      have : p ^ 2 * p * p = p ^ 4 := by ring
      rw [this]; intro heq
      have := Nat.pow_right_injective hp2 heq; omega
  let e : {x : V p ⋊[f.val] H p | Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 5} ≃
      (Bool × (ZMod p × ZMod p) × {q : ZMod p × ZMod p | ¬(q.1 = 0 ∧ q.2 = 0)}) :=
    { toFun := fun ⟨x, hx⟩ =>
        if h1 : Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 2 = 0 then
          (false, (Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1),
           ⟨(Multiplicative.toAdd x.right 1, Multiplicative.toAdd x.left 3),
            ((hiff x).mp hx).elim (fun h => h.2) (fun h => (h.1 h1).elim)⟩)
        else
          (true, (Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1),
           ⟨(Multiplicative.toAdd x.right 0, Multiplicative.toAdd x.left 2), h1⟩)
      invFun := fun ⟨flag, (v0, v1), ⟨(c, w), hcw⟩⟩ =>
        if flag then
          ⟨⟨Multiplicative.ofAdd ![v0, v1, w, 0], Multiplicative.ofAdd ![c, 0]⟩, by
            rw [Set.mem_ofPred_eq, hiff]; right; exact ⟨hcw, ⟨rfl, rfl⟩⟩⟩
        else
          ⟨⟨Multiplicative.ofAdd ![v0, v1, 0, w], Multiplicative.ofAdd ![0, c]⟩, by
            rw [Set.mem_ofPred_eq, hiff]; left; exact ⟨⟨rfl, rfl⟩, hcw⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (hiff x).mp hx with ⟨⟨ha, hv2⟩, h2⟩ | ⟨h1, ⟨hb, hv3⟩⟩
        · have h1 : Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 2 = 0 :=
            ⟨ha, hv2⟩
          simp [h1]
          apply Subtype.ext; apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [hv2]
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha]
        · simp [h1]
          apply Subtype.ext; apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [hv3]
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [hb]
      right_inv := fun ⟨flag, (v0, v1), ⟨(c, w), hcw⟩⟩ => by
        cases flag
        · simp
        · simp only [Set.mem_ofPred_eq] at hcw
          simp [hcw] }
  rw [cent5Card, Nat.card_congr e, Nat.card_prod, Nat.card_prod, card_ne_zero_pair]
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hp2c : Nat.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Nat.card_eq_fintype_card]; simp [ZMod.card, sq]
  rw [hb, hp2c, mul_assoc]

lemma cent5Card_c22Unip {p : ℕ} [hp : Fact p.Prime] :
    cent5Card (V p ⋊[(repAction p ⟨.c22Unip, rfl⟩).val] H p) p = p ^ 2 * (p ^ 2 - 1) := by
  let f := repAction p ⟨.c22Unip, rfl⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  have hiff : ∀ x : V p ⋊[f.val] H p,
      Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 5 ↔
        Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 3 = 0 ∧
        ¬(Multiplicative.toAdd x.right 1 = 0 ∧ Multiplicative.toAdd x.left 2 = 0) := by
    intro x
    let a := Multiplicative.toAdd x.right 0
    let b := Multiplicative.toAdd x.right 1
    let v2 := Multiplicative.toAdd x.left 2
    let v3 := Multiplicative.toAdd x.left 3
    by_cases ha : a = 0
    · by_cases hv3 : v3 = 0
      · have hcard : Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} =
            p ^ 4 * (if b = 0 ∧ v2 = 0 then p ^ 2 else p) := by
          let e : {y : V p ⋊[f.val] H p | x * y = y * x} ≃
              ((ZMod p × ZMod p × ZMod p × ZMod p) × {q : ZMod p × ZMod p | b * q.1 = q.2 * v2}) :=
            { toFun := fun ⟨y, hy⟩ =>
                have hc : b * Multiplicative.toAdd y.left 3 = Multiplicative.toAdd y.right 0 * v2 := by
                  rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec] at hy
                  have h0 := congrFun hy 0
                  simpa [a, b, v2, v3, ha, hv3] using h0
                ((Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1,
                  Multiplicative.toAdd y.left 2, Multiplicative.toAdd y.right 1),
                 ⟨(Multiplicative.toAdd y.left 3, Multiplicative.toAdd y.right 0), hc⟩)
              invFun := fun ⟨(w0, w1, w2, b'), ⟨(w3, a'), hc⟩⟩ =>
                ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3], Multiplicative.ofAdd ![a', b']⟩, by
                  rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec]
                  ext r; fin_cases r
                  · simpa [a, b, v2, v3, ha, hv3] using hc
                  · simp [a, v3, ha, hv3]
                  · rfl
                  · rfl⟩
              left_inv := fun ⟨y, _⟩ => by
                apply Subtype.ext; apply SemidirectProduct.ext
                · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
                · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
              right_inv := fun ⟨(w0, w1, w2, b'), ⟨(w3, a'), _⟩⟩ => rfl }
          rw [Nat.card_congr e, Nat.card_prod, card_linear_eq_pair]
          have h4 : Nat.card (ZMod p × ZMod p × ZMod p × ZMod p) = p ^ 4 := by
            rw [Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
          rw [h4]
        rw [hcard]
        by_cases hbv : b = 0 ∧ v2 = 0
        · rw [if_pos hbv]
          change p ^ 4 * p ^ 2 = p ^ 5 ↔ a = 0 ∧ v3 = 0 ∧ ¬(b = 0 ∧ v2 = 0)
          simp [hbv, ha, hv3]
          have : p ^ 4 * p ^ 2 = p ^ 6 := by ring
          rw [this]; intro heq
          have := Nat.pow_right_injective hp2 heq; omega
        · rw [if_neg hbv]
          change p ^ 4 * p = p ^ 5 ↔ a = 0 ∧ v3 = 0 ∧ ¬(b = 0 ∧ v2 = 0)
          simp [hbv, ha, hv3]
          ring
      · have hcard : Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 4 := by
          let e : {y : V p ⋊[f.val] H p | x * y = y * x} ≃ (ZMod p × ZMod p × ZMod p × ZMod p) :=
            { toFun := fun ⟨y, _⟩ =>
                (Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1,
                 Multiplicative.toAdd y.left 2, Multiplicative.toAdd y.left 3)
              invFun := fun (w0, w1, w2, w3) =>
                ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3],
                  Multiplicative.ofAdd ![0, b * w3 * v3⁻¹]⟩, by
                  rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec]
                  ext r; fin_cases r
                  · simp [a, b, v3, ha, mul_assoc, inv_mul_cancel₀ hv3]
                  · simp [a, ha]
                  · rfl
                  · rfl⟩
              left_inv := fun ⟨y, hy⟩ => by
                rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec] at hy
                have h1 := congrFun hy 1
                have ha' : Multiplicative.toAdd y.right 0 = 0 := by
                  simp only [a, ha, zero_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
                    zero_eq_mul] at h1
                  exact h1.resolve_right hv3
                have h0 := congrFun hy 0
                have hb' : Multiplicative.toAdd y.right 1 =
                    b * Multiplicative.toAdd y.left 3 * v3⁻¹ := by
                  simp only [a, ha, ha', zero_mul, zero_add,
                    Matrix.cons_val_zero] at h0
                  rw [h0, mul_assoc, mul_inv_cancel₀ hv3, mul_one]
                apply Subtype.ext; apply SemidirectProduct.ext
                · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
                · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha', hb']
              right_inv := fun (w0, w1, w2, w3) => rfl }
          rw [Nat.card_congr e, Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
        rw [hcard]
        constructor
        · intro heq; have := Nat.pow_right_injective hp2 heq; omega
        · intro h; exact (hv3 h.2.1).elim
    · have hcard : Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 4 := by
        let e : {y : V p ⋊[f.val] H p | x * y = y * x} ≃ (ZMod p × ZMod p × ZMod p × ZMod p) :=
          { toFun := fun ⟨y, _⟩ =>
              (Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1,
               Multiplicative.toAdd y.right 0, Multiplicative.toAdd y.right 1)
            invFun := fun (w0, w1, a', b') =>
              let w3 := a⁻¹ * (a' * v3)
              let w2 := a⁻¹ * (a' * v2 + b' * v3 - b * w3)
              ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3], Multiplicative.ofAdd ![a', b']⟩, by
                rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec]
                ext r; fin_cases r
                · simp [a, b, v2, v3, w2, ← mul_assoc, mul_inv_cancel₀ ha]
                · simp [a, v3, w3, ← mul_assoc, mul_inv_cancel₀ ha]
                · rfl
                · rfl⟩
            left_inv := fun ⟨y, hy⟩ => by
              rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec] at hy
              have h1 := congrFun hy 1
              have hw3 : Multiplicative.toAdd y.left 3 =
                  a⁻¹ * (Multiplicative.toAdd y.right 0 * v3) := by
                change a * Multiplicative.toAdd y.left 3 =
                  Multiplicative.toAdd y.right 0 * v3 at h1
                rw [← h1, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
              have h0 := congrFun hy 0
              have hw2 : Multiplicative.toAdd y.left 2 =
                  a⁻¹ * (Multiplicative.toAdd y.right 0 * v2 +
                    Multiplicative.toAdd y.right 1 * v3 - b * Multiplicative.toAdd y.left 3) := by
                change a * Multiplicative.toAdd y.left 2 + b * Multiplicative.toAdd y.left 3 =
                  Multiplicative.toAdd y.right 0 * v2 + Multiplicative.toAdd y.right 1 * v3 at h0
                have hsub : a * Multiplicative.toAdd y.left 2 =
                    Multiplicative.toAdd y.right 0 * v2 + Multiplicative.toAdd y.right 1 * v3 -
                      b * Multiplicative.toAdd y.left 3 := eq_sub_of_add_eq h0
                rw [← hsub, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
              apply Subtype.ext; apply SemidirectProduct.ext
              · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;>
                simp [hw2, hw3]
              · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
            right_inv := fun (w0, w1, a', b') => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
      rw [hcard]
      constructor
      · intro heq; have := Nat.pow_right_injective hp2 heq; omega
      · intro h; exact (ha h.1).elim
  let e : {x : V p ⋊[f.val] H p | Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 5} ≃
      ((ZMod p × ZMod p) × {q : ZMod p × ZMod p | ¬(q.1 = 0 ∧ q.2 = 0)}) :=
    { toFun := fun ⟨x, hx⟩ =>
        ((Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1),
         ⟨(Multiplicative.toAdd x.right 1, Multiplicative.toAdd x.left 2), ((hiff x).mp hx).2.2⟩)
      invFun := fun ⟨(v0, v1), ⟨(b, v2), hbv⟩⟩ =>
        ⟨⟨Multiplicative.ofAdd ![v0, v1, v2, 0], Multiplicative.ofAdd ![0, b]⟩, by
          rw [Set.mem_ofPred_eq, hiff]; exact ⟨rfl, rfl, hbv⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        obtain ⟨ha, hv3, _⟩ := (hiff x).mp hx
        apply Subtype.ext; apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [hv3]
        · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha]
      right_inv := fun ⟨(v0, v1), ⟨(b, v2), _⟩⟩ => rfl }
  rw [cent5Card, Nat.card_congr e, Nat.card_prod, card_ne_zero_pair]
  have hp2c : Nat.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Nat.card_eq_fintype_card]; simp [ZMod.card, sq]
  rw [hp2c]

lemma irred_det_ne_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p} (hab : ¬(a = 0 ∧ b = 0)) :
    (if p = 2 then a * (a + b) - b * b else a * a - b * b * nonSqOrZero p) ≠ 0 := by
  by_cases hp2 : p = 2
  · rw [if_pos hp2]
    subst hp2
    exact zmod2_det_ne_zero a b hab
  · rw [if_neg hp2, nonSqOrZero_eq hp2]
    intro h
    by_cases hb : b = 0
    · subst hb
      simp only [zero_mul, sub_zero, mul_eq_zero, or_self] at h
      exact hab ⟨h, rfl⟩
    · have hsq : (a * b⁻¹) ^ 2 = nonSq p hp2 := by
        have h1 : a * a = b * b * nonSq p hp2 := sub_eq_zero.mp h
        calc (a * b⁻¹) ^ 2 = (a * a) * (b⁻¹ * b⁻¹) := by ring
          _ = (b * b * nonSq p hp2) * (b⁻¹ * b⁻¹) := by rw [h1]
          _ = nonSq p hp2 * ((b * b⁻¹) * (b * b⁻¹)) := by ring
          _ = nonSq p hp2 := by rw [mul_inv_cancel₀ hb]; ring
      exact sq_ne_nonSq hp2 (a * b⁻¹) hsq

lemma cent5Card_c22Irred {p : ℕ} [hp : Fact p.Prime] :
    cent5Card (V p ⋊[(repAction p ⟨.c22Irred, rfl⟩).val] H p) p = 0 := by
  let f := repAction p ⟨.c22Irred, rfl⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  have hempty : {x : V p ⋊[f.val] H p | Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 5} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    let a := Multiplicative.toAdd x.right 0
    let b := Multiplicative.toAdd x.right 1
    let v2 := Multiplicative.toAdd x.left 2
    let v3 := Multiplicative.toAdd x.left 3
    by_cases hab : a = 0 ∧ b = 0
    · by_cases hv : v2 = 0 ∧ v3 = 0
      · have hcard : Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 6 := by
          have hall : ∀ y : V p ⋊[f.val] H p, x * y = y * x := by
            intro y
            rw [sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec]
            by_cases h2 : p = 2 <;>
            · ext r; fin_cases r <;> simp [h2, a, b, v2, v3, hab.1, hab.2, hv.1, hv.2]
          let e : {y : V p ⋊[f.val] H p | x * y = y * x} ≃
              (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) :=
            (Equiv.subtypeUnivEquiv hall).trans (sdpCoordEquiv p f)
          rw [Nat.card_congr e, Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
        rw [hcard]; intro heq; have := Nat.pow_right_injective hp2 heq; omega
      · have hcard : Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 4 := by
          have hzero : ∀ y : V p ⋊[f.val] H p, x * y = y * x ↔
              Multiplicative.toAdd y.right 0 = 0 ∧ Multiplicative.toAdd y.right 1 = 0 := by
            intro y
            rw [sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec]
            constructor
            · intro hy
              by_contra hne
              have hdet := irred_det_ne_zero (p := p) hne
              let a' := Multiplicative.toAdd y.right 0
              let b' := Multiplicative.toAdd y.right 1
              by_cases h2 : p = 2
              · have h0 : a' * v2 + b' * v3 = 0 := by
                  have := congrFun hy 0
                  simpa [h2, a, b, v2, v3, a', b', hab.1, hab.2] using this.symm
                have h1 : b' * v2 + (a' + b') * v3 = 0 := by
                  have := congrFun hy 1
                  simpa [h2, a, b, v2, v3, a', b', hab.1, hab.2] using this.symm
                rw [if_pos h2] at hdet
                have hv20 : (a' * (a' + b') - b' * b') * v2 = 0 := by
                  linear_combination (a' + b') * h0 - b' * h1
                have hv30 : (a' * (a' + b') - b' * b') * v3 = 0 := by
                  linear_combination -b' * h0 + a' * h1
                exact hv ⟨(mul_eq_zero.mp hv20).resolve_left hdet,
                          (mul_eq_zero.mp hv30).resolve_left hdet⟩
              · have h0 : a' * v2 + b' * nonSqOrZero p * v3 = 0 := by
                  have := congrFun hy 0
                  simpa [h2, a, b, v2, v3, a', b', hab.1, hab.2] using this.symm
                have h1 : b' * v2 + a' * v3 = 0 := by
                  have := congrFun hy 1
                  simpa [h2, a, b, v2, v3, a', b', hab.1, hab.2] using this.symm
                rw [if_neg h2] at hdet
                have hv20 : (a' * a' - b' * b' * nonSqOrZero p) * v2 = 0 := by
                  linear_combination a' * h0 - (b' * nonSqOrZero p) * h1
                have hv30 : (a' * a' - b' * b' * nonSqOrZero p) * v3 = 0 := by
                  linear_combination -b' * h0 + a' * h1
                exact hv ⟨(mul_eq_zero.mp hv20).resolve_left hdet,
                          (mul_eq_zero.mp hv30).resolve_left hdet⟩
            · rintro ⟨ha', hb'⟩
              by_cases h2 : p = 2 <;>
              · ext r; fin_cases r <;> simp [h2, a, b, hab.1, hab.2, ha', hb']
          let e : {y : V p ⋊[f.val] H p | x * y = y * x} ≃ (ZMod p × ZMod p × ZMod p × ZMod p) :=
            { toFun := fun ⟨y, _⟩ =>
                (Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1,
                 Multiplicative.toAdd y.left 2, Multiplicative.toAdd y.left 3)
              invFun := fun (w0, w1, w2, w3) =>
                ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3], 1⟩, (hzero _).mpr ⟨rfl, rfl⟩⟩
              left_inv := fun ⟨y, hy⟩ => by
                obtain ⟨ha', hb'⟩ := (hzero y).mp hy
                apply Subtype.ext; apply SemidirectProduct.ext
                · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
                · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha', hb']
              right_inv := fun _ => rfl }
          rw [Nat.card_congr e, Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
        rw [hcard]; intro heq; have := Nat.pow_right_injective hp2 heq; omega
    · have hdet := irred_det_ne_zero (p := p) hab
      have hcard : Nat.card {y : V p ⋊[f.val] H p | x * y = y * x} = p ^ 4 := by
        let Δ := if p = 2 then a * (a + b) - b * b else a * a - b * b * nonSqOrZero p
        let e : {y : V p ⋊[f.val] H p | x * y = y * x} ≃ (ZMod p × ZMod p × ZMod p × ZMod p) :=
          { toFun := fun ⟨y, _⟩ =>
              (Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1,
               Multiplicative.toAdd y.right 0, Multiplicative.toAdd y.right 1)
            invFun := fun (w0, w1, a', b') =>
              let r0 := if p = 2 then a' * v2 + b' * v3 else a' * v2 + b' * nonSqOrZero p * v3
              let r1 := if p = 2 then b' * v2 + (a' + b') * v3 else b' * v2 + a' * v3
              let w2 := Δ⁻¹ * (if p = 2 then (a + b) * r0 - b * r1 else a * r0 - b * nonSqOrZero p * r1)
              let w3 := Δ⁻¹ * (if p = 2 then -b * r0 + a * r1 else -b * r0 + a * r1)
              ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3], Multiplicative.ofAdd ![a', b']⟩, by
                rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec]
                by_cases h2 : p = 2
                · have hΔ : Δ = a * (a + b) - b * b := if_pos h2
                  have hΔ0 : Δ ≠ 0 := hdet
                  ext r; fin_cases r
                  · have h0 : a * w2 + b * w3 = r0 := by
                      have : a * w2 + b * w3 = Δ⁻¹ * Δ * r0 := by
                        simp only [w2, w3, h2, ↓reduceIte, hΔ]; ring
                      rw [this, inv_mul_cancel₀ hΔ0, one_mul]
                    simpa [h2, a, b, v2, v3, r0] using h0
                  · have h1 : b * w2 + (a + b) * w3 = r1 := by
                      have : b * w2 + (a + b) * w3 = Δ⁻¹ * Δ * r1 := by
                        simp only [w2, w3, h2, ↓reduceIte, hΔ]; ring
                      rw [this, inv_mul_cancel₀ hΔ0, one_mul]
                    simpa [h2, a, b, v2, v3, r1] using h1
                  · simp [h2]
                  · simp [h2]
                · have hΔ : Δ = a * a - b * b * nonSqOrZero p := if_neg h2
                  have hΔ0 : Δ ≠ 0 := hdet
                  ext r; fin_cases r
                  · have h0 : a * w2 + b * nonSqOrZero p * w3 = r0 := by
                      have : a * w2 + b * nonSqOrZero p * w3 = Δ⁻¹ * Δ * r0 := by
                        simp only [w2, w3, h2, ↓reduceIte, hΔ]; ring
                      rw [this, inv_mul_cancel₀ hΔ0, one_mul]
                    simpa [h2, a, b, v2, v3, r0] using h0
                  · have h1 : b * w2 + a * w3 = r1 := by
                      have : b * w2 + a * w3 = Δ⁻¹ * Δ * r1 := by
                        simp only [w2, w3, h2, ↓reduceIte, hΔ]; ring
                      rw [this, inv_mul_cancel₀ hΔ0, one_mul]
                    simpa [h2, a, b, v2, v3, r1] using h1
                  · simp [h2]
                  · simp [h2]⟩
            left_inv := fun ⟨y, hy⟩ => by
              rw [Set.mem_ofPred_eq, sdp_commute_iff, actN_repAction_mulVec, actN_repAction_mulVec] at hy
              let a' := Multiplicative.toAdd y.right 0
              let b' := Multiplicative.toAdd y.right 1
              let w2 := Multiplicative.toAdd y.left 2
              let w3 := Multiplicative.toAdd y.left 3
              have hΔ0 : Δ ≠ 0 := hdet
              have hpair : w2 = Δ⁻¹ * (if p = 2 then
                    (a + b) * (a' * v2 + b' * v3) - b * (b' * v2 + (a' + b') * v3)
                  else a * (a' * v2 + b' * nonSqOrZero p * v3) - b * nonSqOrZero p * (b' * v2 + a' * v3)) ∧
                w3 = Δ⁻¹ * (if p = 2 then
                    -b * (a' * v2 + b' * v3) + a * (b' * v2 + (a' + b') * v3)
                  else -b * (a' * v2 + b' * nonSqOrZero p * v3) + a * (b' * v2 + a' * v3)) := by
                by_cases h2 : p = 2
                · have h0 : a * w2 + b * w3 = a' * v2 + b' * v3 := by
                    have := congrFun hy 0; simpa [h2, a, b, v2, v3, a', b', w2, w3] using this
                  have h1 : b * w2 + (a + b) * w3 = b' * v2 + (a' + b') * v3 := by
                    have := congrFun hy 1; simpa [h2, a, b, v2, v3, a', b', w2, w3] using this
                  have hΔ : Δ = a * (a + b) - b * b := if_pos h2
                  simp only [h2, ↓reduceIte]
                  constructor
                  · have : Δ * w2 = (a + b) * (a' * v2 + b' * v3) - b * (b' * v2 + (a' + b') * v3) := by
                      rw [hΔ]; linear_combination (a + b) * h0 - b * h1
                    rw [← this, ← mul_assoc, inv_mul_cancel₀ hΔ0, one_mul]
                  · have : Δ * w3 = -b * (a' * v2 + b' * v3) + a * (b' * v2 + (a' + b') * v3) := by
                      rw [hΔ]; linear_combination -b * h0 + a * h1
                    rw [← this, ← mul_assoc, inv_mul_cancel₀ hΔ0, one_mul]
                · have h0 : a * w2 + b * nonSqOrZero p * w3 = a' * v2 + b' * nonSqOrZero p * v3 := by
                    have := congrFun hy 0; simpa [h2, a, b, v2, v3, a', b', w2, w3] using this
                  have h1 : b * w2 + a * w3 = b' * v2 + a' * v3 := by
                    have := congrFun hy 1; simpa [h2, a, b, v2, v3, a', b', w2, w3] using this
                  have hΔ : Δ = a * a - b * b * nonSqOrZero p := if_neg h2
                  simp only [h2, ↓reduceIte]
                  constructor
                  · have : Δ * w2 = a * (a' * v2 + b' * nonSqOrZero p * v3) - b * nonSqOrZero p * (b' * v2 + a' * v3) := by
                      rw [hΔ]; linear_combination a * h0 - (b * nonSqOrZero p) * h1
                    rw [← this, ← mul_assoc, inv_mul_cancel₀ hΔ0, one_mul]
                  · have : Δ * w3 = -b * (a' * v2 + b' * nonSqOrZero p * v3) + a * (b' * v2 + a' * v3) := by
                      rw [hΔ]; linear_combination -b * h0 + a * h1
                    rw [← this, ← mul_assoc, inv_mul_cancel₀ hΔ0, one_mul]
              apply Subtype.ext; apply SemidirectProduct.ext
              · apply Multiplicative.toAdd.injective; ext i; fin_cases i
                · rfl
                · rfl
                · by_cases h2 : p = 2 <;> simp [h2, w2, a', b'] at hpair ⊢ <;> exact hpair.1.symm
                · by_cases h2 : p = 2 <;> simp [h2, w3, a', b'] at hpair ⊢ <;> exact hpair.2.symm
              · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
      rw [hcard]; intro heq; have := Nat.pow_right_injective hp2 heq; omega
  rw [cent5Card, hempty, Nat.card_eq_fintype_card]
  simp

/-! ### Tie-breaker 2: hasIsotropicH for c31QSplit vs c31QAniso -/

lemma kSet_c31QSplit {p : ℕ} [hp : Fact p.Prime] (x : V p ⋊[(repAction p ⟨.c31QSplit, rfl⟩).val] H p) :
    x ∈ kSet (V p ⋊[(repAction p ⟨.c31QSplit, rfl⟩).val] H p) p ↔
      Multiplicative.toAdd x.left 3 = 0 := by
  let f := repAction p ⟨.c31QSplit, rfl⟩
  have hg3 : g3 (V p ⋊[f.val] H p) = coordSubgroup f {0} := rep_g3_eq ⟨.c31QSplit, rfl⟩
  have hmem : ∀ y : V p ⋊[f.val] H p, ⁅x, y⁆ ∈ g3 (V p ⋊[f.val] H p) ↔
      Multiplicative.toAdd x.right 0 * Multiplicative.toAdd y.left 3 =
        Multiplicative.toAdd y.right 0 * Multiplicative.toAdd x.left 3 ∧
      Multiplicative.toAdd x.right 1 * Multiplicative.toAdd y.left 3 =
        Multiplicative.toAdd y.right 1 * Multiplicative.toAdd x.left 3 := by
    intro y
    rw [hg3, sdp_commutator]
    change (1 : H p) = 1 ∧ (∀ i : Fin 4, i ∉ ({0} : Finset (Fin 4)) →
      ((actN f x.right).mulVec (Multiplicative.toAdd y.left) -
       (actN f y.right).mulVec (Multiplicative.toAdd x.left)) i = 0) ↔ _
    simp only [f, true_and, actN_repAction_mulVec, Pi.sub_apply]
    constructor
    · intro h
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
    · rintro ⟨h1, h2⟩ i hi
      fin_cases i
      · simp at hi
      · exact sub_eq_zero.mpr h1
      · exact sub_eq_zero.mpr h2
      · simp
  let a := Multiplicative.toAdd x.right 0
  let b := Multiplicative.toAdd x.right 1
  let v3 := Multiplicative.toAdd x.left 3
  have hp2 : 2 ≤ p := hp.out.two_le
  simp only [kSet, Set.mem_ofPred_eq]
  by_cases hv3 : v3 = 0
  · simp only [v3] at hv3
    rw [iff_true_intro hv3, iff_true]
    let e : (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) → {y : V p ⋊[f.val] H p | ⁅x, y⁆ ∈ g3 (V p ⋊[f.val] H p)} :=
      fun (w0, w1, w2, a', b') =>
        ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, 0], Multiplicative.ofAdd ![a', b']⟩,
         (hmem _).mpr (by simp [hv3])⟩
    have hinj : Function.Injective e := by
      intro c1 c2 hc
      have h1 := congrArg (fun z => (sdpCoordEquiv p f) z.1) hc
      rcases c1 with ⟨w0, w1, w2, a', b'⟩
      rcases c2 with ⟨w0', w1', w2', a'', b''⟩
      simp [e, sdpCoordEquiv] at h1
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
      rfl
    have hle := Nat.card_le_card_of_injective e hinj
    have h5 : Nat.card (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) = p ^ 5 := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
    linarith
  · rw [iff_false_intro hv3, iff_false]
    let e : {y : V p ⋊[f.val] H p | ⁅x, y⁆ ∈ g3 (V p ⋊[f.val] H p)} ≃
        (ZMod p × ZMod p × ZMod p × ZMod p) :=
      { toFun := fun ⟨y, _⟩ =>
          (Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1,
           Multiplicative.toAdd y.left 2, Multiplicative.toAdd y.left 3)
        invFun := fun (w0, w1, w2, w3) =>
          ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3],
            Multiplicative.ofAdd ![a * w3 * v3⁻¹, b * w3 * v3⁻¹]⟩,
           (hmem _).mpr (by simp [a, b, v3, mul_assoc, inv_mul_cancel₀ hv3])⟩
        left_inv := fun ⟨y, hy⟩ => by
          obtain ⟨h1, h2⟩ := (hmem y).mp hy
          have ha' : Multiplicative.toAdd y.right 0 = a * Multiplicative.toAdd y.left 3 * v3⁻¹ := by
            calc Multiplicative.toAdd y.right 0
                = Multiplicative.toAdd y.right 0 * v3 * v3⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hv3, mul_one]
              _ = a * Multiplicative.toAdd y.left 3 * v3⁻¹ := by rw [← h1]
          have hb' : Multiplicative.toAdd y.right 1 = b * Multiplicative.toAdd y.left 3 * v3⁻¹ := by
            calc Multiplicative.toAdd y.right 1
                = Multiplicative.toAdd y.right 1 * v3 * v3⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hv3, mul_one]
              _ = b * Multiplicative.toAdd y.left 3 * v3⁻¹ := by rw [← h2]
          apply Subtype.ext; apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha', hb']
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    have h4 : Fintype.card (ZMod p × ZMod p × ZMod p × ZMod p) = p ^ 4 := by
      simp [ZMod.card]; ring
    rw [h4]
    have hlt : p ^ 4 < p ^ 5 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
    omega

lemma hasIsotropicH_c31QSplit {p : ℕ} [Fact p.Prime] :
    hasIsotropicH (V p ⋊[(repAction p ⟨.c31QSplit, rfl⟩).val] H p) p := by
  let f := repAction p ⟨.c31QSplit, rfl⟩
  refine ⟨⟨1, h0 p⟩, ?_, ?_, ⟨Multiplicative.ofAdd (Pi.single 3 1), 1⟩, ?_, ?_⟩
  · rw [kSet_c31QSplit]; simp
  · rw [rep_g2_eq]
    intro hmem
    have hr : h0 p = 1 := hmem.1
    have h10 := congrFun (congrArg Multiplicative.toAdd hr) 0
    simp [h0] at h10
  · rw [kSet_c31QSplit]; simp
  · rw [sdp_commutator, sdp_commutator]
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, toAdd_one, actN_repAction_mulVec, h0, Pi.single_apply]
      ext r; fin_cases r <;> simp
    · rfl

lemma kSet_c31QAniso {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (x : V p ⋊[(repAction p ⟨.c31QAniso, by simp [active, hp3]⟩).val] H p) :
    x ∈ kSet _ p ↔
      Multiplicative.toAdd x.left 2 = 0 := by
  let t : ActiveClass p := ⟨.c31QAniso, by simp [active, hp3]⟩
  let f := repAction p t
  have hg3 : g3 (V p ⋊[f.val] H p) = coordSubgroup f {0} := rep_g3_eq t
  have hmem : ∀ y : V p ⋊[f.val] H p, ⁅x, y⁆ ∈ g3 (V p ⋊[f.val] H p) ↔
      Multiplicative.toAdd x.right 0 * Multiplicative.toAdd y.left 2 =
        Multiplicative.toAdd y.right 0 * Multiplicative.toAdd x.left 2 ∧
      Multiplicative.toAdd x.right 1 * Multiplicative.toAdd y.left 2 =
        Multiplicative.toAdd y.right 1 * Multiplicative.toAdd x.left 2 := by
    intro y
    rw [hg3, sdp_commutator]
    change (1 : H p) = 1 ∧ (∀ i : Fin 4, i ∉ ({0} : Finset (Fin 4)) →
      ((actN f x.right).mulVec (Multiplicative.toAdd y.left) -
       (actN f y.right).mulVec (Multiplicative.toAdd x.left)) i = 0) ↔ _
    simp only [f, t, true_and, actN_repAction_mulVec, Pi.sub_apply]
    constructor
    · intro h
      have h1 := h 1 (by decide)
      have h3 := h 3 (by decide)
      exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h3⟩
    · rintro ⟨h1, h3⟩ i hi
      fin_cases i
      · simp at hi
      · exact sub_eq_zero.mpr h1
      · simp
      · exact sub_eq_zero.mpr h3
  let a := Multiplicative.toAdd x.right 0
  let b := Multiplicative.toAdd x.right 1
  let v2 := Multiplicative.toAdd x.left 2
  simp only [kSet, Set.mem_ofPred_eq]
  by_cases hv2 : v2 = 0
  · simp only [v2] at hv2
    rw [iff_true_intro hv2, iff_true]
    let e : (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) → {y : V p ⋊[f.val] H p | ⁅x, y⁆ ∈ g3 (V p ⋊[f.val] H p)} :=
      fun (w0, w1, w3, a', b') =>
        ⟨⟨Multiplicative.ofAdd ![w0, w1, 0, w3], Multiplicative.ofAdd ![a', b']⟩,
         (hmem _).mpr (by simp [hv2])⟩
    have hinj : Function.Injective e := by
      intro c1 c2 hc
      have h1 := congrArg (fun z => (sdpCoordEquiv p f) z.1) hc
      rcases c1 with ⟨w0, w1, w3, a', b'⟩
      rcases c2 with ⟨w0', w1', w3', a'', b''⟩
      simp [e, sdpCoordEquiv] at h1
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
      rfl
    have hle := Nat.card_le_card_of_injective e hinj
    have h5 : Nat.card (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) = p ^ 5 := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]; ring
    linarith
  · rw [iff_false_intro hv2, iff_false]
    let e : {y : V p ⋊[f.val] H p | ⁅x, y⁆ ∈ g3 (V p ⋊[f.val] H p)} ≃
        (ZMod p × ZMod p × ZMod p × ZMod p) :=
      { toFun := fun ⟨y, _⟩ =>
          (Multiplicative.toAdd y.left 0, Multiplicative.toAdd y.left 1,
           Multiplicative.toAdd y.left 2, Multiplicative.toAdd y.left 3)
        invFun := fun (w0, w1, w2, w3) =>
          ⟨⟨Multiplicative.ofAdd ![w0, w1, w2, w3],
            Multiplicative.ofAdd ![a * w2 * v2⁻¹, b * w2 * v2⁻¹]⟩,
           (hmem _).mpr (by simp [a, b, v2, mul_assoc, inv_mul_cancel₀ hv2])⟩
        left_inv := fun ⟨y, hy⟩ => by
          obtain ⟨h1, h3⟩ := (hmem y).mp hy
          have ha' : Multiplicative.toAdd y.right 0 = a * Multiplicative.toAdd y.left 2 * v2⁻¹ := by
            calc Multiplicative.toAdd y.right 0
                = Multiplicative.toAdd y.right 0 * v2 * v2⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hv2, mul_one]
              _ = a * Multiplicative.toAdd y.left 2 * v2⁻¹ := by rw [← h1]
          have hb' : Multiplicative.toAdd y.right 1 = b * Multiplicative.toAdd y.left 2 * v2⁻¹ := by
            calc Multiplicative.toAdd y.right 1
                = Multiplicative.toAdd y.right 1 * v2 * v2⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hv2, mul_one]
              _ = b * Multiplicative.toAdd y.left 2 * v2⁻¹ := by rw [← h3]
          apply Subtype.ext; apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha', hb']
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    have h4 : Fintype.card (ZMod p × ZMod p × ZMod p × ZMod p) = p ^ 4 := by
      simp [ZMod.card]; ring
    rw [h4]
    have hlt : p ^ 4 < p ^ 5 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
    omega

lemma not_hasIsotropicH_c31QAniso {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ¬ hasIsotropicH (V p ⋊[(repAction p ⟨.c31QAniso, by simp [active, hp3]⟩).val] H p) p := by
  let t : ActiveClass p := ⟨.c31QAniso, by simp [active, hp3]⟩
  let f := repAction p t
  have hp2 : p ≠ 2 := by omega
  rintro ⟨h, hk, hng2, g, hgnk, hcomm⟩
  have hw2 : Multiplicative.toAdd h.left 2 = 0 := (kSet_c31QAniso hp3 h).mp hk
  have hv2 : Multiplicative.toAdd g.left 2 ≠ 0 := by
    intro h0; exact hgnk ((kSet_c31QAniso hp3 g).mpr h0)
  have hab : ¬(Multiplicative.toAdd h.right 0 = 0 ∧ Multiplicative.toAdd h.right 1 = 0) := by
    rintro ⟨ha, hb⟩
    apply hng2
    rw [rep_g2_eq]
    refine ⟨?_, fun i hi => ?_⟩
    · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha, hb]
    · fin_cases i <;> simp [g2Target] at hi ⊢
      exact hw2
  rw [sdp_commutator, sdp_commutator] at hcomm
  have hl := congrArg (fun z : V p ⋊[f.val] H p => Multiplicative.toAdd z.left 0) hcomm
  simp only [f, t, toAdd_ofAdd, toAdd_one, SemidirectProduct.one_left,
    actN_repAction_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, hw2, mul_zero, zero_sub, zero_mul, sub_zero, add_zero] at hl
  let a := Multiplicative.toAdd h.right 0
  let b := Multiplicative.toAdd h.right 1
  let v2 := Multiplicative.toAdd g.left 2
  have heq : (a ^ 2 - nonSq p hp2 * b ^ 2) * v2 = 0 := by
    have hns : nonSqOrZero p = nonSq p hp2 := nonSqOrZero_eq hp2
    rw [hns] at hl
    change -(a * -(a * v2) - b * nonSq p hp2 * -(b * v2)) = 0 at hl
    linear_combination hl
  have hq : a ^ 2 = nonSq p hp2 * b ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hv2)
  by_cases hb : b = 0
  · rw [hb] at hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sq_eq_zero_iff] at hq
    exact hab ⟨hq, hb⟩
  · have hsq : (a * b⁻¹) ^ 2 = nonSq p hp2 := by
      calc (a * b⁻¹) ^ 2 = a ^ 2 * (b⁻¹) ^ 2 := by ring
        _ = (nonSq p hp2 * b ^ 2) * (b⁻¹) ^ 2 := by rw [hq]
        _ = nonSq p hp2 * (b * b⁻¹) ^ 2 := by ring
        _ = nonSq p hp2 := by rw [mul_inv_cancel₀ hb]; ring
    exact sq_ne_nonSq hp2 (a * b⁻¹) hsq

/-! ### Tie-breaker 3: z2Card for c4Cube vs c4Sq -/

lemma z2Card_c4Cube {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    z2Card (V p ⋊[(repAction p ⟨.c4Cube, by simp [active, hp5]⟩).val] H p) = p ^ 3 := by
  let t : ActiveClass p := ⟨.c4Cube, by simp [active, hp5]⟩
  let f := repAction p t
  have hiff : ∀ x : V p ⋊[f.val] H p,
      (∀ y : V p ⋊[f.val] H p, ⁅x, y⁆ ∈ Subgroup.center (V p ⋊[f.val] H p)) ↔
        Multiplicative.toAdd x.left 2 = 0 ∧ Multiplicative.toAdd x.left 3 = 0 ∧
        Multiplicative.toAdd x.right 0 = 0 := by
    intro x
    constructor
    · intro hx
      have h1 := hx ⟨1, h0 p⟩
      rw [rep_center_eq, sdp_commutator] at h1
      have h1_1 := h1.2 1 (by simp [t, z1Target])
      have h1_2 := h1.2 2 (by simp [t, z1Target])
      have hv3 : Multiplicative.toAdd x.left 3 = 0 := by
        simp [f, t, actN_repAction_mulVec, h0] at h1_2
        exact h1_2
      have hv2 : Multiplicative.toAdd x.left 2 = 0 := by
        have h1v : (1 : ZMod p).val = 1 := ZMod.val_one p
        simp [f, t, actN_repAction_mulVec, h0, h1v, hv3] at h1_1
        exact h1_1
      have h2 := hx ⟨Multiplicative.ofAdd (Pi.single 3 1), 1⟩
      rw [rep_center_eq, sdp_commutator] at h2
      have h2_2 := h2.2 2 (by simp [t, z1Target])
      have ha : Multiplicative.toAdd x.right 0 = 0 := by
        simp only [f, t, toAdd_ofAdd, Pi.sub_apply] at h2_2
        rw [actN_repAction_mulVec, actN_repAction_mulVec] at h2_2
        simpa using h2_2
      exact ⟨hv2, hv3, ha⟩
    · rintro ⟨hv2, hv3, ha⟩ y
      rw [rep_center_eq, sdp_commutator]
      refine ⟨rfl, fun i hi => ?_⟩
      simp only [f, t, toAdd_ofAdd, actN_repAction_mulVec, Pi.sub_apply]
      fin_cases i
      · simp [t, z1Target] at hi
      · simp [ha, hv2, hv3]
      · simp [ha, hv3]
      · simp
  let e : {x : V p ⋊[f.val] H p | ∀ y, ⁅x, y⁆ ∈ Subgroup.center (V p ⋊[f.val] H p)} ≃
      (ZMod p × ZMod p × ZMod p) :=
    { toFun := fun ⟨x, _⟩ =>
        (Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1,
         Multiplicative.toAdd x.right 1)
      invFun := fun (v0, v1, b) =>
        ⟨⟨Multiplicative.ofAdd ![v0, v1, 0, 0], Multiplicative.ofAdd ![0, b]⟩,
         (hiff _).mpr ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        obtain ⟨hv2, hv3, ha⟩ := (hiff x).mp hx
        apply Subtype.ext; apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [hv2, hv3]
        · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha]
      right_inv := fun _ => rfl }
  rw [z2Card, Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [ZMod.card]; ring

lemma z2Card_c4Sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    z2Card (V p ⋊[(repAction p ⟨.c4Sq, by simp [active, hp5]⟩).val] H p) = p ^ 2 := by
  let t : ActiveClass p := ⟨.c4Sq, by simp [active, hp5]⟩
  let f := repAction p t
  have hiff : ∀ x : V p ⋊[f.val] H p,
      (∀ y : V p ⋊[f.val] H p, ⁅x, y⁆ ∈ Subgroup.center (V p ⋊[f.val] H p)) ↔
        Multiplicative.toAdd x.left 2 = 0 ∧ Multiplicative.toAdd x.left 3 = 0 ∧
        Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.right 1 = 0 := by
    intro x
    constructor
    · intro hx
      have h1 := hx ⟨1, h0 p⟩
      rw [rep_center_eq, sdp_commutator] at h1
      have h1_1 := h1.2 1 (by simp [t, z1Target])
      have h1_2 := h1.2 2 (by simp [t, z1Target])
      have hv3 : Multiplicative.toAdd x.left 3 = 0 := by
        simp [f, t, actN_repAction_mulVec, h0] at h1_2
        exact h1_2
      have hv2 : Multiplicative.toAdd x.left 2 = 0 := by
        have h1v : (1 : ZMod p).val = 1 := ZMod.val_one p
        simp [f, t, actN_repAction_mulVec, h0, h1v, hv3] at h1_1
        exact h1_1
      have h2 := hx ⟨Multiplicative.ofAdd (Pi.single 3 1), 1⟩
      rw [rep_center_eq, sdp_commutator] at h2
      have h2_2 := h2.2 2 (by simp [t, z1Target])
      have ha : Multiplicative.toAdd x.right 0 = 0 := by
        simp only [f, t, toAdd_ofAdd, Pi.sub_apply] at h2_2
        rw [actN_repAction_mulVec, actN_repAction_mulVec] at h2_2
        simpa using h2_2
      have h2_1 := h2.2 1 (by simp [t, z1Target])
      have hb : Multiplicative.toAdd x.right 1 = 0 := by
        simp only [f, t, toAdd_ofAdd, Pi.sub_apply] at h2_1
        rw [actN_repAction_mulVec, actN_repAction_mulVec] at h2_1
        simpa [ha] using h2_1
      exact ⟨hv2, hv3, ha, hb⟩
    · rintro ⟨hv2, hv3, ha, hb⟩ y
      rw [rep_center_eq, sdp_commutator]
      refine ⟨rfl, fun i hi => ?_⟩
      simp only [f, t, toAdd_ofAdd, actN_repAction_mulVec, Pi.sub_apply]
      fin_cases i
      · simp [t, z1Target] at hi
      · simp [ha, hb, hv2, hv3]
      · simp [ha, hv3]
      · simp
  let e : {x : V p ⋊[f.val] H p | ∀ y, ⁅x, y⁆ ∈ Subgroup.center (V p ⋊[f.val] H p)} ≃
      (ZMod p × ZMod p) :=
    { toFun := fun ⟨x, _⟩ =>
        (Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1)
      invFun := fun (v0, v1) =>
        ⟨⟨Multiplicative.ofAdd ![v0, v1, 0, 0], 1⟩, (hiff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        obtain ⟨hv2, hv3, ha, hb⟩ := (hiff x).mp hx
        apply Subtype.ext; apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [hv2, hv3]
        · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha, hb]
      right_inv := fun _ => rfl }
  rw [z2Card, Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [ZMod.card, sq]

lemma rep_abstract_inj {p : ℕ} [hp : Fact p.Prime] (i j : ActiveClass p)
    (h : repAction p j ∈ abstractClass p (repAction p i)) : i = j := by
  rcases h with ⟨e⟩
  have hz1 : p ^ (z1Target i.1).card = p ^ (z1Target j.1).card := by
    have := mulEquiv_z1Card e
    rw [(rep_cards i).1, (rep_cards j).1] at this
    exact this
  have hg2 : p ^ (g2Target i.1).card = p ^ (g2Target j.1).card := by
    have := mulEquiv_g2Card e
    rw [(rep_cards i).2.1, (rep_cards j).2.1] at this
    exact this
  have hg3 : p ^ (g3Target i.1).card = p ^ (g3Target j.1).card := by
    have := mulEquiv_g3Card e
    rw [(rep_cards i).2.2.1, (rep_cards j).2.2.1] at this
    exact this
  have hg4 : p ^ (g4Target i.1).card = p ^ (g4Target j.1).card := by
    have := mulEquiv_g4Card e
    rw [(rep_cards i).2.2.2, (rep_cards j).2.2.2] at this
    exact this
  have h1 : (z1Target i.1).card = (z1Target j.1).card := Nat.pow_right_injective hp.out.two_le hz1
  have h2 : (g2Target i.1).card = (g2Target j.1).card := Nat.pow_right_injective hp.out.two_le hg2
  have h3 : (g3Target i.1).card = (g3Target j.1).card := Nat.pow_right_injective hp.out.two_le hg3
  have h4 : (g4Target i.1).card = (g4Target j.1).card := Nat.pow_right_injective hp.out.two_le hg4
  apply Subtype.ext
  rcases i with ⟨ti, hti⟩
  rcases j with ⟨tj, htj⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp2pos : 0 < p ^ 2 * (p ^ 2 - 1) := by
    have : 4 ≤ p ^ 2 := by nlinarith
    have : 0 < p ^ 2 := by omega
    have : 0 < p ^ 2 - 1 := by omega
    positivity
  cases ti <;> cases tj <;>
    (try rfl) <;>
    (try (simp [z1Target, g2Target, g3Target, g4Target] at h1 h2 h3 h4))
  -- Remaining 8 non-diagonal tie pairs!
  · -- c22Split vs c22Unip
    have hc := mulEquiv_cent5Card e p
    rw [cent5Card_c22Split, cent5Card_c22Unip, mul_assoc] at hc
    linarith
  · -- c22Split vs c22Irred
    have hc := mulEquiv_cent5Card e p
    rw [cent5Card_c22Split, cent5Card_c22Irred, mul_assoc] at hc
    linarith
  · -- c22Unip vs c22Split
    have hc := mulEquiv_cent5Card e p
    rw [cent5Card_c22Unip, cent5Card_c22Split, mul_assoc] at hc
    linarith
  · -- c22Unip vs c22Irred
    have hc := mulEquiv_cent5Card e p
    rw [cent5Card_c22Unip, cent5Card_c22Irred] at hc
    linarith
  · -- c22Irred vs c22Split
    have hc := mulEquiv_cent5Card e p
    rw [cent5Card_c22Irred, cent5Card_c22Split, mul_assoc] at hc
    linarith
  · -- c22Irred vs c22Unip
    have hc := mulEquiv_cent5Card e p
    rw [cent5Card_c22Irred, cent5Card_c22Unip] at hc
    linarith
  · -- c31QSplit vs c31QAniso
    have hp3 : 3 ≤ p := by simpa [active] using htj
    have hi := (mulEquiv_hasIsotropicH e p).mp hasIsotropicH_c31QSplit
    exact (not_hasIsotropicH_c31QAniso hp3 hi).elim
  · -- c31QAniso vs c31QSplit
    have hp3 : 3 ≤ p := by simpa [active] using hti
    have hi := (mulEquiv_hasIsotropicH e p).mpr hasIsotropicH_c31QSplit
    exact (not_hasIsotropicH_c31QAniso hp3 hi).elim
  · -- c4Cube vs c4Sq
    have hp5 : 5 ≤ p := by simpa [active] using hti
    have hz := mulEquiv_z2Card e
    rw [z2Card_c4Cube hp5, z2Card_c4Sq hp5] at hz
    have := Nat.pow_right_injective hp2 hz; omega
  · -- c4Sq vs c4Cube
    have hp5 : 5 ≤ p := by simpa [active] using hti
    have hz := mulEquiv_z2Card e
    rw [z2Card_c4Sq hp5, z2Card_c4Cube hp5] at hz
    have := Nat.pow_right_injective hp2 hz; omega


/-! ### Part 4: Conjugacy Exhaustiveness -/

lemma actN_comm {p : ℕ} [Fact p.Prime] (f : Action p) (h k : H p) :
    actN f h * actN f k = actN f k * actN f h := by
  have hcomm : toMat (f.val h) * toMat (f.val k) = toMat (f.val k) * toMat (f.val h) := by
    rw [← toMat_mul, ← toMat_mul, ← map_mul, ← map_mul, mul_comm]
  simp only [actN, sub_mul, mul_sub, one_mul, mul_one, hcomm]; abel

lemma actN_pow_p {p : ℕ} [Fact p.Prime] (f : Action p) (h : H p) :
    (actN f h) ^ p = 0 := by
  rw [actN, sub_one_pow_prime, ← toMat_pow, ← map_pow, H_pow_p, map_one, toMat_one, sub_self]

lemma actN_pow_four {p : ℕ} [Fact p.Prime] (f : Action p) (h : H p) :
    (actN f h) ^ 4 = 0 :=
  nilpotent_pow_four (actN_pow_p f h)

lemma actN_mul {p : ℕ} [Fact p.Prime] (f : Action p) (h k : H p) :
    actN f (h * k) = actN f h + actN f k + actN f h * actN f k := by
  have h1 : toMat (f.val (h * k)) = (1 + actN f h) * (1 + actN f k) := by
    rw [map_mul, toMat_mul]
    simp [actN]
  rw [actN, h1]
  simp only [mul_add, add_mul, one_mul, mul_one]
  abel

lemma actN_eq_zero_iff {p : ℕ} [Fact p.Prime] (f : Action p) (h : H p) :
    actN f h = 0 ↔ h = 1 := by
  rw [actN, sub_eq_zero, ← toMat_one, ← map_one f.val]
  exact ⟨fun hm => f.property (toMat_injective hm), fun heq => by rw [heq]⟩

lemma actN_pow_zmod {p : ℕ} [Fact p.Prime] (f : Action p) (h : H p) (a : ZMod p) :
    actN f (h ^ a.val) =
      a • actN f h + (a.val.choose 2 : ZMod p) • (actN f h) ^ 2 +
      (a.val.choose 3 : ZMod p) • (actN f h) ^ 3 := by
  have h1 : toMat (f.val (h ^ a.val)) = (1 + actN f h) ^ a.val := by
    rw [map_pow, toMat_pow]
    simp [actN]
  rw [actN, h1, one_add_pow_of_four_zero (actN_pow_four f h), ZMod.natCast_zmod_val]
  abel

lemma exists_not_pow_H {p : ℕ} [Fact p.Prime] (h : H p) :
    ∃ k : H p, ∀ a : ZMod p, k ≠ h ^ a.val := by
  by_cases hx : Multiplicative.toAdd h 0 = 0
  · refine ⟨h0 p, fun a ha => ?_⟩
    have h0a := congrFun (congrArg Multiplicative.toAdd ha) 0
    simp [h0, toAdd_pow, hx] at h0a
  · refine ⟨h1 p, fun a ha => ?_⟩
    have h0a := congrFun (congrArg Multiplicative.toAdd ha) 0
    have h1a := congrFun (congrArg Multiplicative.toAdd ha) 1
    simp only [h1, toAdd_ofAdd, Matrix.cons_val_zero, toAdd_pow, Pi.smul_apply, nsmul_eq_mul,
      ZMod.natCast_zmod_val, zero_eq_mul] at h0a
    have ha0 : a = 0 := h0a.resolve_right hx
    simp [h1, ha0] at h1a

lemma H_pow_neg_mul {p : ℕ} [Fact p.Prime] (h : H p) (a : ZMod p) :
    h ^ (-a).val * h ^ a.val = 1 := by
  rw [← pow_add, ← pow_mod_eq (H_pow_p h), ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma span_eq_top_of_li4 {p : ℕ} [Fact p.Prime] {e : Fin 4 → Vec p}
    (hli : LinearIndependent (ZMod p) e) :
    Submodule.span (ZMod p) (Set.range e) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin]
  simp [Vec]

lemma exists_coords_of_li4 {p : ℕ} [Fact p.Prime] {e : Fin 4 → Vec p}
    (hli : LinearIndependent (ZMod p) e) (v : Vec p) :
    ∃ c : Fin 4 → ZMod p, v = ∑ i : Fin 4, c i • e i := by
  have hv : v ∈ Submodule.span (ZMod p) (Set.range e) := by
    rw [span_eq_top_of_li4 hli]; trivial
  rcases (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hv with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

lemma mat_eq_of_eq_on_li4 {p : ℕ} [Fact p.Prime] {e : Fin 4 → Vec p}
    (hli : LinearIndependent (ZMod p) e) {M₁ M₂ : Mat p}
    (heq : ∀ j : Fin 4, M₁.mulVec (e j) = M₂.mulVec (e j)) : M₁ = M₂ := by
  have hvec : ∀ v : Vec p, M₁.mulVec v = M₂.mulVec v := by
    intro v
    rcases exists_coords_of_li4 hli v with ⟨c, rfl⟩
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heq j]
  ext i j
  have := congrFun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

lemma exists_not_mem_of_finrank_lt {p : ℕ} [Fact p.Prime] {S T : Submodule (ZMod p) (Vec p)}
    (hlt : Module.finrank (ZMod p) S < Module.finrank (ZMod p) T) :
    ∃ v ∈ T, v ∉ S := by
  by_contra h
  push Not at h
  have hle : T ≤ S := fun v hv => h v hv
  have := Submodule.finrank_mono hle
  omega

lemma exists_basis_of_finrank2 {p : ℕ} [Fact p.Prime] {S : Submodule (ZMod p) (Vec p)}
    (hS : Module.finrank (ZMod p) S = 2) :
    ∃ e0 e1 : Vec p, e0 ∈ S ∧ e1 ∈ S ∧
      (∀ a b : ZMod p, a • e0 + b • e1 = 0 → a = 0 ∧ b = 0) ∧
      (∀ v ∈ S, ∃ a b : ZMod p, v = a • e0 + b • e1) := by
  have hbot : Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) (Vec p)) < Module.finrank (ZMod p) S := by
    rw [finrank_bot, hS]; decide
  rcases exists_not_mem_of_finrank_lt hbot with ⟨e0, he0S, he0ne⟩
  have he0 : e0 ≠ 0 := by simpa using he0ne
  have hle1 : Submodule.span (ZMod p) {e0} ≤ S := Submodule.span_le.mpr (by simpa using he0S)
  have hf1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {e0}) = 1 :=
    finrank_span_singleton he0
  rcases exists_not_mem_of_finrank_lt (by omega :
      Module.finrank (ZMod p) (Submodule.span (ZMod p) {e0}) < Module.finrank (ZMod p) S) with
    ⟨e1, he1S, he1n⟩
  have hli2 : ∀ a b : ZMod p, a • e0 + b • e1 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right he0, rfl⟩
    · exfalso
      apply he1n
      have he1eq : e1 = (-b⁻¹ * a) • e0 := by
        have h1 : b • e1 = (-a) • e0 := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
        calc e1 = b⁻¹ • (b • e1) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = b⁻¹ • ((-a) • e0) := by rw [h1]
          _ = (-b⁻¹ * a) • e0 := by rw [smul_smul]; ring_nf
      rw [he1eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))
  have hspan_eq : Submodule.span (ZMod p) (Set.range ![e0, e1]) = S := by
    have hli_vec : LinearIndependent (ZMod p) ![e0, e1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      obtain ⟨h0, h1⟩ := hli2 (c 0) (c 1) hc
      intro i; fin_cases i <;> assumption
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    · rw [finrank_span_eq_card hli_vec, Fintype.card_fin, hS]
  refine ⟨e0, e1, he0S, he1S, hli2, fun v hv => ?_⟩
  rw [← hspan_eq] at hv
  rcases (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hv with ⟨c, hc⟩
  rw [Fin.sum_univ_two] at hc
  exact ⟨c 0, c 1, hc.symm⟩

lemma exists_extend_basis2 {p : ℕ} [Fact p.Prime] {S : Submodule (ZMod p) (Vec p)}
    (hS : Module.finrank (ZMod p) S = 2) {e0 e1 : Vec p} (he0 : e0 ∈ S) (he1 : e1 ∈ S)
    (hli2 : ∀ a b : ZMod p, a • e0 + b • e1 = 0 → a = 0 ∧ b = 0) :
    ∃ e2 e3 : Vec p, LinearIndependent (ZMod p) ![e0, e1, e2, e3] := by
  have htop : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec p)) = 4 := by
    rw [finrank_top]; simp [Vec]
  rcases exists_not_mem_of_finrank_lt (by omega :
      Module.finrank (ZMod p) S < Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec p))) with
    ⟨e2, _, he2n⟩
  have hS_eq : Submodule.span (ZMod p) (Set.range ![e0, e1]) = S := by
    have hli_vec : LinearIndependent (ZMod p) ![e0, e1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc; rw [Fin.sum_univ_two] at hc
      obtain ⟨h0, h1⟩ := hli2 (c 0) (c 1) hc
      intro i; fin_cases i <;> assumption
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card hli_vec, Fintype.card_fin, hS]
  let S3 : Submodule (ZMod p) (Vec p) := Submodule.span (ZMod p) (Set.range ![e0, e1, e2])
  have hf3 : Module.finrank (ZMod p) S3 ≤ 3 := by
    calc Module.finrank (ZMod p) S3
        ≤ (Set.range ![e0, e1, e2]).toFinset.card := finrank_span_le_card _
      _ ≤ 3 := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
  rcases exists_not_mem_of_finrank_lt (by omega :
      Module.finrank (ZMod p) S3 < Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec p))) with
    ⟨e3, _, he3n⟩
  refine ⟨e2, e3, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  have hc3 : c 3 = 0 := by
    by_contra hne
    apply he3n
    have he3eq : e3 = (-(c 3)⁻¹) • (c 0 • e0 + c 1 • e1 + c 2 • e2) := by
      have h1 : c 3 • e3 = -(c 0 • e0 + c 1 • e1 + c 2 • e2) := eq_neg_of_add_eq_zero_right hc
      calc e3 = (c 3)⁻¹ • (c 3 • e3) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c 3)⁻¹ • (-(c 0 • e0 + c 1 • e1 + c 2 • e2)) := by rw [h1]
        _ = (-(c 3)⁻¹) • (c 0 • e0 + c 1 • e1 + c 2 • e2) := by rw [smul_neg, neg_smul]
    rw [he3eq]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  rw [hc3, zero_smul, add_zero] at hc
  have hc2 : c 2 = 0 := by
    by_contra hne
    apply he2n
    rw [← hS_eq]
    have he2eq : e2 = (-(c 2)⁻¹) • (c 0 • e0 + c 1 • e1) := by
      have h1 : c 2 • e2 = -(c 0 • e0 + c 1 • e1) := eq_neg_of_add_eq_zero_right hc
      calc e2 = (c 2)⁻¹ • (c 2 • e2) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c 2)⁻¹ • (-(c 0 • e0 + c 1 • e1)) := by rw [h1]
        _ = (-(c 2)⁻¹) • (c 0 • e0 + c 1 • e1) := by rw [smul_neg, neg_smul]
    rw [he2eq]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  rw [hc2, zero_smul, add_zero] at hc
  obtain ⟨hc0, hc1⟩ := hli2 (c 0) (c 1) hc
  intro i; fin_cases i <;> assumption

lemma mem_imageClass_rep_of_basis {p : ℕ} [Fact p.Prime] {f : Action p} (t : ActiveClass p)
    (e : Fin 4 → Vec p) (hli : LinearIndependent (ZMod p) e) (k0 k1 : H p)
    (h0eq : ∀ j : Fin 4, (actN f k0).mulVec (e j) = ∑ r : Fin 4, (repX p t.1) r j • e r)
    (h1eq : ∀ j : Fin 4, (actN f k1).mulVec (e j) = ∑ r : Fin 4, (repY p t.1) r j • e r) :
    f ∈ imageClass p (repAction p t) := by
  apply mem_imageClass_of_basis e hli k0 k1
  · intro j
    rw [toMat_repAction_h0, add_sub_cancel_left]
    exact h0eq j
  · intro j
    rw [toMat_repAction_h1, add_sub_cancel_left]
    exact h1eq j

/-! #### Case 1: ∃ h, (actN f h)^3 ≠ 0 -/

lemma exhaust_case1 {p : ℕ} [hp : Fact p.Prime] (f : Action p)
    (h : H p) (h3 : (actN f h) ^ 3 ≠ 0) :
    ∃ t : ActiveClass p, f ∈ imageClass p (repAction p t) := by
  have hp5 : 5 ≤ p := by
    have h2 := hp.out.two_le
    have hp2 : p ≠ 2 := by
      intro heq
      apply h3
      exact pow_eq_zero_of_le (actN_pow_p f h) (by omega)
    have hp3 : p ≠ 3 := by
      intro heq
      apply h3
      exact pow_eq_zero_of_le (actN_pow_p f h) (by omega)
    have hp4 : p ≠ 4 := fun h4 => by subst h4; exact (by decide : ¬ Nat.Prime 4) hp.out
    omega
  have hp2 : p ≠ 2 := by omega
  let N := actN f h
  have hN4 : N ^ 4 = 0 := actN_pow_four f h
  have hv_ex : ∃ v : Vec p, (N ^ 3).mulVec v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h3
    ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [N, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  rcases hv_ex with ⟨v, hv⟩
  have mkBasis : ∀ (X : Mat p), X ^ 4 = 0 → (X ^ 3).mulVec v ≠ 0 →
      LinearIndependent (ZMod p) ![(X ^ 3).mulVec v, (X ^ 2).mulVec v, X.mulVec v, v] := by
    intro X hX4 hXv
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hc
    have hX5 : X ^ 5 = 0 := pow_eq_zero_of_le hX4 (by decide)
    have hX6 : X ^ 6 = 0 := pow_eq_zero_of_le hX4 (by decide)
    have hc3 : c 3 = 0 := by
      have h1 := congrArg (X ^ 3).mulVec hc
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← pow_add, ← pow_succ, hX4, hX5, hX6, Matrix.zero_mulVec, smul_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1).resolve_right hXv
    rw [hc3, zero_smul, add_zero] at hc
    have hc2 : c 2 = 0 := by
      have h1 := congrArg (X ^ 2).mulVec hc
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← pow_add, ← pow_succ, hX4, hX5, Matrix.zero_mulVec, smul_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1).resolve_right hXv
    rw [hc2, zero_smul, add_zero] at hc
    have hc1 : c 1 = 0 := by
      have h1 := congrArg X.mulVec hc
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← pow_succ', hX4, Matrix.zero_mulVec, smul_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1).resolve_right hXv
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hXv
    intro i; fin_cases i <;> assumption
  let e : Fin 4 → Vec p := ![(N ^ 3).mulVec v, (N ^ 2).mulVec v, N.mulVec v, v]
  have hli : LinearIndependent (ZMod p) e := mkBasis N hN4 hv
  rcases exists_not_pow_H h with ⟨k, hk⟩
  let M := actN f k
  have hMN : M * N = N * M := actN_comm f k h
  rcases exists_coords_of_li4 hli (M.mulVec v) with ⟨c, hc⟩
  let P : Mat p := c 3 • 1 + c 2 • N + c 1 • N ^ 2 + c 0 • N ^ 3
  have hMP : M = P := by
    apply mat_eq_of_eq_on_li4 hli
    have hcomm_pow : ∀ m : ℕ, M * N ^ m = N ^ m * M := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hMN, ← mul_assoc]
    have hPcomm : ∀ m : ℕ, P * N ^ m = N ^ m * P := by
      intro m
      have hN1 : N * N ^ m = N ^ m * N := by rw [← pow_succ', ← pow_succ]
      have hNk : ∀ k, N ^ k * N ^ m = N ^ m * N ^ k := fun k => by
        rw [← pow_add, ← pow_add, add_comm]
      simp only [P, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hN1, hNk]
    have hPv : M.mulVec v = P.mulVec v := by
      rw [hc, Fin.sum_univ_four]
      simp only [P, e, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      abel
    intro j
    fin_cases j
    · change M.mulVec ((N ^ 3).mulVec v) = P.mulVec ((N ^ 3).mulVec v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm_pow 3, hPcomm 3,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
    · change M.mulVec ((N ^ 2).mulVec v) = P.mulVec ((N ^ 2).mulVec v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm_pow 2, hPcomm 2,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
    · change M.mulVec (N.mulVec v) = P.mulVec (N.mulVec v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMN]
      have hP1 : P * N = N * P := by simpa using hPcomm 1
      rw [hP1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
    · exact hPv
  have hc3 : c 3 = 0 := by
    have hM4 : M ^ 4 = 0 := actN_pow_four f k
    have hN3M : (N ^ 3 * M).mulVec v = c 3 • (N ^ 3).mulVec v := by
      rw [hMP]
      have h5 : N ^ 5 = 0 := pow_eq_zero_of_le hN4 (by decide)
      have h6 : N ^ 6 = 0 := pow_eq_zero_of_le hN4 (by decide)
      have hmul : N ^ 3 * P = c 3 • N ^ 3 := by
        simp only [P, mul_add, mul_smul_comm, mul_one, ← pow_succ, ← pow_add, hN4, h5, h6,
          smul_zero, add_zero]
      rw [hmul, Matrix.smul_mulVec]
    have hpow : ∀ m : ℕ, (N ^ 3 * M ^ m).mulVec v = (c 3) ^ m • (N ^ 3).mulVec v := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hcomm : M ^ m * N ^ 3 = N ^ 3 * M ^ m := by
          have : Commute M N := hMN
          exact (this.pow_left m).pow_right 3
        calc (N ^ 3 * M ^ (m + 1)).mulVec v
            = (N ^ 3 * (M ^ m * M)).mulVec v := by rw [pow_succ M m]
          _ = ((N ^ 3 * M ^ m) * M).mulVec v := by rw [← mul_assoc]
          _ = ((M ^ m * N ^ 3) * M).mulVec v := by rw [hcomm]
          _ = (M ^ m * (N ^ 3 * M)).mulVec v := by rw [mul_assoc]
          _ = (M ^ m).mulVec ((N ^ 3 * M).mulVec v) := by rw [← Matrix.mulVec_mulVec]
          _ = (M ^ m).mulVec (c 3 • (N ^ 3).mulVec v) := by rw [hN3M]
          _ = c 3 • (M ^ m * N ^ 3).mulVec v := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          _ = c 3 • (N ^ 3 * M ^ m).mulVec v := by rw [hcomm]
          _ = c 3 • ((c 3) ^ m • (N ^ 3).mulVec v) := by rw [ih]
          _ = (c 3) ^ (m + 1) • (N ^ 3).mulVec v := by rw [smul_smul, ← pow_succ']
    have h0 := hpow 4
    rw [hM4, mul_zero, Matrix.zero_mulVec] at h0
    have h40 : (c 3) ^ 4 = 0 := (smul_eq_zero.mp h0.symm).resolve_right hv
    by_contra hne
    exact pow_ne_zero 4 hne h40
  let k' := h ^ (-c 2).val * k
  have hk'ne : k' ≠ 1 := by
    intro h1
    apply hk (c 2)
    have h2 : h ^ (-c 2).val * k = 1 := h1
    calc k = 1 * k := (one_mul k).symm
      _ = (h ^ (c 2).val * h ^ (-c 2).val) * k := by rw [mul_comm (h ^ (c 2).val), H_pow_neg_mul]
      _ = h ^ (c 2).val * (h ^ (-c 2).val * k) := mul_assoc _ _ _
      _ = h ^ (c 2).val := by rw [h2, mul_one]
  let a2 : ZMod p := ((-c 2).val.choose 2 : ZMod p)
  let a3 : ZMod p := ((-c 2).val.choose 3 : ZMod p)
  let d2 : ZMod p := a2 + c 1 - c 2 * c 2
  let d3 : ZMod p := a3 + c 0 - c 2 * c 1 + a2 * c 2
  have hNk' : actN f k' = d2 • N ^ 2 + d3 • N ^ 3 := by
    rw [actN_mul, actN_pow_zmod]
    change ((-c 2) • N + a2 • N ^ 2 + a3 • N ^ 3) + M +
      ((-c 2) • N + a2 • N ^ 2 + a3 • N ^ 3) * M = d2 • N ^ 2 + d3 • N ^ 3
    rw [hMP]
    simp only [P, hc3, zero_smul, zero_add]
    have hN2 : N * N = N ^ 2 := (sq N).symm
    have hN5 : N ^ 5 = 0 := pow_eq_zero_of_le hN4 (by decide)
    have hN6 : N ^ 6 = 0 := pow_eq_zero_of_le hN4 (by decide)
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← pow_add, ← pow_succ,
      ← pow_succ', hN2, hN4, hN5, hN6, smul_zero, add_zero, smul_smul]
    simp only [d2, d3, add_smul, sub_smul, smul_add, neg_smul, smul_neg, smul_smul, mul_neg,
      mul_comm a2 (c 2), mul_comm (c 1) (c 2)]
    abel
  have hNk'2 : (actN f k') ^ 2 = 0 := by
    rw [hNk', sq]
    have hN5 : N ^ 5 = 0 := pow_eq_zero_of_le hN4 (by decide)
    have hN6 : N ^ 6 = 0 := pow_eq_zero_of_le hN4 (by decide)
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← pow_add, hN4, hN5, hN6,
      smul_zero, add_zero]
  by_cases hd2 : d2 = 0
  · have hd3 : d3 ≠ 0 := by
      intro hd30
      apply hk'ne
      rw [← actN_eq_zero_iff f, hNk', hd2, hd30, zero_smul, zero_smul, add_zero]
    let k'' := k' ^ (d3⁻¹).val
    have hNk'' : actN f k'' = N ^ 3 := by
      rw [actN_pow_zmod, hNk'2, pow_succ, hNk'2, zero_mul, smul_zero, smul_zero, add_zero, add_zero,
        hNk', hd2, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hd3, one_smul]
    refine ⟨⟨.c4Cube, by simp [active, hp5]⟩, mem_imageClass_rep_of_basis _ e hli h k'' ?_ ?_⟩
    · intro j
      change N.mulVec (e j) = _
      fin_cases j <;>
      · simp [repX, E_apply, e, Matrix.mulVec_mulVec, ← pow_succ', ← sq, hN4]
    · intro j
      rw [hNk'']
      have hN5 : N ^ 5 = 0 := pow_eq_zero_of_le hN4 (by decide)
      have hN6 : N ^ 6 = 0 := pow_eq_zero_of_le hN4 (by decide)
      fin_cases j <;>
      · simp [repY, E_apply, e, Matrix.mulVec_mulVec, ← pow_succ, ← pow_add,
          hN4, hN5, hN6]
  · let k'' := k' ^ (d2⁻¹).val
    let lam : ZMod p := d2⁻¹ * d3
    have hNk'' : actN f k'' = N ^ 2 + lam • N ^ 3 := by
      rw [actN_pow_zmod, hNk'2, pow_succ, hNk'2, zero_mul, smul_zero, smul_zero, add_zero, add_zero,
        hNk', smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hd2, one_smul]
    have hNk''2 : (actN f k'') ^ 2 = 0 := by
      rw [hNk'', sq]
      have hN5 : N ^ 5 = 0 := pow_eq_zero_of_le hN4 (by decide)
      have hN6 : N ^ 6 = 0 := pow_eq_zero_of_le hN4 (by decide)
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← pow_add, hN4, hN5, hN6,
        smul_zero, add_zero]
    let s : ZMod p := lam * (2 : ZMod p)⁻¹
    let h' := h * k'' ^ s.val
    let N' := actN f h'
    have hN' : N' = N + s • N ^ 2 + (s * lam + s) • N ^ 3 := by
      change actN f (h * k'' ^ s.val) = _
      rw [actN_mul, actN_pow_zmod, hNk''2, pow_succ, hNk''2, zero_mul, smul_zero, smul_zero,
        add_zero, add_zero, hNk'']
      change N + s • (N ^ 2 + lam • N ^ 3) + N * (s • (N ^ 2 + lam • N ^ 3)) = _
      simp only [mul_add, smul_add, mul_smul_comm, smul_smul, ← pow_succ', hN4, smul_zero, add_zero]
      rw [add_smul]; abel
    have hN'2 : N' ^ 2 = actN f k'' := by
      rw [sq, hN', hNk'']
      have hN2 : N * N = N ^ 2 := (sq N).symm
      have hN5 : N ^ 5 = 0 := pow_eq_zero_of_le hN4 (by decide)
      have hN6 : N ^ 6 = 0 := pow_eq_zero_of_le hN4 (by decide)
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← pow_add, ← pow_succ,
        ← pow_succ', hN2, hN4, hN5, hN6, smul_zero, add_zero]
      have h2s : s + s = lam := by
        have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
        calc s + s = lam * ((2 : ZMod p)⁻¹ * 2) := by simp only [s]; ring
          _ = lam := by rw [inv_mul_cancel₀ h2ne, mul_one]
      rw [← h2s, add_smul]; abel
    have hN'3 : N' ^ 3 = N ^ 3 := by
      rw [pow_succ, hN'2, hNk'', hN']
      have hN5 : N ^ 5 = 0 := pow_eq_zero_of_le hN4 (by decide)
      have hN6 : N ^ 6 = 0 := pow_eq_zero_of_le hN4 (by decide)
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_add,
        hN4, hN5, hN6, smul_zero, add_zero]
    have hN'4 : N' ^ 4 = 0 := actN_pow_four f h'
    have hv' : (N' ^ 3).mulVec v ≠ 0 := by rwa [hN'3]
    let e' : Fin 4 → Vec p := ![(N' ^ 3).mulVec v, (N' ^ 2).mulVec v, N'.mulVec v, v]
    have hli' : LinearIndependent (ZMod p) e' := mkBasis N' hN'4 hv'
    refine ⟨⟨.c4Sq, by simp [active, hp5]⟩, mem_imageClass_rep_of_basis _ e' hli' h' k'' ?_ ?_⟩
    · intro j
      change N'.mulVec (e' j) = _
      fin_cases j <;>
      · simp [repX, E_apply, e', Matrix.mulVec_mulVec, ← pow_succ', ← sq, hN'4]
    · intro j
      rw [← hN'2]
      have hN'5 : N' ^ 5 = 0 := pow_eq_zero_of_le hN'4 (by decide)
      fin_cases j <;>
      · simp [repY, E_apply, e', Matrix.mulVec_mulVec, ← pow_succ, ← pow_add,
          hN'4, hN'5]

/-! #### Case 2: ∀ h, (actN f h)^3 = 0 and ∃ h, (actN f h)^2 ≠ 0 -/

lemma exhaust_case2 {p : ℕ} [hp : Fact p.Prime] (f : Action p)
    (hall3 : ∀ h : H p, (actN f h) ^ 3 = 0)
    (h : H p) (h2 : (actN f h) ^ 2 ≠ 0) :
    ∃ t : ActiveClass p, f ∈ imageClass p (repAction p t) := by
  have hp3 : 3 ≤ p := by
    have h2le := hp.out.two_le
    have hp2 : p ≠ 2 := by
      intro heq
      apply h2
      exact pow_eq_zero_of_le (actN_pow_p f h) (by omega)
    omega
  have hp2 : p ≠ 2 := by omega
  let N := actN f h
  have hN3 : N ^ 3 = 0 := hall3 h
  have hv_ex : ∃ v : Vec p, (N ^ 2).mulVec v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h2
    ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [N, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  rcases hv_ex with ⟨e2, he2⟩
  let e1 := N.mulVec e2
  let e0 := (N ^ 2).mulVec e2
  have he0ne : e0 ≠ 0 := he2
  have hNe0 : N.mulVec e0 = 0 := by
    change N.mulVec ((N ^ 2).mulVec e2) = 0
    rw [Matrix.mulVec_mulVec, ← pow_succ', hN3, Matrix.zero_mulVec]
  have hNe1 : N.mulVec e1 = e0 := by
    change N.mulVec (N.mulVec e2) = (N ^ 2).mulVec e2
    rw [Matrix.mulVec_mulVec, ← sq]
  have hN2e1 : (N ^ 2).mulVec e1 = 0 := by
    change (N ^ 2).mulVec (N.mulVec e2) = 0
    rw [Matrix.mulVec_mulVec, ← pow_succ, hN3, Matrix.zero_mulVec]
  have hN2e0 : (N ^ 2).mulVec e0 = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hNe0, Matrix.mulVec_zero]
  -- Find e3 ∈ ker(N) \ span{e0}
  have hker_ge2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N)) := by
    by_contra hlt
    have hker_le1 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N)) ≤ 1 := by omega
    have hker_ge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N)) := by
      have hle : Submodule.span (ZMod p) {e0} ≤ LinearMap.ker (Matrix.toLin' N) := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hNe0
      calc 1 = Module.finrank (ZMod p) (Submodule.span (ZMod p) {e0}) :=
              (finrank_span_singleton he0ne).symm
        _ ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N)) := Submodule.finrank_mono hle
    have hker_eq1 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N)) = 1 := by omega
    have hrank_add := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' N)
    have hfv : Module.finrank (ZMod p) (Fin 4 → ZMod p) = 4 := by simp
    have hrange_eq3 : Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' N)) = 3 := by omega
    have hker2_le3 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 2))) ≤ 3 := by
      have hne_top : LinearMap.ker (Matrix.toLin' (N ^ 2)) ≠ ⊤ := by
        intro htop
        have : e2 ∈ LinearMap.ker (Matrix.toLin' (N ^ 2)) := by rw [htop]; trivial
        exact he2 this
      have hlt4 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 2))) <
          Module.finrank (ZMod p) (Fin 4 → ZMod p) :=
        Submodule.finrank_lt hne_top
      omega
    have hrange_le : LinearMap.range (Matrix.toLin' N) ≤ LinearMap.ker (Matrix.toLin' (N ^ 2)) := by
      rintro _ ⟨w, rfl⟩
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ, hN3,
        Matrix.zero_mulVec]
    have hker2_eq3 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 2))) = 3 := by
      have := Submodule.finrank_mono hrange_le; omega
    -- Wait: ker(N^2) has dim 3, so range(N^2) has dim 1!
    -- No! Compute dim(N(range N)) using rank-nullity on N restricted to range N:
    -- Better: ker(N) ≤ range(N) (since e0 = N e1 ∈ range N and dim ker N = 1)!
    -- So ker(N.domRestrict (range N)) has dim 1, hence range(N.domRestrict (range N)) = range(N^2) has dim 3 - 1 = 2!
    -- Contradicting dim range(N^2) = 4 - dim ker(N^2) = 1!!
    have hrange2_eq1 : Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (N ^ 2))) = 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (N ^ 2))
      omega
    let g := (Matrix.toLin' N).domRestrict (LinearMap.range (Matrix.toLin' N))
    have hker_g : Module.finrank (ZMod p) (LinearMap.ker g) ≤ 1 := by
      have hinj : Function.Injective (LinearMap.ker g).subtype := Subtype.val_injective
      let φ : LinearMap.ker g →ₗ[ZMod p] LinearMap.ker (Matrix.toLin' N) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hφinj : Function.Injective φ := fun a b hab => by
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun x : LinearMap.ker (Matrix.toLin' N) => x.1) hab
      calc Module.finrank (ZMod p) (LinearMap.ker g)
          ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N)) :=
            LinearMap.finrank_le_finrank_of_injective hφinj
        _ = 1 := hker_eq1
    have hrg_le : LinearMap.range g ≤ LinearMap.range (Matrix.toLin' (N ^ 2)) := by
      rintro _ ⟨⟨_, ⟨w, rfl⟩⟩, rfl⟩
      refine ⟨w, ?_⟩
      simp [g, Matrix.toLin'_apply, Matrix.mulVec_mulVec, sq]
    have hrg_le1 : Module.finrank (ZMod p) (LinearMap.range g) ≤ 1 :=
      (Submodule.finrank_mono hrg_le).trans hrange2_eq1.le
    have hadd_g := LinearMap.finrank_range_add_finrank_ker g
    omega
  have hf1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {e0}) = 1 :=
    finrank_span_singleton he0ne
  rcases exists_not_mem_of_finrank_lt (by omega :
      Module.finrank (ZMod p) (Submodule.span (ZMod p) {e0}) <
      Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N))) with ⟨e3, he3ker, he3not⟩
  have hNe3 : N.mulVec e3 = 0 := he3ker
  have hN2e3 : (N ^ 2).mulVec e3 = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hNe3, Matrix.mulVec_zero]
  let e : Fin 4 → Vec p := ![e0, e1, e2, e3]
  have hli : LinearIndependent (ZMod p) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    have hc2 : c 2 = 0 := by
      have h1 := congrArg (N ^ 2).mulVec hc
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
        hN2e0, hN2e1, hN2e3, smul_zero, zero_add, add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right he0ne
    rw [hc2, zero_smul, add_zero] at hc
    have hc1 : c 1 = 0 := by
      have h1 := congrArg N.mulVec hc
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
        hNe0, hNe1, hNe3, smul_zero, zero_add, add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right he0ne
    rw [hc1, zero_smul, add_zero] at hc
    have hc3 : c 3 = 0 := by
      by_contra hne
      apply he3not
      have he3eq : e3 = (-(c 3)⁻¹ * c 0) • e0 := by
        have h1 : c 3 • e3 = -(c 0 • e0) := eq_neg_of_add_eq_zero_right hc
        calc e3 = (c 3)⁻¹ • (c 3 • e3) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (c 3)⁻¹ • (-(c 0 • e0)) := by rw [h1]
          _ = (-(c 3)⁻¹ * c 0) • e0 := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
      rw [he3eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))
    rw [hc3, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right he0ne
    intro i; fin_cases i <;> assumption
  rcases exists_not_pow_H h with ⟨k, hk⟩
  let M := actN f k
  have hMN : M * N = N * M := actN_comm f k h
  have hM3 : M ^ 3 = 0 := hall3 k
  -- Express M e2 and M e3 in basis e
  rcases exists_coords_of_li4 hli (M.mulVec e2) with ⟨c, hc⟩
  rw [Fin.sum_univ_four] at hc
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc
  have hMe1 : M.mulVec e1 = c 1 • e0 + c 2 • e1 := by
    change M.mulVec (N.mulVec e2) = _
    rw [Matrix.mulVec_mulVec, hMN, ← Matrix.mulVec_mulVec, hc]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hNe0, hNe1, hNe3, smul_zero, zero_add, add_zero]
    rfl
  have hMe0 : M.mulVec e0 = c 2 • e0 := by
    change M.mulVec ((N ^ 2).mulVec e2) = _
    have hMN2 : M * N ^ 2 = N ^ 2 * M := by
      rw [sq, ← mul_assoc, hMN, mul_assoc, hMN, ← mul_assoc]
    rw [Matrix.mulVec_mulVec, hMN2, ← Matrix.mulVec_mulVec, hc]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hN2e0, hN2e1, hN2e3, smul_zero, zero_add, add_zero]
    rfl
  have hc2 : c 2 = 0 := by
    have hM3e0 : (M ^ 3).mulVec e0 = (c 2) ^ 3 • e0 := by
      calc (M ^ 3).mulVec e0 = M.mulVec (M.mulVec (M.mulVec e0)) := by
              rw [pow_succ', pow_succ', pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (c 2) ^ 3 • e0 := by
              simp only [hMe0, Matrix.mulVec_smul, smul_smul]; ring_nf
    rw [hM3, Matrix.zero_mulVec] at hM3e0
    have h30 : (c 2) ^ 3 = 0 := (smul_eq_zero.mp hM3e0.symm).resolve_right he0ne
    by_contra hne
    exact pow_ne_zero 3 hne h30
  rw [hc2, zero_smul, add_zero] at hMe1
  rw [hc2, zero_smul] at hMe0
  rw [hc2, zero_smul, add_zero] at hc
  rcases exists_coords_of_li4 hli (M.mulVec e3) with ⟨q, hq⟩
  rw [Fin.sum_univ_four] at hq
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hq
  have hNMe3 : N.mulVec (M.mulVec e3) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hMN, ← Matrix.mulVec_mulVec, hNe3, Matrix.mulVec_zero]
  rw [hq] at hNMe3
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hNe0, hNe1, hNe3, smul_zero, zero_add,
    add_zero] at hNMe3
  have hq12 : q 1 • e0 + q 2 • e1 = 0 := hNMe3
  have hq_12_zero : q 1 = 0 ∧ q 2 = 0 := by
    have hli0 := (Fintype.linearIndependent_iff.mp hli) ![q 1, q 2, 0, 0] (by
      rw [Fin.sum_univ_four]; simpa [e] using hq12)
    exact ⟨hli0 0, hli0 1⟩
  rw [hq_12_zero.1, hq_12_zero.2, zero_smul, zero_smul, add_zero, add_zero] at hq
  have hq3 : q 3 = 0 := by
    have hM2e3 : M.mulVec (M.mulVec e3) = (q 3 * q 0) • e0 + (q 3 ^ 2) • e3 := by
      rw [hq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMe0, smul_zero,
        zero_add, hq, smul_add, smul_smul, smul_smul, ← sq]
    have hM3e3 : (M ^ 3).mulVec e3 = (q 3 ^ 2 * q 0) • e0 + (q 3 ^ 3) • e3 := by
      rw [pow_succ', pow_succ', pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hM2e3, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMe0, smul_zero,
        zero_add, hq, smul_add, smul_smul, smul_smul, ← pow_succ]
    rw [hM3, Matrix.zero_mulVec] at hM3e3
    have hli0 := (Fintype.linearIndependent_iff.mp hli) ![q 3 ^ 2 * q 0, 0, 0, q 3 ^ 3] (by
      rw [Fin.sum_univ_four]; simpa [e] using hM3e3.symm)
    have h30 : q 3 ^ 3 = 0 := hli0 3
    by_contra hne
    exact pow_ne_zero 3 hne h30
  rw [hq3, zero_smul, add_zero] at hq
  -- Now M e0 = 0, M e1 = c 1 • e0, M e2 = c 0 • e0 + c 1 • e1 + c 3 • e3, M e3 = q 0 • e0!
  -- Kill c 1 by replacing k with k' = h ^ (-c 1).val * k!
  let k' := h ^ (-c 1).val * k
  have hk'ne : k' ≠ 1 := by
    intro h1
    apply hk (c 1)
    have h1' : h ^ (-c 1).val * k = 1 := h1
    calc k = (h ^ (c 1).val * h ^ (-c 1).val) * k := by
            rw [mul_comm (h ^ (c 1).val), H_pow_neg_mul, one_mul]
      _ = h ^ (c 1).val * (h ^ (-c 1).val * k) := mul_assoc _ _ _
      _ = h ^ (c 1).val := by rw [h1', mul_one]
  let M' := actN f k'
  let a2 : ZMod p := ((-c 1).val.choose 2 : ZMod p)
  have hNh_pow : actN f (h ^ (-c 1).val) = (-c 1) • N + a2 • N ^ 2 := by
    rw [actN_pow_zmod, hN3, smul_zero, add_zero]
  have hM'e0 : M'.mulVec e0 = 0 := by
    change (actN f (h ^ (-c 1).val * k)).mulVec e0 = 0
    rw [actN_mul, hNh_pow]
    change (((-c 1) • N + a2 • N ^ 2) + M + ((-c 1) • N + a2 • N ^ 2) * M).mulVec e0 = 0
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hNe0, hN2e0, hMe0,
      smul_zero, Matrix.mulVec_zero, add_zero]
  have hM'e1 : M'.mulVec e1 = 0 := by
    change (actN f (h ^ (-c 1).val * k)).mulVec e1 = 0
    rw [actN_mul, hNh_pow]
    change (((-c 1) • N + a2 • N ^ 2) + M + ((-c 1) • N + a2 • N ^ 2) * M).mulVec e1 = 0
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, hNe1, hN2e1, hMe1, hNe0, hN2e0, smul_zero, neg_zero, add_zero,
      neg_smul, neg_add_cancel]
  let d : ZMod p := q 0
  let c3 : ZMod p := c 3
  let c' : ZMod p := a2 + c 0 - c 1 * c 1
  have hM'e3 : M'.mulVec e3 = d • e0 := by
    change (actN f (h ^ (-c 1).val * k)).mulVec e3 = d • e0
    rw [actN_mul, hNh_pow]
    change (((-c 1) • N + a2 • N ^ 2) + M + ((-c 1) • N + a2 • N ^ 2) * M).mulVec e3 = d • e0
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      hNe3, hN2e3, hq, hNe0, hN2e0, smul_zero, add_zero, zero_add]
    rfl
  have hM'e2 : M'.mulVec e2 = c' • e0 + c3 • e3 := by
    change (actN f (h ^ (-c 1).val * k)).mulVec e2 = c' • e0 + c3 • e3
    rw [actN_mul, hNh_pow]
    change (((-c 1) • N + a2 • N ^ 2) + M + ((-c 1) • N + a2 • N ^ 2) * M).mulVec e2 = c' • e0 + c3 • e3
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc,
      Matrix.mulVec_add, Matrix.mulVec_smul, hNe0, hNe1, hNe3, hN2e0, hN2e1, hN2e3,
      smul_zero, add_zero, zero_add]
    change (-c 1) • e1 + a2 • e0 + (c 0 • e0 + c 1 • e1 + c 3 • e3) +
      c 1 • (-c 1) • e0 = c' • e0 + c3 • e3
    simp only [c', c3, smul_smul, add_smul, sub_smul, neg_smul, smul_neg]
    abel
  have hM'2e0 : (M' ^ 2).mulVec e0 = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hM'e0, Matrix.mulVec_zero]
  have hM'2e1 : (M' ^ 2).mulVec e1 = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hM'e1, Matrix.mulVec_zero]
  have hM'2e3 : (M' ^ 2).mulVec e3 = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hM'e3, Matrix.mulVec_smul, hM'e0, smul_zero]
  have hM'2e2 : (M' ^ 2).mulVec e2 = (c3 * d) • e0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hM'e2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hM'e0, hM'e3, smul_zero, zero_add, smul_smul]
  -- Split into 4 subcases on (d = 0, c3 = 0)
  by_cases hd0 : d = 0
  · by_cases hc30 : c3 = 0
    · -- Subcase 2a: d = 0, c3 = 0 -> c31Fix2C2
      have hc'ne : c' ≠ 0 := by
        intro hc'0
        apply hk'ne
        rw [← actN_eq_zero_iff f]
        apply mat_eq_of_eq_on_li4 hli
        intro j; rw [Matrix.zero_mulVec]; fin_cases j
        · exact hM'e0
        · exact hM'e1
        · simpa [e, hc'0, hc30] using hM'e2
        · simpa [e, hd0] using hM'e3
      have hM'2 : M' ^ 2 = 0 := by
        apply mat_eq_of_eq_on_li4 hli
        intro j; rw [Matrix.zero_mulVec]; fin_cases j
        · exact hM'2e0
        · exact hM'2e1
        · simpa [e, hd0] using hM'2e2
        · exact hM'2e3
      let k'' := k' ^ (c'⁻¹).val
      have hM'' : actN f k'' = c'⁻¹ • M' := by
        rw [actN_pow_zmod, hM'2, pow_succ, hM'2, zero_mul, smul_zero, smul_zero, add_zero, add_zero]
      refine ⟨⟨.c31Fix2C2, by simp [active, hp3]⟩, mem_imageClass_rep_of_basis _ e hli h k'' ?_ ?_⟩
      · intro j; change N.mulVec (e j) = _
        fin_cases j <;> (simp [e, repX, E_apply, hNe0, hNe1, hNe3]; try rfl)
      · intro j; rw [hM'', Matrix.smul_mulVec]
        fin_cases j <;>
        simp [e, repY, E_apply, hM'e0, hM'e1, hM'e2, hM'e3, hd0, hc30,
          smul_smul, inv_mul_cancel₀ hc'ne]
    · -- Subcase 2c: d = 0, c3 ≠ 0 -> c31Fix2C3
      have hM'2 : M' ^ 2 = 0 := by
        apply mat_eq_of_eq_on_li4 hli
        intro j; rw [Matrix.zero_mulVec]; fin_cases j
        · exact hM'2e0
        · exact hM'2e1
        · simpa [e, hd0] using hM'2e2
        · exact hM'2e3
      let k'' := k' ^ (c3⁻¹).val
      have hM'' : actN f k'' = c3⁻¹ • M' := by
        rw [actN_pow_zmod, hM'2, pow_succ, hM'2, zero_mul, smul_zero, smul_zero, add_zero, add_zero]
      let e3' := e3 + (c3⁻¹ * c') • e0
      let e' : Fin 4 → Vec p := ![e0, e1, e2, e3']
      have hli' : LinearIndependent (ZMod p) e' := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        rw [Fin.sum_univ_four] at ha
        have ha' : (a 0 + a 3 * (c3⁻¹ * c')) • e0 + a 1 • e1 + a 2 • e2 + a 3 • e3 = 0 := by
          simp only [e', e3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_add, smul_smul] at ha
          rw [add_smul]; linear_combination ha
        have h0 := (Fintype.linearIndependent_iff.mp hli) ![a 0 + a 3 * (c3⁻¹ * c'), a 1, a 2, a 3] (by
          rw [Fin.sum_univ_four]; simpa [e] using ha')
        have ha3 : a 3 = 0 := h0 3
        have ha0 : a 0 = 0 := by have := h0 0; simpa [ha3] using this
        intro i; fin_cases i
        · exact ha0
        · exact h0 1
        · exact h0 2
        · exact ha3
      refine ⟨⟨.c31Fix2C3, by simp [active, hp3]⟩, mem_imageClass_rep_of_basis _ e' hli' h k'' ?_ ?_⟩
      · intro j; change N.mulVec (e' j) = _
        fin_cases j <;>
        (simp [e', e3', repX, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          hNe0, hNe1, hNe3]; try rfl)
      · intro j; rw [hM'', Matrix.smul_mulVec]
        fin_cases j
        · simp [e', repY, E_apply, hM'e0]
        · simp [e', repY, E_apply, hM'e1]
        · simp only [e', e3', Fin.sum_univ_four, repY, E_apply]
          change c3⁻¹ • M'.mulVec e2 = _
          rw [hM'e2]
          simp [smul_add, smul_smul, inv_mul_cancel₀ hc30, add_comm]
        · simp [e', e3', repY, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
            hM'e0, hM'e3, hd0]
  · by_cases hc30 : c3 = 0
    · -- Subcase 2b: d ≠ 0, c3 = 0 -> c31Fix1
      have hM'2 : M' ^ 2 = 0 := by
        apply mat_eq_of_eq_on_li4 hli
        intro j; rw [Matrix.zero_mulVec]; fin_cases j
        · exact hM'2e0
        · exact hM'2e1
        · simpa [e, hc30] using hM'2e2
        · exact hM'2e3
      let k'' := k' ^ (d⁻¹).val
      have hM'' : actN f k'' = d⁻¹ • M' := by
        rw [actN_pow_zmod, hM'2, pow_succ, hM'2, zero_mul, smul_zero, smul_zero, add_zero, add_zero]
      let e2' := e2 - (d⁻¹ * c') • e3
      let e' : Fin 4 → Vec p := ![e0, e1, e2', e3]
      have hli' : LinearIndependent (ZMod p) e' := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        rw [Fin.sum_univ_four] at ha
        have ha' : a 0 • e0 + a 1 • e1 + a 2 • e2 + (a 3 - a 2 * (d⁻¹ * c')) • e3 = 0 := by
          simp only [e', e2', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_sub, smul_smul] at ha
          rw [sub_smul]; linear_combination ha
        have h0 := (Fintype.linearIndependent_iff.mp hli) ![a 0, a 1, a 2, a 3 - a 2 * (d⁻¹ * c')] (by
          rw [Fin.sum_univ_four]; simpa [e] using ha')
        have ha2 : a 2 = 0 := h0 2
        have ha3 : a 3 = 0 := by have := h0 3; simpa [ha2] using this
        intro i; fin_cases i
        · exact h0 0
        · exact h0 1
        · exact ha2
        · exact ha3
      refine ⟨⟨.c31Fix1, by simp [active, hp3]⟩, mem_imageClass_rep_of_basis _ e' hli' h k'' ?_ ?_⟩
      · intro j; change N.mulVec (e' j) = _
        fin_cases j <;>
        (simp [e', e2', repX, E_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
          hNe0, hNe1, hNe3]; try rfl)
      · intro j; rw [hM'', Matrix.smul_mulVec]
        fin_cases j
        · simp [e', repY, E_apply, hM'e0]
        · simp [e', repY, E_apply, hM'e1]
        · simp only [e', e2', Fin.sum_univ_four, repY, E_apply]
          change d⁻¹ • M'.mulVec (e2 - (d⁻¹ * c') • e3) = _
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hM'e2, hM'e3, hc30, zero_smul, add_zero, smul_smul]
          have : d⁻¹ * c' * d = c' := by rw [mul_comm (d⁻¹ * c'), ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
          simp [this]
        · simp [e', repY, E_apply, hM'e3, smul_smul, inv_mul_cancel₀ hd0]
    · -- Subcase 2d & 2e: d ≠ 0 ∧ c3 ≠ 0
      let e2' := e2 - (c' * d⁻¹) • e3
      let e3' := c3 • e3
      have hNe2' : N.mulVec e2' = e1 := by
        simp [e2', Matrix.mulVec_sub, Matrix.mulVec_smul, hNe3]; rfl
      have hNe3' : N.mulVec e3' = 0 := by simp [e3', Matrix.mulVec_smul, hNe3]
      have hM'e2' : M'.mulVec e2' = e3' := by
        simp only [e2', e3', Matrix.mulVec_sub, Matrix.mulVec_smul, hM'e2, hM'e3, smul_smul]
        have : c' * d⁻¹ * d = c' := by rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one]
        rw [this]; abel
      have hM'e3' : M'.mulVec e3' = (c3 * d) • e0 := by
        simp [e3', Matrix.mulVec_smul, hM'e3, smul_smul]
      have hli_mid : LinearIndependent (ZMod p) ![e0, e1, e2', e3'] := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        rw [Fin.sum_univ_four] at ha
        have ha' : a 0 • e0 + a 1 • e1 + a 2 • e2 + (a 3 * c3 - a 2 * (c' * d⁻¹)) • e3 = 0 := by
          simp only [e2', e3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_sub, smul_smul] at ha
          rw [sub_smul]; linear_combination ha
        have h0 := (Fintype.linearIndependent_iff.mp hli) ![a 0, a 1, a 2, a 3 * c3 - a 2 * (c' * d⁻¹)] (by
          rw [Fin.sum_univ_four]; simpa [e] using ha')
        have ha2 : a 2 = 0 := h0 2
        have ha3 : a 3 = 0 := by
          have h3eq : a 3 * c3 - a 2 * (c' * d⁻¹) = 0 := h0 3
          simp only [ha2, zero_mul, sub_zero, mul_eq_zero] at h3eq
          exact h3eq.resolve_right hc30
        intro i; fin_cases i
        · exact h0 0
        · exact h0 1
        · exact ha2
        · exact ha3
      have hNM'_zero : N * M' = 0 := by
        apply mat_eq_of_eq_on_li4 hli_mid
        intro j; fin_cases j <;>
        simp [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hM'e0, hM'e1, hM'e2', hM'e3', hNe0, hNe3']
      let alpha : ZMod p := -(c3 * d)
      have halpha0 : alpha ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc30 hd0)
      by_cases hsq : ∃ r : ZMod p, r ^ 2 = alpha
      · -- Subcase 2d: split -> c31QSplit
        rcases hsq with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          intro h0; subst h0; simp at hr; exact halpha0 hr.symm
        have hcd_eq : c3 * d = -(r ^ 2) := by rw [hr]; simp [alpha]
        let k0 := h ^ r.val * k'
        let k1 := h ^ (-r).val * k'
        let X0 := actN f k0
        let Y0 := actN f k1
        have hX0_eq : X0 = r • N + (r.val.choose 2 : ZMod p) • N ^ 2 + M' := by
          change actN f (h ^ r.val * k') = _
          rw [actN_mul, actN_pow_zmod]
          change (r • N + (r.val.choose 2 : ZMod p) • N ^ 2 + (r.val.choose 3 : ZMod p) • N ^ 3) +
            M' + (r • N + (r.val.choose 2 : ZMod p) • N ^ 2 + (r.val.choose 3 : ZMod p) • N ^ 3) * M' = _
          have hN2M' : N ^ 2 * M' = 0 := by rw [sq, mul_assoc, hNM'_zero, mul_zero]
          simp [hN3, add_mul, hNM'_zero, hN2M']
        have hY0_eq : Y0 = (-r) • N + ((-r).val.choose 2 : ZMod p) • N ^ 2 + M' := by
          change actN f (h ^ (-r).val * k') = _
          rw [actN_mul, actN_pow_zmod]
          change ((-r) • N + ((-r).val.choose 2 : ZMod p) • N ^ 2 + ((-r).val.choose 3 : ZMod p) • N ^ 3) +
            M' + ((-r) • N + ((-r).val.choose 2 : ZMod p) • N ^ 2 + ((-r).val.choose 3 : ZMod p) • N ^ 3) * M' = _
          have hN2M' : N ^ 2 * M' = 0 := by rw [sq, mul_assoc, hNM'_zero, mul_zero]
          simp [hN3, add_mul, hNM'_zero, hN2M']
        have hN2e2' : (N ^ 2).mulVec e2' = e0 := by
          rw [sq, ← Matrix.mulVec_mulVec, hNe2', hNe1]
        have hN2e3' : (N ^ 2).mulVec e3' = 0 := by
          rw [sq, ← Matrix.mulVec_mulVec, hNe3', Matrix.mulVec_zero]
        let u0 : Vec p := (-(2 : ZMod p) * r ^ 2) • e0
        let u1 : Vec p := X0.mulVec e2'
        let u2 : Vec p := Y0.mulVec e2'
        let u3 : Vec p := e2'
        have hu0ne : u0 ≠ 0 := by
          refine smul_ne_zero ?_ he0ne
          exact mul_ne_zero (neg_ne_zero.mpr (two_ne_zero_zmod hp2)) (pow_ne_zero 2 hr0)
        have hX0e0 : X0.mulVec e0 = 0 := by
          rw [hX0_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, hNe0, hN2e0, hM'e0]
        have hY0e0 : Y0.mulVec e0 = 0 := by
          rw [hY0_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, hNe0, hN2e0, hM'e0]
        have hX0u0 : X0.mulVec u0 = 0 := by simp [u0, Matrix.mulVec_smul, Matrix.mulVec_neg, hX0e0]
        have hY0u0 : Y0.mulVec u0 = 0 := by simp [u0, Matrix.mulVec_smul, Matrix.mulVec_neg, hY0e0]
        have hX0e1 : X0.mulVec e1 = r • e0 := by
          rw [hX0_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, hNe1, hN2e1, hM'e1]
        have hY0e1 : Y0.mulVec e1 = (-r) • e0 := by
          rw [hY0_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, hNe1, hN2e1, hM'e1]
        have hX0e3' : X0.mulVec e3' = (-(r ^ 2)) • e0 := by
          rw [hX0_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, hNe3', hN2e3', hM'e3', hcd_eq]
        have hY0e3' : Y0.mulVec e3' = (-(r ^ 2)) • e0 := by
          rw [hY0_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, hNe3', hN2e3', hM'e3', hcd_eq]
        have hu1_val : u1 = r • e1 + (r.val.choose 2 : ZMod p) • e0 + e3' := by
          simp [u1, hX0_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hNe2', hN2e2', hM'e2']
        have hu2_val : u2 = (-r) • e1 + ((-r).val.choose 2 : ZMod p) • e0 + e3' := by
          simp [u2, hY0_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, hNe2', hN2e2', hM'e2']
        have hX0u1 : X0.mulVec u1 = 0 := by
          rw [hu1_val]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hX0e1, hX0e0, hX0e3', smul_zero,
            add_zero, smul_smul, ← sq, neg_smul, add_neg_cancel]
        have hX0u2 : X0.mulVec u2 = u0 := by
          rw [hu2_val]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hX0e1, hX0e0, hX0e3', smul_zero,
            add_zero, smul_smul, u0]
          rw [← add_smul]; congr 1; ring
        have hY0u1 : Y0.mulVec u1 = u0 := by
          rw [hu1_val]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hY0e1, hY0e0, hY0e3', smul_zero,
            add_zero, smul_smul, u0]
          rw [← add_smul]; congr 1; ring
        have hY0u2 : Y0.mulVec u2 = 0 := by
          rw [hu2_val]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hY0e1, hY0e0, hY0e3', smul_zero,
            add_zero, smul_smul]
          rw [← add_smul]
          have : -r * -r + -r ^ 2 = 0 := by ring
          rw [this, zero_smul]
        let u : Fin 4 → Vec p := ![u0, u1, u2, u3]
        have hliu : LinearIndependent (ZMod p) u := by
          rw [Fintype.linearIndependent_iff]
          intro a ha
          rw [Fin.sum_univ_four] at ha
          have ha3 : a 3 = 0 := by
            have hX0u3 : X0.mulVec u3 = u1 := rfl
            have h1 := congrArg Y0.mulVec (congrArg X0.mulVec ha)
            simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
              hX0u0, hX0u1, hX0u2, hX0u3, hY0u0, hY0u1, smul_zero, zero_add, add_zero] at h1
            exact (smul_eq_zero.mp h1).resolve_right hu0ne
          rw [ha3, zero_smul, add_zero] at ha
          have ha2 : a 2 = 0 := by
            have h1 := congrArg X0.mulVec ha
            simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
              hX0u0, hX0u1, hX0u2, smul_zero, zero_add] at h1
            exact (smul_eq_zero.mp h1).resolve_right hu0ne
          rw [ha2, zero_smul, add_zero] at ha
          have ha1 : a 1 = 0 := by
            have h1 := congrArg Y0.mulVec ha
            simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
              hY0u0, hY0u1, smul_zero, zero_add] at h1
            exact (smul_eq_zero.mp h1).resolve_right hu0ne
          rw [ha1, zero_smul, add_zero] at ha
          have ha0 : a 0 = 0 := (smul_eq_zero.mp ha).resolve_right hu0ne
          intro i; fin_cases i <;> assumption
        refine ⟨⟨.c31QSplit, rfl⟩, mem_imageClass_rep_of_basis _ u hliu k0 k1 ?_ ?_⟩
        · intro j; change X0.mulVec (u j) = _
          fin_cases j <;> (simp [u, repX, E_apply, hX0u0, hX0u1, hX0u2]; try rfl)
        · intro j; change Y0.mulVec (u j) = _
          fin_cases j <;> (simp [u, repY, E_apply, hY0u0, hY0u1, hY0u2]; try rfl)
      · -- Subcase 2e: anisotropic -> c31QAniso
        push Not at hsq
        obtain ⟨s, hs0, hs⟩ := nonsquare_ratio_is_square hp2 (nonSq_ne_zero hp2) (sq_ne_nonSq hp2)
          halpha0 hsq
        let k'' := k' ^ (s⁻¹).val
        let M'' := actN f k''
        have hM'3 : M' ^ 3 = 0 := hall3 k'
        have hM''_eq : M'' = s⁻¹ • M' + ((s⁻¹).val.choose 2 : ZMod p) • M' ^ 2 := by
          change actN f (k' ^ (s⁻¹).val) = _
          rw [actN_pow_zmod, hM'3, smul_zero, add_zero]
        have hM'2e2' : (M' ^ 2).mulVec e2' = (c3 * d) • e0 := by
          rw [sq, ← Matrix.mulVec_mulVec, hM'e2', hM'e3']
        have hM'2e3' : (M' ^ 2).mulVec e3' = 0 := by
          rw [sq, ← Matrix.mulVec_mulVec, hM'e3', Matrix.mulVec_smul, hM'e0, smul_zero]
        let gam : ZMod p := ((s⁻¹).val.choose 2 : ZMod p) * (c3 * d)
        let mu : ZMod p := s⁻¹ * (c3 * d)
        have hmu0 : mu ≠ 0 := mul_ne_zero (inv_ne_zero hs0) (mul_ne_zero hc30 hd0)
        have hM''e0 : M''.mulVec e0 = 0 := by
          rw [hM''_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, hM'e0, hM'2e0]
        have hM''e1 : M''.mulVec e1 = 0 := by
          rw [hM''_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, hM'e1, hM'2e1]
        have hM''e3' : M''.mulVec e3' = mu • e0 := by
          rw [hM''_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, hM'e3', hM'2e3', smul_smul, mu]
        have hM''e2' : M''.mulVec e2' = s⁻¹ • e3' + gam • e0 := by
          rw [hM''_eq]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, hM'e2', hM'2e2', smul_smul, gam]
        let u2 : Vec p := e2' - (gam * mu⁻¹) • e3'
        let u3 : Vec p := s⁻¹ • e3'
        let u : Fin 4 → Vec p := ![e0, e1, u2, u3]
        have hliu : LinearIndependent (ZMod p) u := by
          rw [Fintype.linearIndependent_iff]
          intro a ha
          rw [Fin.sum_univ_four] at ha
          have ha' : a 0 • e0 + a 1 • e1 + a 2 • e2' + (a 3 * s⁻¹ - a 2 * (gam * mu⁻¹)) • e3' = 0 := by
            simp only [u, u2, u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_sub, smul_smul] at ha
            rw [sub_smul]; linear_combination ha
          have h0 := (Fintype.linearIndependent_iff.mp hli_mid)
            ![a 0, a 1, a 2, a 3 * s⁻¹ - a 2 * (gam * mu⁻¹)] (by
              rw [Fin.sum_univ_four]; simpa using ha')
          have ha2 : a 2 = 0 := h0 2
          have ha3 : a 3 = 0 := by
            have h3eq : a 3 * s⁻¹ - a 2 * (gam * mu⁻¹) = 0 := h0 3
            simp only [ha2, zero_mul, sub_zero, mul_eq_zero] at h3eq
            exact h3eq.resolve_right (inv_ne_zero hs0)
          intro i; fin_cases i
          · exact h0 0
          · exact h0 1
          · exact ha2
          · exact ha3
        refine ⟨⟨.c31QAniso, by simp [active, hp3]⟩, mem_imageClass_rep_of_basis _ u hliu h k'' ?_ ?_⟩
        · intro j; change N.mulVec (u j) = _
          fin_cases j <;>
          simp [u, u2, u3, repX, E_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
            hNe0, hNe1, hNe2', hNe3']
        · apply fin4_cases
          · change M''.mulVec e0 = _; simp [u, repY, E_apply, hM''e0]
          · change M''.mulVec e1 = _; simp [u, repY, E_apply, hM''e1]
          · change M''.mulVec u2 = _
            simp only [u, u2, u3, Fin.sum_univ_four, repY, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
              Matrix.tail_cons, Matrix.mulVec_sub, Matrix.mulVec_smul, hM''e2', hM''e3', smul_smul]
            have hcancel : gam * mu⁻¹ * mu = gam := by rw [mul_assoc, inv_mul_cancel₀ hmu0, mul_one]
            simp [hcancel]
          · change M''.mulVec u3 = _
            simp only [u, u3, Fin.sum_univ_four, repY, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
              Matrix.tail_cons, Matrix.mulVec_smul, hM''e3', smul_smul, nonSqOrZero_eq hp2]
            have hcoeff : s⁻¹ * mu = -nonSq p hp2 := by
              have hcd : c3 * d = -(s ^ 2 * nonSq p hp2) := by
                have := hs; simp only [alpha] at this; linear_combination this
              calc s⁻¹ * mu = s⁻¹ * (s⁻¹ * (-(s ^ 2 * nonSq p hp2))) := by simp only [mu, hcd]
                _ = -((s⁻¹ * s) ^ 2 * nonSq p hp2) := by ring
                _ = -nonSq p hp2 := by rw [inv_mul_cancel₀ hs0]; ring
            simp [hcoeff]

/-! #### Case 3: ∀ h, (actN f h)^2 = 0 -/

lemma exists_invertible_pencil_x00 {p : ℕ} [Fact p.Prime]
    (x00 x01 x10 x11 y00 y01 y10 y11 : ZMod p) (hx00 : x00 ≠ 0)
    (hcol : ∀ c0 c1 : ZMod p, (c0 ≠ 0 ∨ c1 ≠ 0) →
      ¬(x00 * c0 + x01 * c1 = 0 ∧ x10 * c0 + x11 * c1 = 0 ∧
        y00 * c0 + y01 * c1 = 0 ∧ y10 * c0 + y11 * c1 = 0))
    (hrow : ∀ r0 r1 : ZMod p, (r0 ≠ 0 ∨ r1 ≠ 0) →
      ¬(r0 * x00 + r1 * x10 = 0 ∧ r0 * x01 + r1 * x11 = 0 ∧
        r0 * y00 + r1 * y10 = 0 ∧ r0 * y01 + r1 * y11 = 0)) :
    ∃ a b : ZMod p, (a * x00 + b * y00) * (a * x11 + b * y11) -
                    (a * x01 + b * y01) * (a * x10 + b * y10) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h10 := hall 1 0; simp only [one_mul, zero_mul, add_zero] at h10
  have h01 := hall 0 1; simp only [zero_mul, one_mul, zero_add] at h01
  have h11 := hall 1 1; simp only [one_mul] at h11
  let alpha : ZMod p := x00⁻¹ * x10
  let beta : ZMod p := x00⁻¹ * x01
  have hx10 : x10 = alpha * x00 := by
    simp only [alpha]; rw [mul_comm x00⁻¹, mul_assoc, inv_mul_cancel₀ hx00, mul_one]
  have hx01 : x01 = beta * x00 := by
    simp only [beta]; rw [mul_comm x00⁻¹, mul_assoc, inv_mul_cancel₀ hx00, mul_one]
  have hx11 : x11 = alpha * beta * x00 := by
    have : x00 * x11 = x00 * (alpha * beta * x00) := by
      calc x00 * x11 = x01 * x10 := sub_eq_zero.mp h10
        _ = (beta * x00) * (alpha * x00) := by rw [hx01, hx10]
        _ = x00 * (alpha * beta * x00) := by ring
    exact mul_left_cancel₀ hx00 this
  have hcross : x00 * (y11 - alpha * y01 - beta * y10 + alpha * beta * y00) = 0 := by
    rw [hx01, hx10, hx11] at h11 h10
    linear_combination h11 - h10 - h01
  have hy11 : y11 = alpha * y01 + beta * y10 - alpha * beta * y00 := by
    have := (mul_eq_zero.mp hcross).resolve_left hx00
    linear_combination this
  have hfact : (y01 - beta * y00) * (y10 - alpha * y00) = 0 := by
    linear_combination -h01 + y00 * hy11
  rcases mul_eq_zero.mp hfact with hcy | hry
  · have hy01 : y01 = beta * y00 := sub_eq_zero.mp hcy
    have hy11' : y11 = beta * y10 := by linear_combination hy11 + alpha * hy01
    apply hcol (-beta) 1 (Or.inr one_ne_zero)
    exact ⟨by linear_combination hx01, by linear_combination hx11 - beta * hx10,
      by linear_combination hy01, by linear_combination hy11'⟩
  · have hy10 : y10 = alpha * y00 := sub_eq_zero.mp hry
    have hy11' : y11 = alpha * y01 := by linear_combination hy11 + beta * hy10
    apply hrow (-alpha) 1 (Or.inr one_ne_zero)
    exact ⟨by linear_combination hx10, by linear_combination hx11 - alpha * hx01,
      by linear_combination hy10, by linear_combination hy11'⟩

lemma exists_invertible_pencil {p : ℕ} [Fact p.Prime]
    (x00 x01 x10 x11 y00 y01 y10 y11 : ZMod p)
    (hx_ne : x00 ≠ 0 ∨ x01 ≠ 0 ∨ x10 ≠ 0 ∨ x11 ≠ 0)
    (hcol : ∀ c0 c1 : ZMod p, (c0 ≠ 0 ∨ c1 ≠ 0) →
      ¬(x00 * c0 + x01 * c1 = 0 ∧ x10 * c0 + x11 * c1 = 0 ∧
        y00 * c0 + y01 * c1 = 0 ∧ y10 * c0 + y11 * c1 = 0))
    (hrow : ∀ r0 r1 : ZMod p, (r0 ≠ 0 ∨ r1 ≠ 0) →
      ¬(r0 * x00 + r1 * x10 = 0 ∧ r0 * x01 + r1 * x11 = 0 ∧
        r0 * y00 + r1 * y10 = 0 ∧ r0 * y01 + r1 * y11 = 0)) :
    ∃ a b : ZMod p, (a * x00 + b * y00) * (a * x11 + b * y11) -
                    (a * x01 + b * y01) * (a * x10 + b * y10) ≠ 0 := by
  rcases hx_ne with h | h | h | h
  · exact exists_invertible_pencil_x00 x00 x01 x10 x11 y00 y01 y10 y11 h hcol hrow
  · obtain ⟨a, b, hab⟩ := exists_invertible_pencil_x00 x01 x00 x11 x10 y01 y00 y11 y10 h
      (fun c0 c1 hc ⟨h1, h2, h3, h4⟩ => hcol c1 c0 hc.symm
        ⟨by linear_combination h1, by linear_combination h2,
         by linear_combination h3, by linear_combination h4⟩)
      (fun r0 r1 hr ⟨h1, h2, h3, h4⟩ => hrow r0 r1 hr ⟨h2, h1, h4, h3⟩)
    refine ⟨a, b, fun h0 => hab (by linear_combination -h0)⟩
  · obtain ⟨a, b, hab⟩ := exists_invertible_pencil_x00 x10 x11 x00 x01 y10 y11 y00 y01 h
      (fun c0 c1 hc ⟨h1, h2, h3, h4⟩ => hcol c0 c1 hc ⟨h2, h1, h4, h3⟩)
      (fun r0 r1 hr ⟨h1, h2, h3, h4⟩ => hrow r1 r0 hr.symm
        ⟨by linear_combination h1, by linear_combination h2,
         by linear_combination h3, by linear_combination h4⟩)
    refine ⟨a, b, fun h0 => hab (by linear_combination -h0)⟩
  · obtain ⟨a, b, hab⟩ := exists_invertible_pencil_x00 x11 x10 x01 x00 y11 y10 y01 y00 h
      (fun c0 c1 hc ⟨h1, h2, h3, h4⟩ => hcol c1 c0 hc.symm
        ⟨by linear_combination h2, by linear_combination h1,
         by linear_combination h4, by linear_combination h3⟩)
      (fun r0 r1 hr ⟨h1, h2, h3, h4⟩ => hrow r1 r0 hr.symm
        ⟨by linear_combination h2, by linear_combination h1,
         by linear_combination h4, by linear_combination h3⟩)
    refine ⟨a, b, fun h0 => hab (by linear_combination h0)⟩


lemma exhaust_case3_pencil_root {p : ℕ} [Fact p.Prime] (f : Action p)
    (w0 w1 v0' v1' : Vec p) (k1 : H p) (Z1 Z2 : Mat p)
    (hZ1_eq : actN f k1 = Z1)
    (hZ1w0 : Z1.mulVec w0 = 0) (hZ1w1 : Z1.mulVec w1 = 0)
    (hZ1v0' : Z1.mulVec v0' = w0) (hZ1v1' : Z1.mulVec v1' = w1)
    (hZ2w0 : Z2.mulVec w0 = 0) (hZ2w1 : Z2.mulVec w1 = 0)
    (hli_wv' : LinearIndependent (ZMod p) ![w0, w1, v0', v1'])
    (m00 m01 m10 m11 : ZMod p)
    (hm0 : Z2.mulVec v0' = m00 • w0 + m10 • w1)
    (hm1 : Z2.mulVec v1' = m01 • w0 + m11 • w1)
    (hcombo : ∀ r s : ZMod p, ∃ kh : H p, actN f kh = r • Z1 + s • Z2)
    (hcombo_inj : ∀ r s : ZMod p, r • Z1 + s • Z2 = 0 → r = 0 ∧ s = 0)
    (hbasis_from_2x2 : ∀ (p0 p1 q0 q1 : ZMod p), p0 * q1 - p1 * q0 ≠ 0 →
      LinearIndependent (ZMod p)
        ![p0 • w0 + p1 • w1, q0 • w0 + q1 • w1, p0 • v0' + p1 • v1', q0 • v0' + q1 • v1'])
    (lam : ZMod p)
    (hlam : lam ^ 2 - (m00 + m11) * lam + (m00 * m11 - m01 * m10) = 0) :
    ∃ t : ActiveClass p, f ∈ imageClass p (repAction p t) := by
  let n00 := m00 - lam
  let n01 := m01
  let n10 := m10
  let n11 := m11 - lam
  have hdet_n : n00 * n11 - n01 * n10 = 0 := by
    simp only [n00, n01, n10, n11]; linear_combination hlam
  have hn_ne : n00 ≠ 0 ∨ n01 ≠ 0 ∨ n10 ≠ 0 ∨ n11 ≠ 0 := by
    by_contra h0; push Not at h0
    have hZ0 : (-lam) • Z1 + (1 : ZMod p) • Z2 = 0 := by
      apply mat_eq_of_eq_on_li4 hli_wv'
      apply fin4_cases
      · rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        simp [hZ1w0, hZ2w0]
      · rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        simp [hZ1w1, hZ2w1]
      · rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        change (-lam) • Z1.mulVec v0' + (1 : ZMod p) • Z2.mulVec v0' = 0
        rw [hZ1v0', hm0]
        have hm00 : m00 = lam := sub_eq_zero.mp h0.1
        have hm10 : m10 = 0 := h0.2.2.1
        simp [hm00, hm10]
      · rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        change (-lam) • Z1.mulVec v1' + (1 : ZMod p) • Z2.mulVec v1' = 0
        rw [hZ1v1', hm1]
        have hm01 : m01 = 0 := h0.2.1
        have hm11 : m11 = lam := sub_eq_zero.mp h0.2.2.2
        simp [hm01, hm11]
    exact one_ne_zero (hcombo_inj (-lam) 1 hZ0).2
  let Z2' := (-lam) • Z1 + (1 : ZMod p) • Z2
  have hZ2'w0 : Z2'.mulVec w0 = 0 := by
    change ((-lam) • Z1 + (1 : ZMod p) • Z2).mulVec w0 = 0
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1w0, hZ2w0]; simp
  have hZ2'w1 : Z2'.mulVec w1 = 0 := by
    change ((-lam) • Z1 + (1 : ZMod p) • Z2).mulVec w1 = 0
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1w1, hZ2w1]; simp
  have hZ2'v0' : Z2'.mulVec v0' = n00 • w0 + n10 • w1 := by
    change ((-lam) • Z1 + (1 : ZMod p) • Z2).mulVec v0' = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1v0', hm0]
    simp only [n00, n10, one_smul, sub_smul, neg_smul]; abel
  have hZ2'v1' : Z2'.mulVec v1' = n01 • w0 + n11 • w1 := by
    change ((-lam) • Z1 + (1 : ZMod p) • Z2).mulVec v1' = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1v1', hm1]
    simp only [n01, n11, one_smul, sub_smul, neg_smul]; abel
  let tr := n00 + n11
  by_cases htr : tr = 0
  · -- Subcase A2: repeated root -> c22Unip!
    have hn11 : n11 = -n00 := eq_neg_of_add_eq_zero_right htr
    have hex_q : ∃ q0 q1 : ZMod p,
        let p0 := n00 * q0 + n01 * q1
        let p1 := n10 * q0 + n11 * q1
        p0 * q1 - p1 * q0 ≠ 0 ∧
        n00 * p0 + n01 * p1 = 0 ∧ n10 * p0 + n11 * p1 = 0 := by
      have hN2 : ∀ q0 q1 : ZMod p,
          n00 * (n00 * q0 + n01 * q1) + n01 * (n10 * q0 + n11 * q1) = 0 ∧
          n10 * (n00 * q0 + n01 * q1) + n11 * (n10 * q0 + n11 * q1) = 0 := by
        intro q0 q1
        constructor
        · linear_combination q0 * (n00 * htr - hdet_n) + q1 * n01 * htr
        · linear_combination q0 * n10 * htr + q1 * (n11 * htr - hdet_n)
      by_cases hn10 : n10 ≠ 0
      · refine ⟨1, 0, ?_, hN2 1 0⟩; simp [hn10]
      · push Not at hn10
        by_cases hn01 : n01 ≠ 0
        · refine ⟨0, 1, ?_, hN2 0 1⟩; simp [hn01]
        · push Not at hn01
          have hdet0 : n00 * n11 = 0 := by
            rw [hn10, mul_zero, sub_zero] at hdet_n; exact hdet_n
          have hn00_sq : n00 ^ 2 = 0 := by linear_combination -hdet0 + n00 * htr
          have hn00 : n00 = 0 := sq_eq_zero_iff.mp hn00_sq
          have hn11' : n11 = 0 := by rw [hn11, hn00, neg_zero]
          exfalso; exact hn_ne.elim (fun h => h hn00) (fun h => h.elim (fun h => h hn01)
            (fun h => h.elim (fun h => h hn10) (fun h => h hn11')))
    rcases hex_q with ⟨q0, q1, hdet2, hp0_eq, hp1_eq⟩
    let p0 := n00 * q0 + n01 * q1
    let p1 := n10 * q0 + n11 * q1
    let e : Fin 4 → Vec p :=
      ![p0 • w0 + p1 • w1, q0 • w0 + q1 • w1, p0 • v0' + p1 • v1', q0 • v0' + q1 • v1']
    have hli := hbasis_from_2x2 p0 p1 q0 q1 hdet2
    obtain ⟨k2', hk2'⟩ := hcombo (-lam) 1
    refine ⟨⟨.c22Unip, rfl⟩, mem_imageClass_rep_of_basis _ e hli k1 k2' ?_ ?_⟩
    · apply fin4_cases <;>
      · rw [hZ1_eq]
        simp [e, repX, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          hZ1w0, hZ1w1, hZ1v0', hZ1v1']
    · apply fin4_cases
      · rw [hk2']; change Z2'.mulVec (p0 • w0 + p1 • w1) = _
        simp [e, repY, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          hZ2'w0, hZ2'w1]
      · rw [hk2']; change Z2'.mulVec (q0 • w0 + q1 • w1) = _
        simp [e, repY, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          hZ2'w0, hZ2'w1]
      · rw [hk2']; change Z2'.mulVec (p0 • v0' + p1 • v1') = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZ2'v0', hZ2'v1']
        have hzero : (p0 * n00 + p1 * n01) • w0 + (p0 * n10 + p1 * n11) • w1 = 0 := by
          rw [mul_comm p0, mul_comm p1, hp0_eq, mul_comm p0, mul_comm p1, hp1_eq]; simp
        simp only [e, Fin.sum_univ_four, repY, E_apply, Fin.reduceEq, and_false, ↓reduceIte,
          zero_smul, add_zero, smul_add, smul_smul]
        rw [add_smul, add_smul] at hzero; rw [← hzero]; abel
      · rw [hk2']; change Z2'.mulVec (q0 • v0' + q1 • v1') = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZ2'v0', hZ2'v1']
        simp only [e, Fin.sum_univ_four, repY, E_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.reduceEq, and_self, false_and, ↓reduceIte, one_mul, zero_mul, zero_smul, add_zero,
          smul_add, smul_smul, p0, p1, add_smul, mul_comm q0, mul_comm q1]
        abel
  · -- Subcase A1: two distinct roots 0 and tr ≠ 0 -> c22Split!
    have hex_eig : ∃ p0 p1 q0 q1 : ZMod p,
        p0 * q1 - p1 * q0 ≠ 0 ∧
        n00 * p0 + n01 * p1 = 0 ∧ n10 * p0 + n11 * p1 = 0 ∧
        n00 * q0 + n01 * q1 = tr * q0 ∧ n10 * q0 + n11 * q1 = tr * q1 := by
      by_cases hn11 : n11 ≠ 0
      · refine ⟨n11, -n10, n01, n11, ?_, ?_, ?_, ?_, ?_⟩
        · have : n11 * n11 - -n10 * n01 = n11 * tr := by
            simp only [tr]; linear_combination -hdet_n
          rw [this]; exact mul_ne_zero hn11 htr
        · linear_combination hdet_n
        · ring
        · simp only [tr]; ring
        · simp only [tr]; linear_combination -hdet_n
      · push Not at hn11
        have hn00 : n00 ≠ 0 := by
          intro h0; exact htr (by simp [tr, h0, hn11])
        have hn0110 : n01 * n10 = 0 := by
          rw [hn11, mul_zero, zero_sub, neg_eq_zero] at hdet_n; exact hdet_n
        refine ⟨-n01, n00, n00, n10, ?_, ?_, ?_, ?_, ?_⟩
        · have : -n01 * n10 - n00 * n00 = -(n00 * tr) := by
            simp only [tr, hn11]; linear_combination -hn0110
          rw [this]; exact neg_ne_zero.mpr (mul_ne_zero hn00 htr)
        · ring
        · rw [hn11]; linear_combination -hn0110
        · simp only [tr, hn11]; linear_combination hn0110
        · simp only [tr, hn11]; ring
    rcases hex_eig with ⟨p0, p1, q0, q1, hdet2, hp0, hp1, hq0, hq1⟩
    let e : Fin 4 → Vec p :=
      ![p0 • w0 + p1 • w1, q0 • w0 + q1 • w1, p0 • v0' + p1 • v1', q0 • v0' + q1 • v1']
    have hli := hbasis_from_2x2 p0 p1 q0 q1 hdet2
    obtain ⟨k0', hk0'⟩ := hcombo (1 + tr⁻¹ * lam) (-tr⁻¹)
    obtain ⟨k1', hk1'⟩ := hcombo (-tr⁻¹ * lam) tr⁻¹
    have hk0'_eq : actN f k0' = Z1 - tr⁻¹ • Z2' := by
      rw [hk0']
      simp only [Z2', smul_add, smul_smul, add_smul, neg_smul, smul_neg, one_smul, sub_eq_add_neg,
        neg_add, neg_neg]
      abel
    have hk1'_eq : actN f k1' = tr⁻¹ • Z2' := by
      rw [hk1']
      simp only [Z2', smul_add, smul_smul, neg_smul, smul_neg, one_smul, neg_mul]
    have hZ2'_p : Z2'.mulVec (p0 • v0' + p1 • v1') = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZ2'v0', hZ2'v1']
      have hzero : (p0 * n00 + p1 * n01) • w0 + (p0 * n10 + p1 * n11) • w1 = 0 := by
        rw [mul_comm p0, mul_comm p1, hp0, mul_comm p0, mul_comm p1, hp1]; simp
      simp only [smul_add, smul_smul]
      rw [add_smul, add_smul] at hzero; rw [← hzero]; abel
    have hZ2'_q : Z2'.mulVec (q0 • v0' + q1 • v1') = tr • (q0 • w0 + q1 • w1) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZ2'v0', hZ2'v1']
      have htr_v : (q0 * n00 + q1 * n01) • w0 + (q0 * n10 + q1 * n11) • w1 =
          tr • (q0 • w0 + q1 • w1) := by
        rw [mul_comm q0, mul_comm q1, hq0, mul_comm q0, mul_comm q1, hq1,
          smul_add, smul_smul, smul_smul]
      simp only [smul_add, smul_smul] at htr_v ⊢
      rw [← htr_v, add_smul, add_smul]; abel
    refine ⟨⟨.c22Split, rfl⟩, mem_imageClass_rep_of_basis _ e hli k0' k1' ?_ ?_⟩
    · apply fin4_cases
      · rw [hk0'_eq]; change (Z1 - tr⁻¹ • Z2').mulVec (p0 • w0 + p1 • w1) = _
        simp [e, repX, E_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hZ1w0, hZ1w1, hZ2'w0, hZ2'w1]
      · rw [hk0'_eq]; change (Z1 - tr⁻¹ • Z2').mulVec (q0 • w0 + q1 • w1) = _
        simp [e, repX, E_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hZ1w0, hZ1w1, hZ2'w0, hZ2'w1]
      · rw [hk0'_eq]; change (Z1 - tr⁻¹ • Z2').mulVec (p0 • v0' + p1 • v1') = _
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hZ2'_p, smul_zero, sub_zero,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZ1v0', hZ1v1']
        simp [e, repX, E_apply]
      · rw [hk0'_eq]; change (Z1 - tr⁻¹ • Z2').mulVec (q0 • v0' + q1 • v1') = _
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hZ2'_q, smul_smul, inv_mul_cancel₀ htr, one_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZ1v0', hZ1v1', sub_self]
        simp [e, repX, E_apply]
    · apply fin4_cases
      · rw [hk1'_eq]; change (tr⁻¹ • Z2').mulVec (p0 • w0 + p1 • w1) = _
        simp [e, repY, E_apply, Matrix.smul_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_smul, hZ2'w0, hZ2'w1]
      · rw [hk1'_eq]; change (tr⁻¹ • Z2').mulVec (q0 • w0 + q1 • w1) = _
        simp [e, repY, E_apply, Matrix.smul_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_smul, hZ2'w0, hZ2'w1]
      · rw [hk1'_eq]; change (tr⁻¹ • Z2').mulVec (p0 • v0' + p1 • v1') = _
        rw [Matrix.smul_mulVec, hZ2'_p, smul_zero]
        simp [e, repY, E_apply]
      · rw [hk1'_eq]; change (tr⁻¹ • Z2').mulVec (q0 • v0' + q1 • v1') = _
        rw [Matrix.smul_mulVec, hZ2'_q, smul_smul, inv_mul_cancel₀ htr, one_smul]
        simp [e, repY, E_apply]

lemma exhaust_case3_pencil_irred {p : ℕ} [Fact p.Prime] (f : Action p)
    (w0 w1 v0' v1' : Vec p) (k1 k2 : H p) (Z1 Z2 : Mat p)
    (hZ1_eq : actN f k1 = Z1) (hZ2_eq : actN f k2 = Z2)
    (hZ1w0 : Z1.mulVec w0 = 0) (hZ1w1 : Z1.mulVec w1 = 0)
    (hZ1v0' : Z1.mulVec v0' = w0) (hZ1v1' : Z1.mulVec v1' = w1)
    (hZ2w0 : Z2.mulVec w0 = 0) (hZ2w1 : Z2.mulVec w1 = 0)
    (m00 m01 m10 m11 : ZMod p)
    (hm0 : Z2.mulVec v0' = m00 • w0 + m10 • w1)
    (hm1 : Z2.mulVec v1' = m01 • w0 + m11 • w1)
    (hcombo : ∀ r s : ZMod p, ∃ kh : H p, actN f kh = r • Z1 + s • Z2)
    (hbasis_from_2x2 : ∀ (p0 p1 q0 q1 : ZMod p), p0 * q1 - p1 * q0 ≠ 0 →
      LinearIndependent (ZMod p)
        ![p0 • w0 + p1 • w1, q0 • w0 + q1 • w1, p0 • v0' + p1 • v1', q0 • v0' + q1 • v1'])
    (hroot : ∀ lam : ZMod p, lam ^ 2 - (m00 + m11) * lam + (m00 * m11 - m01 * m10) ≠ 0) :
    ∃ t : ActiveClass p, f ∈ imageClass p (repAction p t) := by
  by_cases hp2 : p = 2
  · -- p = 2: unique irreducible quadratic T^2 + T + 1!
    have hdet_m : m00 * m11 - m01 * m10 = 1 := by
      have h0 := hroot 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, zero_add] at h0
      subst hp2
      exact zmod2_ne_zero_eq_one _ h0
    have htr_m : m00 + m11 = 1 := by
      have h1 := hroot 1
      rw [hdet_m] at h1
      subst hp2
      exact zmod2_tr_eq_one _ h1
    have hm10_ne : m10 ≠ 0 := by
      intro h0
      have := hroot m00
      have h1 : m00 ^ 2 - (m00 + m11) * m00 + (m00 * m11 - m01 * m10) = 0 := by
        rw [h0]; ring
      exact this h1
    have hdet2 : (1 : ZMod p) * m10 - 0 * m00 ≠ 0 := by simpa using hm10_ne
    let e : Fin 4 → Vec p :=
      ![(1 : ZMod p) • w0 + (0 : ZMod p) • w1, m00 • w0 + m10 • w1,
        (1 : ZMod p) • v0' + (0 : ZMod p) • v1', m00 • v0' + m10 • v1']
    have hli := hbasis_from_2x2 1 0 m00 m10 hdet2
    refine ⟨⟨.c22Irred, rfl⟩, mem_imageClass_rep_of_basis _ e hli k1 k2 ?_ ?_⟩
    · apply fin4_cases <;>
      · rw [hZ1_eq]
        simp [e, repX, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          hZ1w0, hZ1w1, hZ1v0', hZ1v1']
    · apply fin4_cases
      · rw [hZ2_eq]; simp [e, repY, hp2, E_apply, hZ2w0]
      · rw [hZ2_eq]; simp [e, repY, hp2, E_apply, Matrix.mulVec_add,
          Matrix.mulVec_smul, hZ2w0, hZ2w1]
      · rw [hZ2_eq]; simp [e, repY, hp2, E_apply, hm0]
      · rw [hZ2_eq]; change Z2.mulVec (m00 • v0' + m10 • v1') = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hm0, hm1]
        have hc0 : m00 * m00 + m10 * m01 = 1 + m00 := by
          have h20 : (2 : ZMod p) = 0 := by subst hp2; exact zmod2_two_eq_zero
          linear_combination m00 * htr_m - hdet_m - h20
        have hc1 : m00 * m10 + m10 * m11 = m10 := by
          linear_combination m10 * htr_m
        simp only [e, Fin.sum_univ_four, repY, hp2, ↓reduceIte, E_apply, Matrix.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and,
          ↓reduceIte, zero_add, add_zero, one_smul, zero_smul, one_mul, zero_mul, smul_add, smul_smul]
        calc (m00 * m00) • w0 + (m00 * m10) • w1 + ((m10 * m01) • w0 + (m10 * m11) • w1)
            = (m00 * m00 + m10 * m01) • w0 + (m00 * m10 + m10 * m11) • w1 := by
              rw [add_smul, add_smul]; abel
          _ = (1 + m00) • w0 + m10 • w1 := by rw [hc0, hc1]
          _ = w0 + (m00 • w0 + m10 • w1) := by rw [add_smul, one_smul]; abel
  · -- p ≥ 3: complete the square!
    let halfTr : ZMod p := (m00 + m11) * (2 : ZMod p)⁻¹
    have h2half : 2 * halfTr = m00 + m11 := by
      simp only [halfTr]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ (two_ne_zero_zmod hp2), mul_one]
    let n00 := m00 - halfTr
    let n01 := m01
    let n10 := m10
    let n11 := m11 - halfTr
    have htr0 : n00 + n11 = 0 := by
      simp only [n00, n11]; linear_combination -h2half
    let delta : ZMod p := -(n00 * n11 - n01 * n10)
    have hdelta_ns : ∀ x : ZMod p, x ^ 2 ≠ delta := by
      intro x hx
      apply hroot (x + halfTr)
      have : (x + halfTr) ^ 2 - (m00 + m11) * (x + halfTr) + (m00 * m11 - m01 * m10) =
          x ^ 2 - delta := by
        have hsum : halfTr * m00 + halfTr * m11 = 2 * halfTr ^ 2 := by
          rw [← mul_add, ← h2half]; ring
        simp only [delta, n00, n01, n10, n11]
        calc (x + halfTr) ^ 2 - (m00 + m11) * (x + halfTr) + (m00 * m11 - m01 * m10)
            = (x + halfTr) ^ 2 - (2 * halfTr) * (x + halfTr) + (m00 * m11 - m01 * m10) := by
              rw [h2half]
          _ = x ^ 2 - (2 * halfTr ^ 2) + halfTr ^ 2 + m00 * m11 - m01 * m10 := by ring
          _ = x ^ 2 - (halfTr * m00 + halfTr * m11) + halfTr ^ 2 + m00 * m11 - m01 * m10 := by
              rw [hsum]
          _ = x ^ 2 - -((m00 - halfTr) * (m11 - halfTr) - m01 * m10) := by ring
      rw [this, hx, sub_self]
    have hdelta0 : delta ≠ 0 := by
      intro h0; exact hdelta_ns 0 (by simp [h0])
    obtain ⟨c, hc0, hc_eq⟩ := nonsquare_ratio_is_square hp2 (nonSq_ne_zero hp2)
      (sq_ne_nonSq hp2) hdelta0 hdelta_ns
    let s00 := c⁻¹ * n00
    let s01 := c⁻¹ * n01
    let s10 := c⁻¹ * n10
    let s11 := c⁻¹ * n11
    have hs_tr : s00 + s11 = 0 := by simp only [s00, s11, ← mul_add, htr0, mul_zero]
    have hs_det : -(s00 * s11 - s01 * s10) = nonSq p hp2 := by
      have h1 : -(s00 * s11 - s01 * s10) = (c⁻¹) ^ 2 * delta := by
        simp only [s00, s01, s10, s11, delta]; ring
      rw [h1, ← hc_eq]
      calc (c⁻¹) ^ 2 * (c ^ 2 * nonSq p hp2) = (c⁻¹ * c) ^ 2 * nonSq p hp2 := by ring
        _ = nonSq p hp2 := by rw [inv_mul_cancel₀ hc0]; ring
    have hs10_ne : s10 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at hs_det
      have : s00 ^ 2 = nonSq p hp2 := by linear_combination hs_det + s00 * hs_tr
      exact sq_ne_nonSq hp2 s00 this
    obtain ⟨k2'', hk2''⟩ := hcombo (-c⁻¹ * halfTr) c⁻¹
    have hk2''_w0 : (actN f k2'').mulVec w0 = 0 := by
      rw [hk2'', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1w0, hZ2w0]; simp
    have hk2''_w1 : (actN f k2'').mulVec w1 = 0 := by
      rw [hk2'', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1w1, hZ2w1]; simp
    have hk2''_v0' : (actN f k2'').mulVec v0' = s00 • w0 + s10 • w1 := by
      rw [hk2'', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1v0', hm0]
      simp only [smul_add, smul_smul, s00, s10, n00, n10, mul_sub, sub_smul, neg_mul, neg_smul]
      abel
    have hk2''_v1' : (actN f k2'').mulVec v1' = s01 • w0 + s11 • w1 := by
      rw [hk2'', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hZ1v1', hm1]
      simp only [smul_add, smul_smul, s01, s11, n01, n11, mul_sub, sub_smul, neg_mul, neg_smul]
      abel
    have hdet2 : (1 : ZMod p) * s10 - 0 * s00 ≠ 0 := by simpa using hs10_ne
    let e : Fin 4 → Vec p :=
      ![(1 : ZMod p) • w0 + (0 : ZMod p) • w1, s00 • w0 + s10 • w1,
        (1 : ZMod p) • v0' + (0 : ZMod p) • v1', s00 • v0' + s10 • v1']
    have hli := hbasis_from_2x2 1 0 s00 s10 hdet2
    refine ⟨⟨.c22Irred, rfl⟩, mem_imageClass_rep_of_basis _ e hli k1 k2'' ?_ ?_⟩
    · apply fin4_cases <;>
      · rw [hZ1_eq]
        simp [e, repX, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          hZ1w0, hZ1w1, hZ1v0', hZ1v1']
    · apply fin4_cases
      · simp [e, repY, hp2, E_apply, hk2''_w0]
      · simp [e, repY, hp2, E_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          hk2''_w0, hk2''_w1]
      · simp [e, repY, hp2, E_apply, hk2''_v0']
      · change (actN f k2'').mulVec (s00 • v0' + s10 • v1') = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hk2''_v0', hk2''_v1']
        have hc0_eq : s00 * s00 + s10 * s01 = nonSq p hp2 := by
          linear_combination hs_det + s00 * hs_tr
        have hc1_eq : s00 * s10 + s10 * s11 = 0 := by
          linear_combination s10 * hs_tr
        simp only [e, Fin.sum_univ_four, repY, hp2, ↓reduceIte, E_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul,
          add_zero, nonSqOrZero_eq hp2, smul_add, smul_smul, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_mul]
        calc (s00 * s00) • w0 + (s00 * s10) • w1 + ((s10 * s01) • w0 + (s10 * s11) • w1)
            = (s00 * s00 + s10 * s01) • w0 + (s00 * s10 + s10 * s11) • w1 := by
              rw [add_smul, add_smul]; abel
          _ = nonSq p hp2 • w0 := by rw [hc0_eq, hc1_eq, zero_smul, add_zero]

lemma exhaust_case3 {p : ℕ} [hp : Fact p.Prime] (f : Action p)
    (hall2 : ∀ h : H p, (actN f h) ^ 2 = 0) :
    ∃ t : ActiveClass p, f ∈ imageClass p (repAction p t) := by
  let X := actN f (h0 p)
  let Y := actN f (h1 p)
  have hX2 : X ^ 2 = 0 := hall2 (h0 p)
  have hY2 : Y ^ 2 = 0 := hall2 (h1 p)
  have hXY : X * Y = Y * X := actN_comm f (h0 p) (h1 p)
  by_cases hprod : X * Y ≠ 0
  · -- Subcase 3a: X * Y ≠ 0 -> c31QSplit!
    have hv_ex : ∃ v : Vec p, (X * Y).mulVec v ≠ 0 := by
      by_contra hall; push Not at hall; apply hprod
      ext i j; have := congrFun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    rcases hv_ex with ⟨v, hv⟩
    let u0 := (X * Y).mulVec v
    let u1 := X.mulVec v
    let u2 := Y.mulVec v
    let u3 := v
    have hXu0 : X.mulVec u0 = 0 := by
      change X.mulVec ((X * Y).mulVec v) = 0
      rw [Matrix.mulVec_mulVec, ← mul_assoc, ← sq, hX2, zero_mul, Matrix.zero_mulVec]
    have hYu0 : Y.mulVec u0 = 0 := by
      change Y.mulVec ((X * Y).mulVec v) = 0
      rw [Matrix.mulVec_mulVec, hXY, ← mul_assoc, ← sq, hY2, zero_mul, Matrix.zero_mulVec]
    have hXu1 : X.mulVec u1 = 0 := by
      change X.mulVec (X.mulVec v) = 0
      rw [Matrix.mulVec_mulVec, ← sq, hX2, Matrix.zero_mulVec]
    have hYu2 : Y.mulVec u2 = 0 := by
      change Y.mulVec (Y.mulVec v) = 0
      rw [Matrix.mulVec_mulVec, ← sq, hY2, Matrix.zero_mulVec]
    have hXu2 : X.mulVec u2 = u0 := by
      change X.mulVec (Y.mulVec v) = (X * Y).mulVec v
      rw [Matrix.mulVec_mulVec]
    have hYu1 : Y.mulVec u1 = u0 := by
      change Y.mulVec (X.mulVec v) = (X * Y).mulVec v
      rw [Matrix.mulVec_mulVec, hXY]
    let u : Fin 4 → Vec p := ![u0, u1, u2, u3]
    have hliu : LinearIndependent (ZMod p) u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_four] at hc
      have hc3 : c 3 = 0 := by
        have hXu3 : X.mulVec u3 = u1 := rfl
        have h1 := congrArg Y.mulVec (congrArg X.mulVec hc)
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
          hXu0, hXu1, hXu2, hXu3, hYu0, hYu1, smul_zero, zero_add, add_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_right hv
      rw [hc3, zero_smul, add_zero] at hc
      have hc2 : c 2 = 0 := by
        have h1 := congrArg X.mulVec hc
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
          hXu0, hXu1, hXu2, smul_zero, zero_add] at h1
        exact (smul_eq_zero.mp h1).resolve_right hv
      rw [hc2, zero_smul, add_zero] at hc
      have hc1 : c 1 = 0 := by
        have h1 := congrArg Y.mulVec hc
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
          hYu0, hYu1, smul_zero, zero_add] at h1
        exact (smul_eq_zero.mp h1).resolve_right hv
      rw [hc1, zero_smul, add_zero] at hc
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hv
      intro i; fin_cases i <;> assumption
    refine ⟨⟨.c31QSplit, rfl⟩, mem_imageClass_rep_of_basis _ u hliu (h0 p) (h1 p) ?_ ?_⟩
    · intro j; change X.mulVec (u j) = _
      fin_cases j <;> (simp [u, repX, E_apply, hXu0, hXu1, hXu2]; try rfl)
    · intro j; change Y.mulVec (u j) = _
      fin_cases j <;> (simp [u, repY, E_apply, hYu0, hYu1, hYu2]; try rfl)
  · -- Subcase 3b: X * Y = 0!
    push Not at hprod
    have hYX : Y * X = 0 := by rw [← hXY, hprod]
    have hN_lin : ∀ a b : ZMod p, actN f (Multiplicative.ofAdd ![a, b]) = a • X + b • Y := by
      intro a b
      have hfac : Multiplicative.ofAdd ![a, b] = (h0 p) ^ a.val * (h1 p) ^ b.val := by
        have := H_eq_pow_mul_pow (Multiplicative.ofAdd ![a, b])
        simpa using this
      rw [hfac, actN_mul, actN_pow_zmod, actN_pow_zmod]
      have hX3 : X ^ 3 = 0 := pow_eq_zero_of_le hX2 (by decide)
      have hY3 : Y ^ 3 = 0 := pow_eq_zero_of_le hY2 (by decide)
      change (a • X + (a.val.choose 2 : ZMod p) • X ^ 2 + (a.val.choose 3 : ZMod p) • X ^ 3) +
        (b • Y + (b.val.choose 2 : ZMod p) • Y ^ 2 + (b.val.choose 3 : ZMod p) • Y ^ 3) +
        (a • X + (a.val.choose 2 : ZMod p) • X ^ 2 + (a.val.choose 3 : ZMod p) • X ^ 3) *
        (b • Y + (b.val.choose 2 : ZMod p) • Y ^ 2 + (b.val.choose 3 : ZMod p) • Y ^ 3) = _
      simp only [hX2, hY2, hX3, hY3, smul_zero, add_zero, smul_mul_assoc, mul_smul_comm, hprod]
    have hlin_inj : ∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      rw [← hN_lin a b, actN_eq_zero_iff] at hab
      have h0a := congrFun (congrArg Multiplicative.toAdd hab) 0
      have h1a := congrFun (congrArg Multiplicative.toAdd hab) 1
      exact ⟨by simpa using h0a, by simpa using h1a⟩
    let W : Submodule (ZMod p) (Vec p) :=
      LinearMap.range (Matrix.toLin' X) ⊔ LinearMap.range (Matrix.toLin' Y)
    let K : Submodule (ZMod p) (Vec p) :=
      LinearMap.ker (Matrix.toLin' X) ⊓ LinearMap.ker (Matrix.toLin' Y)
    have hK_X : ∀ u ∈ K, X.mulVec u = 0 := fun u hu => hu.1
    have hK_Y : ∀ u ∈ K, Y.mulVec u = 0 := fun u hu => hu.2
    have hW_le_K : W ≤ K := by
      rw [sup_le_iff]
      constructor
      · rintro _ ⟨v, rfl⟩
        exact ⟨by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← sq, hX2],
               by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hYX]⟩
      · rintro _ ⟨v, rfl⟩
        exact ⟨by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hprod],
               by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← sq, hY2]⟩
    have hXne : X ≠ 0 := by intro h0; exact one_ne_zero (hlin_inj 1 0 (by simp [h0])).1
    have hWne : W ≠ ⊥ := by
      intro hbot
      apply hXne
      ext i j
      have hmem : X.mulVec (Pi.single j 1) ∈ W :=
        Submodule.mem_sup_left ⟨Pi.single j 1, rfl⟩
      rw [hbot] at hmem
      have := congrFun hmem i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hKne : K ≠ ⊤ := by
      intro htop
      apply hXne
      ext i j
      have hmem : Pi.single j 1 ∈ K := by rw [htop]; trivial
      have := congrFun hmem.1 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hfW_pos : 1 ≤ Module.finrank (ZMod p) W := by
      by_contra h0
      have h0' : Module.finrank (ZMod p) W = 0 := by omega
      exact hWne (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot, h0'])).symm
    have hfK_le3 : Module.finrank (ZMod p) K ≤ 3 := by
      have : Module.finrank (ZMod p) K < Module.finrank (ZMod p) (Fin 4 → ZMod p) :=
        Submodule.finrank_lt hKne
      have hfv : Module.finrank (ZMod p) (Fin 4 → ZMod p) = 4 := by simp
      omega
    have hfWK : Module.finrank (ZMod p) W ≤ Module.finrank (ZMod p) K := Submodule.finrank_mono hW_le_K
    by_cases hfW1 : Module.finrank (ZMod p) W = 1
    · -- Subcase 3b.1: dim W = 1 -> c211Row!
      have hfK_ge2 : 2 ≤ Module.finrank (ZMod p) K := by
        have hXrk : Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' X)) ≤ 1 :=
          (Submodule.finrank_mono le_sup_left).trans hfW1.le
        have hYrk : Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' Y)) ≤ 1 :=
          (Submodule.finrank_mono le_sup_right).trans hfW1.le
        have hXker : 3 ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' X)) := by
          have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' X)
          have hfv : Module.finrank (ZMod p) (Fin 4 → ZMod p) = 4 := by simp
          omega
        have hYker : 3 ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' Y)) := by
          have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Y)
          have hfv : Module.finrank (ZMod p) (Fin 4 → ZMod p) = 4 := by simp
          omega
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.ker (Matrix.toLin' X)) (LinearMap.ker (Matrix.toLin' Y))
        have hsup_le4 : Module.finrank (ZMod p)
            ↥(LinearMap.ker (Matrix.toLin' X) ⊔ LinearMap.ker (Matrix.toLin' Y)) ≤ 4 := by
          calc _ ≤ Module.finrank (ZMod p) (Vec p) := Submodule.finrank_le _
            _ = 4 := by simp [Vec]
        change 2 ≤ Module.finrank (ZMod p)
          ↥(LinearMap.ker (Matrix.toLin' X) ⊓ LinearMap.ker (Matrix.toLin' Y))
        omega
      -- Get nonzero w0 ∈ W
      have hbotW : Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) (Vec p)) < Module.finrank (ZMod p) W := by
        rw [finrank_bot, hfW1]; decide
      rcases exists_not_mem_of_finrank_lt hbotW with ⟨e0, he0W, he0n⟩
      have he0ne : e0 ≠ 0 := by simpa using he0n
      have hW_eq : Submodule.span (ZMod p) {e0} = W := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le, Set.singleton_subset_iff]; exact he0W
        · rw [finrank_span_singleton he0ne, hfW1]
      have hcoordW : ∀ v ∈ W, ∃ c : ZMod p, v = c • e0 := by
        intro v hv
        rw [← hW_eq, Submodule.mem_span_singleton] at hv
        rcases hv with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
      -- Rule out dim K = 3
      have hfK2 : Module.finrank (ZMod p) K = 2 := by
        by_contra hne2
        have hfK3 : Module.finrank (ZMod p) K = 3 := by omega
        have htop4 : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec p)) = 4 := by
          rw [finrank_top]; simp [Vec]
        rcases exists_not_mem_of_finrank_lt (by omega :
            Module.finrank (ZMod p) K < Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec p))) with
          ⟨v, _, hvnK⟩
        obtain ⟨α, hα⟩ := hcoordW (X.mulVec v) (Submodule.mem_sup_left ⟨v, rfl⟩)
        obtain ⟨β, hβ⟩ := hcoordW (Y.mulVec v) (Submodule.mem_sup_right ⟨v, rfl⟩)
        have hv_span : K ⊔ Submodule.span (ZMod p) {v} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hlt : K < K ⊔ Submodule.span (ZMod p) {v} := by
            refine lt_of_le_of_ne le_sup_left fun heq => hvnK ?_
            rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
          have hgt := Submodule.finrank_lt_finrank_of_lt hlt
          have hle := Submodule.finrank_le (K ⊔ Submodule.span (ZMod p) {v})
          have hfv : Module.finrank (ZMod p) (Vec p) = 4 := by simp [Vec]
          omega
        by_cases hα0 : α = 0
        · have hX0 : X = 0 := by
            ext i j
            have hj : Pi.single j (1 : ZMod p) ∈ K ⊔ Submodule.span (ZMod p) {v} := by
              rw [hv_span]; trivial
            rcases Submodule.mem_sup.mp hj with ⟨u, huK, w, hw, huw⟩
            rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
            have hXv : X.mulVec (Pi.single j 1) = 0 := by
              rw [← huw, Matrix.mulVec_add, Matrix.mulVec_smul, hK_X u huK, hα, hα0, zero_smul,
                smul_zero, add_zero]
            have := congrFun hXv i
            simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
          exact hXne hX0
        · have hZ0 : (-β) • X + α • Y = 0 := by
            ext i j
            have hj : Pi.single j (1 : ZMod p) ∈ K ⊔ Submodule.span (ZMod p) {v} := by
              rw [hv_span]; trivial
            rcases Submodule.mem_sup.mp hj with ⟨u, huK, w, hw, huw⟩
            rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
            have hZv : ((-β) • X + α • Y).mulVec (Pi.single j 1) = 0 := by
              rw [← huw, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
                Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                hK_X u huK, hK_Y u huK, hα, hβ]
              simp only [zero_add, smul_smul]; rw [← add_smul]
              have : -β * (c * α) + α * (c * β) = 0 := by ring
              rw [this, zero_smul]
            have := congrFun hZv i
            simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
          exact hα0 (hlin_inj (-β) α hZ0).2
      -- Now dim K = 2, e0 ∈ W ≤ K. Pick e3 ∈ K \ span{e0}, extend to basis ![e0, e3, e1, e2]!
      rcases exists_not_mem_of_finrank_lt (by rw [finrank_span_singleton he0ne, hfK2]; decide :
          Module.finrank (ZMod p) (Submodule.span (ZMod p) {e0}) < Module.finrank (ZMod p) K) with
        ⟨e3, he3K, he3not⟩
      have hli03 : ∀ a b : ZMod p, a • e0 + b • e3 = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        by_cases hb : b = 0
        · subst hb; simp only [zero_smul, add_zero, smul_eq_zero] at hab
          exact ⟨hab.resolve_right he0ne, rfl⟩
        · exfalso; apply he3not
          have : e3 = (-b⁻¹ * a) • e0 := by
            have h1 : b • e3 = -(a • e0) := eq_neg_of_add_eq_zero_right hab
            calc e3 = b⁻¹ • (b • e3) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
              _ = b⁻¹ • (-(a • e0)) := by rw [h1]
              _ = (-b⁻¹ * a) • e0 := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))
      obtain ⟨e1, e2, hli_raw⟩ := exists_extend_basis2 hfK2 (hW_le_K he0W) he3K hli03
      let e : Fin 4 → Vec p := ![e0, e1, e2, e3]
      have hli : LinearIndependent (ZMod p) e := by
        rw [Fintype.linearIndependent_iff]
        intro c hc; rw [Fin.sum_univ_four] at hc
        have h0 := (Fintype.linearIndependent_iff.mp hli_raw) ![c 0, c 3, c 1, c 2] (by
          rw [Fin.sum_univ_four]
          simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc ⊢
          linear_combination hc)
        intro i; fin_cases i
        · exact h0 0
        · exact h0 2
        · exact h0 3
        · exact h0 1
      obtain ⟨x1, hx1⟩ := hcoordW (X.mulVec e1) (Submodule.mem_sup_left ⟨e1, rfl⟩)
      obtain ⟨x2, hx2⟩ := hcoordW (X.mulVec e2) (Submodule.mem_sup_left ⟨e2, rfl⟩)
      obtain ⟨y1, hy1⟩ := hcoordW (Y.mulVec e1) (Submodule.mem_sup_right ⟨e1, rfl⟩)
      obtain ⟨y2, hy2⟩ := hcoordW (Y.mulVec e2) (Submodule.mem_sup_right ⟨e2, rfl⟩)
      have hdet : x1 * y2 - x2 * y1 ≠ 0 := by
        intro h0
        have hEx : ∃ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧ a * x1 + b * y1 = 0 ∧ a * x2 + b * y2 = 0 := by
          by_cases hy : y1 = 0 ∧ y2 = 0
          · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hy.1], by simp [hy.2]⟩
          · by_cases hy10 : y1 ≠ 0
            · exact ⟨y1, -x1, Or.inl hy10, by ring, by linear_combination -h0⟩
            · push Not at hy10
              have hy20 : y2 ≠ 0 := fun h => hy ⟨hy10, h⟩
              exact ⟨y2, -x2, Or.inl hy20, by linear_combination h0, by ring⟩
        rcases hEx with ⟨a, b, hab, h1, h2⟩
        have hZ0 : a • X + b • Y = 0 := by
          apply mat_eq_of_eq_on_li4 hli
          intro j; rw [Matrix.zero_mulVec]; fin_cases j
          · simp [e, Matrix.add_mulVec, Matrix.smul_mulVec, hK_X _ (hW_le_K he0W), hK_Y _ (hW_le_K he0W)]
          · simp [e, Matrix.add_mulVec, Matrix.smul_mulVec, hx1, hy1, smul_smul, ← add_smul, h1]
          · simp [e, Matrix.add_mulVec, Matrix.smul_mulVec, hx2, hy2, smul_smul, ← add_smul, h2]
          · simp [e, Matrix.add_mulVec, Matrix.smul_mulVec, hK_X _ he3K, hK_Y _ he3K]
        obtain ⟨ha, hb⟩ := hlin_inj a b hZ0
        exact hab.elim (fun h => h ha) (fun h => h hb)
      let Δ := x1 * y2 - x2 * y1
      let k0 := Multiplicative.ofAdd ![y2 * Δ⁻¹, -x2 * Δ⁻¹]
      let k1 := Multiplicative.ofAdd ![-y1 * Δ⁻¹, x1 * Δ⁻¹]
      refine ⟨⟨.c211Row, rfl⟩, mem_imageClass_rep_of_basis _ e hli k0 k1 ?_ ?_⟩
      · apply fin4_cases
        · rw [hN_lin]; simp [e, repX, E_apply, Matrix.add_mulVec,
            Matrix.smul_mulVec, Matrix.neg_mulVec, hK_X _ (hW_le_K he0W), hK_Y _ (hW_le_K he0W)]
        · rw [hN_lin]; simp only [e, Fin.sum_univ_four, repX, E_apply]
          change ((y2 * Δ⁻¹) • X + (-x2 * Δ⁻¹) • Y).mulVec e1 = _
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hx1, hy1, smul_smul, ← add_smul]
          have h1 : y2 * Δ⁻¹ * x1 + -x2 * Δ⁻¹ * y1 = 1 := by
            have : y2 * Δ⁻¹ * x1 + -x2 * Δ⁻¹ * y1 = Δ * Δ⁻¹ := by simp only [Δ]; ring
            rw [this, mul_inv_cancel₀ hdet]
          rw [h1, one_smul]; simp
        · rw [hN_lin]; simp only [e, Fin.sum_univ_four, repX, E_apply]
          change ((y2 * Δ⁻¹) • X + (-x2 * Δ⁻¹) • Y).mulVec e2 = _
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hx2, hy2, smul_smul, ← add_smul]
          have h2 : y2 * Δ⁻¹ * x2 + -x2 * Δ⁻¹ * y2 = 0 := by ring
          rw [h2, zero_smul]; simp
        · rw [hN_lin]; simp [e, repX, E_apply, Matrix.add_mulVec,
            Matrix.smul_mulVec, Matrix.neg_mulVec, hK_X _ he3K, hK_Y _ he3K]
      · apply fin4_cases
        · rw [hN_lin]; simp [e, repY, E_apply, Matrix.add_mulVec,
            Matrix.smul_mulVec, Matrix.neg_mulVec, hK_X _ (hW_le_K he0W), hK_Y _ (hW_le_K he0W)]
        · rw [hN_lin]; simp only [e, Fin.sum_univ_four, repY, E_apply]
          change ((-y1 * Δ⁻¹) • X + (x1 * Δ⁻¹) • Y).mulVec e1 = _
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hx1, hy1, smul_smul, ← add_smul]
          have h1 : -y1 * Δ⁻¹ * x1 + x1 * Δ⁻¹ * y1 = 0 := by ring
          rw [h1, zero_smul]; simp
        · rw [hN_lin]; simp only [e, Fin.sum_univ_four, repY, E_apply]
          change ((-y1 * Δ⁻¹) • X + (x1 * Δ⁻¹) • Y).mulVec e2 = _
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hx2, hy2, smul_smul, ← add_smul]
          have h2 : -y1 * Δ⁻¹ * x2 + x1 * Δ⁻¹ * y2 = 1 := by
            have : -y1 * Δ⁻¹ * x2 + x1 * Δ⁻¹ * y2 = Δ * Δ⁻¹ := by simp only [Δ]; ring
            rw [this, mul_inv_cancel₀ hdet]
          rw [h2, one_smul]; simp
        · rw [hN_lin]; simp [e, repY, E_apply, Matrix.add_mulVec,
            Matrix.smul_mulVec, Matrix.neg_mulVec, hK_X _ he3K, hK_Y _ he3K]
    · -- Now 2 ≤ dim W ≤ dim K ≤ 3!
      by_cases hfK3 : Module.finrank (ZMod p) K = 3
      · -- Subcase 3b.2: dim K = 3 -> c211Col!
        have htop4 : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec p)) = 4 := by
          rw [finrank_top]; simp [Vec]
        rcases exists_not_mem_of_finrank_lt (by omega :
            Module.finrank (ZMod p) K < Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec p))) with
          ⟨e1, _, he1nK⟩
        have hspan_top : K ⊔ Submodule.span (ZMod p) {e1} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hlt : K < K ⊔ Submodule.span (ZMod p) {e1} :=
            lt_of_le_of_ne le_sup_left fun heq => he1nK
              (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton e1)))
          have hgt := Submodule.finrank_lt_finrank_of_lt hlt
          have hle := Submodule.finrank_le (K ⊔ Submodule.span (ZMod p) {e1})
          have hfv : Module.finrank (ZMod p) (Vec p) = 4 := by simp [Vec]
          omega
        let e0 := X.mulVec e1
        let e2 := Y.mulVec e1
        have hli02 : ∀ a b : ZMod p, a • e0 + b • e2 = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          apply hlin_inj a b
          ext i j
          have hj : Pi.single j (1 : ZMod p) ∈ K ⊔ Submodule.span (ZMod p) {e1} := by
            rw [hspan_top]; trivial
          rcases Submodule.mem_sup.mp hj with ⟨u, huK, w, hw, huw⟩
          rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
          have hZv : (a • X + b • Y).mulVec (Pi.single j 1) = 0 := by
            rw [← huw, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
              Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hK_X u huK, hK_Y u huK, zero_add, zero_add, smul_comm a c, smul_comm b c, ← smul_add]
            change c • (a • e0 + b • e2) = 0
            rw [hab, smul_zero]
          have := congrFun hZv i
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
        have hli02_vec : LinearIndependent (ZMod p) ![e0, e2] := by
          rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
          obtain ⟨h0, h1⟩ := hli02 (c 0) (c 1) hc; intro i; fin_cases i <;> assumption
        have hsp2_lt : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range ![e0, e2])) <
            Module.finrank (ZMod p) K := by
          rw [finrank_span_eq_card hli02_vec, Fintype.card_fin, hfK3]; decide
        rcases exists_not_mem_of_finrank_lt hsp2_lt with ⟨e3, he3K, he3n⟩
        have he0K : e0 ∈ K := hW_le_K (Submodule.mem_sup_left ⟨e1, rfl⟩)
        have he2K : e2 ∈ K := hW_le_K (Submodule.mem_sup_right ⟨e1, rfl⟩)
        let e : Fin 4 → Vec p := ![e0, e1, e2, e3]
        have hli : LinearIndependent (ZMod p) e := by
          rw [Fintype.linearIndependent_iff]
          intro c hc; rw [Fin.sum_univ_four] at hc
          simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc
          have hc1 : c 1 = 0 := by
            by_contra hne
            apply he1nK
            have he1eq : e1 = (-(c 1)⁻¹) • (c 0 • e0 + c 2 • e2 + c 3 • e3) := by
              have h1 : c 1 • e1 = -(c 0 • e0 + c 2 • e2 + c 3 • e3) := by
                apply eq_of_sub_eq_zero; rw [sub_neg_eq_add, ← hc]; abel
              calc e1 = (c 1)⁻¹ • (c 1 • e1) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                _ = (c 1)⁻¹ • (-(c 0 • e0 + c 2 • e2 + c 3 • e3)) := by rw [h1]
                _ = (-(c 1)⁻¹) • (c 0 • e0 + c 2 • e2 + c 3 • e3) := by rw [smul_neg, neg_smul]
            rw [he1eq]
            exact K.smul_mem _ (K.add_mem (K.add_mem (K.smul_mem _ he0K) (K.smul_mem _ he2K))
              (K.smul_mem _ he3K))
          rw [hc1, zero_smul, add_zero] at hc
          have hc3 : c 3 = 0 := by
            by_contra hne
            apply he3n
            have he3eq : e3 = (-(c 3)⁻¹) • (c 0 • e0 + c 2 • e2) := by
              have h1 : c 3 • e3 = -(c 0 • e0 + c 2 • e2) := by
                apply eq_of_sub_eq_zero; rw [sub_neg_eq_add, ← hc]; abel
              calc e3 = (c 3)⁻¹ • (c 3 • e3) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                _ = (c 3)⁻¹ • (-(c 0 • e0 + c 2 • e2)) := by rw [h1]
                _ = (-(c 3)⁻¹) • (c 0 • e0 + c 2 • e2) := by rw [smul_neg, neg_smul]
            rw [he3eq]
            refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
            · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
            · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
          rw [hc3, zero_smul, add_zero] at hc
          obtain ⟨hc0, hc2⟩ := hli02 (c 0) (c 2) hc
          intro i; fin_cases i <;> assumption
        refine ⟨⟨.c211Col, rfl⟩, mem_imageClass_rep_of_basis _ e hli (h0 p) (h1 p) ?_ ?_⟩
        · intro j; change X.mulVec (e j) = _
          fin_cases j <;> (simp [e, repX, E_apply, hK_X _ he0K, hK_X _ he2K, hK_X _ he3K]; try rfl)
        · intro j; change Y.mulVec (e j) = _
          fin_cases j <;> (simp [e, repY, E_apply, hK_Y _ he0K, hK_Y _ he2K, hK_Y _ he3K]; try rfl)
      · -- Subcase 3b.3: dim W = 2 ∧ dim K = 2 -> W = K!
        have hfW2 : Module.finrank (ZMod p) W = 2 := by omega
        have hfK2 : Module.finrank (ZMod p) K = 2 := by omega
        have hWK : W = K := Submodule.eq_of_le_of_finrank_eq hW_le_K (by omega)
        obtain ⟨w0, w1, hw0W, hw1W, hliw, hspanW⟩ := exists_basis_of_finrank2 hfW2
        have hw0K : w0 ∈ K := hW_le_K hw0W
        have hw1K : w1 ∈ K := hW_le_K hw1W
        obtain ⟨v0, v1, hli_wv⟩ := exists_extend_basis2 hfK2 hw0K hw1K hliw
        obtain ⟨x00, x10, hx0⟩ := hspanW (X.mulVec v0) (Submodule.mem_sup_left ⟨v0, rfl⟩)
        obtain ⟨x01, x11, hx1⟩ := hspanW (X.mulVec v1) (Submodule.mem_sup_left ⟨v1, rfl⟩)
        obtain ⟨y00, y10, hy0⟩ := hspanW (Y.mulVec v0) (Submodule.mem_sup_right ⟨v0, rfl⟩)
        obtain ⟨y01, y11, hy1⟩ := hspanW (Y.mulVec v1) (Submodule.mem_sup_right ⟨v1, rfl⟩)
        have hx_ne : x00 ≠ 0 ∨ x01 ≠ 0 ∨ x10 ≠ 0 ∨ x11 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hXne
          apply mat_eq_of_eq_on_li4 hli_wv
          intro j; rw [Matrix.zero_mulVec]; fin_cases j
          · exact hK_X _ hw0K
          · exact hK_X _ hw1K
          · simp [hx0, hall.1, hall.2.2.1]
          · simp [hx1, hall.2.1, hall.2.2.2]
        have hcol : ∀ c0 c1 : ZMod p, (c0 ≠ 0 ∨ c1 ≠ 0) →
            ¬(x00 * c0 + x01 * c1 = 0 ∧ x10 * c0 + x11 * c1 = 0 ∧
              y00 * c0 + y01 * c1 = 0 ∧ y10 * c0 + y11 * c1 = 0) := by
          rintro c0 c1 hc ⟨h1, h2, h3, h4⟩
          have hmemK : c0 • v0 + c1 • v1 ∈ K := by
            refine ⟨?_, ?_⟩
            · change X.mulVec (c0 • v0 + c1 • v1) = 0
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hx0, hx1, smul_add, smul_smul]
              have : (c0 * x00 + c1 * x01) • w0 + (c0 * x10 + c1 * x11) • w1 = 0 := by
                rw [mul_comm c0, mul_comm c1, h1, mul_comm c0, mul_comm c1, h2]; simp
              rw [add_smul, add_smul] at this; rw [← this]; abel
            · change Y.mulVec (c0 • v0 + c1 • v1) = 0
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hy0, hy1, smul_add, smul_smul]
              have : (c0 * y00 + c1 * y01) • w0 + (c0 * y10 + c1 * y11) • w1 = 0 := by
                rw [mul_comm c0, mul_comm c1, h3, mul_comm c0, mul_comm c1, h4]; simp
              rw [add_smul, add_smul] at this; rw [← this]; abel
          rw [← hWK] at hmemK
          obtain ⟨a0, a1, ha⟩ := hspanW _ hmemK
          have h0 := (Fintype.linearIndependent_iff.mp hli_wv) ![-a0, -a1, c0, c1] (by
            rw [Fin.sum_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_smul]
            have hsum : -(a0 • w0) + -(a1 • w1) + c0 • v0 + c1 • v1 =
                (c0 • v0 + c1 • v1) - (a0 • w0 + a1 • w1) := by abel
            rw [hsum, ha, sub_self])
          exact hc.elim (fun h => h (h0 2)) (fun h => h (h0 3))
        have hrow : ∀ r0 r1 : ZMod p, (r0 ≠ 0 ∨ r1 ≠ 0) →
            ¬(r0 * x00 + r1 * x10 = 0 ∧ r0 * x01 + r1 * x11 = 0 ∧
              r0 * y00 + r1 * y10 = 0 ∧ r0 * y01 + r1 * y11 = 0) := by
          rintro r0 r1 hr ⟨h1, h2, h3, h4⟩
          -- Then every vector in W has r0 * coeff0 + r1 * coeff1 = 0!
          -- Specifically W ≤ span{u} where u = (-r1) • w0 + r0 • w1!
          let u : Vec p := (-r1) • w0 + r0 • w1
          have hW_le : W ≤ Submodule.span (ZMod p) {u} := by
            have hmem_u : ∀ a b : ZMod p, r0 * a + r1 * b = 0 →
                a • w0 + b • w1 ∈ Submodule.span (ZMod p) {u} := by
              intro a b hab
              rcases hr with hr0 | hr1
              · have : a • w0 + b • w1 = (b * r0⁻¹) • u := by
                  have ha : a = -r1 * (b * r0⁻¹) := by
                    have : r0 * a = -r1 * b := by linear_combination hab
                    calc a = r0⁻¹ * (r0 * a) := by rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
                      _ = r0⁻¹ * (-r1 * b) := by rw [this]
                      _ = -r1 * (b * r0⁻¹) := by ring
                  simp only [u, smul_add, smul_smul, ha]; congr 1
                  · ring_nf
                  · rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
                rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
              · have : a • w0 + b • w1 = (-a * r1⁻¹) • u := by
                  have hb : b = -r0 * (a * r1⁻¹) := by
                    have : r1 * b = -r0 * a := by linear_combination hab
                    calc b = r1⁻¹ * (r1 * b) := by rw [← mul_assoc, inv_mul_cancel₀ hr1, one_mul]
                      _ = r1⁻¹ * (-r0 * a) := by rw [this]
                      _ = -r0 * (a * r1⁻¹) := by ring
                  simp only [u, smul_add, smul_smul, hb]; congr 1
                  · have hcalc : (-a * r1⁻¹) * -r1 = a * (r1⁻¹ * r1) := by ring
                    rw [hcalc, inv_mul_cancel₀ hr1, mul_one]
                  · ring_nf
                rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
            rw [sup_le_iff]
            constructor
            · rintro _ ⟨v, rfl⟩
              obtain ⟨c, rfl⟩ := exists_coords_of_li4 hli_wv v
              change X.mulVec (∑ i : Fin 4, c i • ![w0, w1, v0, v1] i) ∈ _
              rw [Fin.sum_univ_four]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add,
                Matrix.mulVec_smul, hK_X _ hw0K, hK_X _ hw1K, smul_zero, zero_add, hx0, hx1]
              exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_u _ _ h1))
                (Submodule.smul_mem _ _ (hmem_u _ _ h2))
            · rintro _ ⟨v, rfl⟩
              obtain ⟨c, rfl⟩ := exists_coords_of_li4 hli_wv v
              change Y.mulVec (∑ i : Fin 4, c i • ![w0, w1, v0, v1] i) ∈ _
              rw [Fin.sum_univ_four]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add,
                Matrix.mulVec_smul, hK_Y _ hw0K, hK_Y _ hw1K, smul_zero, zero_add, hy0, hy1]
              exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_u _ _ h3))
                (Submodule.smul_mem _ _ (hmem_u _ _ h4))
          have hle1 : Module.finrank (ZMod p) W ≤ 1 := by
            calc Module.finrank (ZMod p) W
                ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) {u}) := Submodule.finrank_mono hW_le
              _ ≤ 1 := by
                by_cases hu0 : u = 0
                · rw [hu0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
                · rw [finrank_span_singleton hu0]
          omega
        obtain ⟨a1, b1, hdet1⟩ := exists_invertible_pencil x00 x01 x10 x11 y00 y01 y10 y11
          hx_ne hcol hrow
        let k1 := Multiplicative.ofAdd ![a1, b1]
        -- Pick linearly independent k2 = ofAdd ![a2, b2]
        have hab1_ne : a1 ≠ 0 ∨ b1 ≠ 0 := by
          by_contra h0; push Not at h0; simp [h0.1, h0.2] at hdet1
        let a2 : ZMod p := if a1 = 0 then 1 else 0
        let b2 : ZMod p := if a1 = 0 then 0 else 1
        have hdet_ab : a1 * b2 - a2 * b1 ≠ 0 := by
          by_cases ha1 : a1 = 0
          · have hb1 : b1 ≠ 0 := hab1_ne.resolve_left (not_not.mpr ha1)
            simp [a2, b2, ha1, hb1]
          · simp [a2, b2, ha1]
        let Z1 := actN f k1
        let Z2 := actN f (Multiplicative.ofAdd ![a2, b2])
        -- Note Z1 has invertible 2×2 matrix P = [[p00, p01], [p10, p11]] on (v0, v1) -> (w0, w1)
        let p00 := a1 * x00 + b1 * y00
        let p01 := a1 * x01 + b1 * y01
        let p10 := a1 * x10 + b1 * y10
        let p11 := a1 * x11 + b1 * y11
        let Δ1 := p00 * p11 - p01 * p10
        have hΔ1 : Δ1 ≠ 0 := hdet1
        -- Replace (v0, v1) by (v0', v1') so that Z1 v0' = w0 and Z1 v1' = w1!
        let v0' : Vec p := (p11 * Δ1⁻¹) • v0 + (-p10 * Δ1⁻¹) • v1
        let v1' : Vec p := (-p01 * Δ1⁻¹) • v0 + (p00 * Δ1⁻¹) • v1
        have hZ1v0 : Z1.mulVec v0 = p00 • w0 + p10 • w1 := by
          simp only [Z1, k1, hN_lin, Matrix.add_mulVec, Matrix.smul_mulVec, hx0, hy0, smul_add,
            smul_smul, p00, p10, add_smul]; abel
        have hZ1v1 : Z1.mulVec v1 = p01 • w0 + p11 • w1 := by
          simp only [Z1, k1, hN_lin, Matrix.add_mulVec, Matrix.smul_mulVec, hx1, hy1, smul_add,
            smul_smul, p01, p11, add_smul]; abel
        have hZ1v0' : Z1.mulVec v0' = w0 := by
          simp only [v0', Matrix.mulVec_add, Matrix.mulVec_smul, hZ1v0, hZ1v1, smul_add, smul_smul]
          have c0 : p11 * Δ1⁻¹ * p00 + -p10 * Δ1⁻¹ * p01 = 1 := by
            have : p11 * Δ1⁻¹ * p00 + -p10 * Δ1⁻¹ * p01 = Δ1 * Δ1⁻¹ := by simp only [Δ1]; ring
            rw [this, mul_inv_cancel₀ hΔ1]
          have c1 : p11 * Δ1⁻¹ * p10 + -p10 * Δ1⁻¹ * p11 = 0 := by ring
          calc (p11 * Δ1⁻¹ * p00) • w0 + (p11 * Δ1⁻¹ * p10) • w1 +
                ((-p10 * Δ1⁻¹ * p01) • w0 + (-p10 * Δ1⁻¹ * p11) • w1)
              = (p11 * Δ1⁻¹ * p00 + -p10 * Δ1⁻¹ * p01) • w0 +
                (p11 * Δ1⁻¹ * p10 + -p10 * Δ1⁻¹ * p11) • w1 := by rw [add_smul, add_smul]; abel
            _ = w0 := by rw [c0, c1, one_smul, zero_smul, add_zero]
        have hZ1v1' : Z1.mulVec v1' = w1 := by
          simp only [v1', Matrix.mulVec_add, Matrix.mulVec_smul, hZ1v0, hZ1v1, smul_add, smul_smul]
          have c0 : -p01 * Δ1⁻¹ * p00 + p00 * Δ1⁻¹ * p01 = 0 := by ring
          have c1 : -p01 * Δ1⁻¹ * p10 + p00 * Δ1⁻¹ * p11 = 1 := by
            have : -p01 * Δ1⁻¹ * p10 + p00 * Δ1⁻¹ * p11 = Δ1 * Δ1⁻¹ := by simp only [Δ1]; ring
            rw [this, mul_inv_cancel₀ hΔ1]
          calc (-p01 * Δ1⁻¹ * p00) • w0 + (-p01 * Δ1⁻¹ * p10) • w1 +
                ((p00 * Δ1⁻¹ * p01) • w0 + (p00 * Δ1⁻¹ * p11) • w1)
              = (-p01 * Δ1⁻¹ * p00 + p00 * Δ1⁻¹ * p01) • w0 +
                (-p01 * Δ1⁻¹ * p10 + p00 * Δ1⁻¹ * p11) • w1 := by rw [add_smul, add_smul]; abel
            _ = w1 := by rw [c0, c1, zero_smul, one_smul, zero_add]
        have hZ1w0 : Z1.mulVec w0 = 0 := by
          simp [Z1, k1, hN_lin, Matrix.add_mulVec, Matrix.smul_mulVec, hK_X _ hw0K, hK_Y _ hw0K]
        have hZ1w1 : Z1.mulVec w1 = 0 := by
          simp [Z1, k1, hN_lin, Matrix.add_mulVec, Matrix.smul_mulVec, hK_X _ hw1K, hK_Y _ hw1K]
        have hZ2w0 : Z2.mulVec w0 = 0 := by
          simp [Z2, hN_lin, Matrix.add_mulVec, Matrix.smul_mulVec, hK_X _ hw0K, hK_Y _ hw0K]
        have hZ2w1 : Z2.mulVec w1 = 0 := by
          simp [Z2, hN_lin, Matrix.add_mulVec, Matrix.smul_mulVec, hK_X _ hw1K, hK_Y _ hw1K]
        have hli_wv' : LinearIndependent (ZMod p) ![w0, w1, v0', v1'] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc; rw [Fin.sum_univ_four] at hc
          have hZ1hc := congrArg Z1.mulVec hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
            hZ1w0, hZ1w1, hZ1v0', hZ1v1', smul_zero, zero_add] at hZ1hc
          obtain ⟨hc2, hc3⟩ := hliw (c 2) (c 3) hZ1hc
          rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hc
          obtain ⟨hc0, hc1⟩ := hliw (c 0) (c 1) hc
          intro i; fin_cases i <;> assumption
        -- Express Z2 on (v0', v1') in terms of (w0, w1)
        have hZ2_in_W : ∀ v : Vec p, Z2.mulVec v ∈ W := by
          intro v
          change (actN f (Multiplicative.ofAdd ![a2, b2])).mulVec v ∈ W
          rw [hN_lin, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
          exact W.add_mem (W.smul_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩))
            (W.smul_mem _ (Submodule.mem_sup_right ⟨v, rfl⟩))
        obtain ⟨m00, m10, hm0⟩ := hspanW (Z2.mulVec v0') (hZ2_in_W v0')
        obtain ⟨m01, m11, hm1⟩ := hspanW (Z2.mulVec v1') (hZ2_in_W v1')
        have hcombo : ∀ r s : ZMod p, ∃ kh : H p, actN f kh = r • Z1 + s • Z2 := by
          intro r s
          refine ⟨Multiplicative.ofAdd ![r * a1 + s * a2, r * b1 + s * b2], ?_⟩
          change actN f (Multiplicative.ofAdd ![r * a1 + s * a2, r * b1 + s * b2]) =
            r • actN f (Multiplicative.ofAdd ![a1, b1]) + s • actN f (Multiplicative.ofAdd ![a2, b2])
          rw [hN_lin, hN_lin, hN_lin]
          simp only [smul_add, smul_smul, add_smul]; abel
        have hcombo_inj : ∀ r s : ZMod p, r • Z1 + s • Z2 = 0 → r = 0 ∧ s = 0 := by
          intro r s hrs
          have hlin : (r * a1 + s * a2) • X + (r * b1 + s * b2) • Y = 0 := by
            simp only [Z1, Z2, k1, hN_lin, smul_add, smul_smul] at hrs
            rw [add_smul, add_smul, ← hrs]; abel
          obtain ⟨h1, h2⟩ := hlin_inj _ _ hlin
          have hr : (a1 * b2 - a2 * b1) * r = 0 := by linear_combination b2 * h1 - a2 * h2
          have hs : (a1 * b2 - a2 * b1) * s = 0 := by linear_combination -b1 * h1 + a1 * h2
          exact ⟨(mul_eq_zero.mp hr).resolve_left hdet_ab, (mul_eq_zero.mp hs).resolve_left hdet_ab⟩
        have hbasis_from_2x2 : ∀ (p0 p1 q0 q1 : ZMod p), p0 * q1 - p1 * q0 ≠ 0 →
            LinearIndependent (ZMod p)
              ![p0 • w0 + p1 • w1, q0 • w0 + q1 • w1, p0 • v0' + p1 • v1', q0 • v0' + q1 • v1'] := by
          intro p0 p1 q0 q1 hdet2
          rw [Fintype.linearIndependent_iff]
          intro c hc; rw [Fin.sum_univ_four] at hc
          have h0 := (Fintype.linearIndependent_iff.mp hli_wv')
            ![c 0 * p0 + c 1 * q0, c 0 * p1 + c 1 * q1, c 2 * p0 + c 3 * q0, c 2 * p1 + c 3 * q1] (by
              rw [Fin.sum_univ_four]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_add, smul_smul] at hc ⊢
              rw [add_smul, add_smul, add_smul, add_smul, ← hc]; abel)
          have h00 : c 0 * p0 + c 1 * q0 = 0 := h0 0
          have h01 : c 0 * p1 + c 1 * q1 = 0 := h0 1
          have h02 : c 2 * p0 + c 3 * q0 = 0 := h0 2
          have h03 : c 2 * p1 + c 3 * q1 = 0 := h0 3
          have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination q1 * h00 - q0 * h01 :
            (p0 * q1 - p1 * q0) * c 0 = 0)).resolve_left hdet2
          have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination -p1 * h00 + p0 * h01 :
            (p0 * q1 - p1 * q0) * c 1 = 0)).resolve_left hdet2
          have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination q1 * h02 - q0 * h03 :
            (p0 * q1 - p1 * q0) * c 2 = 0)).resolve_left hdet2
          have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination -p1 * h02 + p0 * h03 :
            (p0 * q1 - p1 * q0) * c 3 = 0)).resolve_left hdet2
          intro i; fin_cases i <;> assumption
        by_cases hroot : ∃ lam : ZMod p, lam ^ 2 - (m00 + m11) * lam + (m00 * m11 - m01 * m10) = 0
        · rcases hroot with ⟨lam, hlam⟩
          exact exhaust_case3_pencil_root f w0 w1 v0' v1' k1 Z1 Z2 rfl
            hZ1w0 hZ1w1 hZ1v0' hZ1v1' hZ2w0 hZ2w1 hli_wv' m00 m01 m10 m11 hm0 hm1
            hcombo hcombo_inj hbasis_from_2x2 lam hlam
        · push Not at hroot
          exact exhaust_case3_pencil_irred f w0 w1 v0' v1' k1 (Multiplicative.ofAdd ![a2, b2]) Z1 Z2
            rfl rfl hZ1w0 hZ1w1 hZ1v0' hZ1v1' hZ2w0 hZ2w1 m00 m01 m10 m11 hm0 hm1
            hcombo hbasis_from_2x2 hroot

lemma exhaust_all {p : ℕ} [Fact p.Prime] (f : Action p) :
    ∃ t : ActiveClass p, f ∈ imageClass p (repAction p t) := by
  by_cases h3 : ∃ h : H p, (actN f h) ^ 3 ≠ 0
  · rcases h3 with ⟨h, hh⟩
    exact exhaust_case1 f h hh
  · push Not at h3
    by_cases h2 : ∃ h : H p, (actN f h) ^ 2 ≠ 0
    · rcases h2 with ⟨h, hh⟩
      exact exhaust_case2 f h3 h hh
    · push Not at h2
      exact exhaust_case3 f h2


lemma main_proof :
    ∀ p : ℕ, p.Prime →
      let count : ℕ := if p = 2 then 6 else if p = 3 then 10 else 12
      Nat.card (Set.range (abstractClass p)) = count ∧
      Nat.card (Set.range (imageClass p)) = count := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [← card_activeClass hp]
  exact card_classes_eq (repAction p) exhaust_all rep_abstract_inj

end MO375835

theorem OMA.solution : type_of% @OMA.S_mo_375835.main := MO375835.main_proof

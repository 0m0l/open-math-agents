import OMAStatements.S_mo_369835
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_369835

variable {n : ℕ} {c : ZMod n → Bool}

theorem kup_ge (i : ZMod n) : n ≤ kupischLen c i := by
  unfold kupischLen; split_ifs <;> omega

theorem kup_le (i : ZMod n) : kupischLen c i ≤ n + 1 := by
  unfold kupischLen; split_ifs <;> omega

theorem sm_some (q r p : NecklacePath c) :
    semigroupMul (some q) (some r) = some p ↔
      p.1 = q.1 ∧ r.1 = q.1 + (q.2.val : ZMod n) ∧ p.2.val = q.2.val + r.2.val := by
  obtain ⟨i, d₁⟩ := q
  obtain ⟨j, d₂⟩ := r
  obtain ⟨k, d⟩ := p
  simp only [semigroupMul]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro e
      cases e
      exact ⟨rfl, h.1, rfl⟩
    · rintro ⟨rfl, -, e⟩
      congr 1
      exact Fin.ext e.symm
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨rfl, h1, h2⟩
    exact h ⟨h1, h2 ▸ d.2⟩

theorem sm_assoc (x y z : NecklaceSemigroup c) :
    semigroupMul (semigroupMul x y) z = semigroupMul x (semigroupMul y z) := by
  rcases x with _ | ⟨i, d₁⟩
  · rfl
  rcases y with _ | ⟨j, d₂⟩
  · rfl
  rcases z with _ | ⟨k, d₃⟩
  · simp only [semigroupMul]; split_ifs <;> rfl
  have key : ∀ (a b : ℕ), j = i + (d₁.val : ZMod n) → d₁.val + (a + b) < kupischLen c i →
      a + b < kupischLen c j := by
    intro a b hj hlt
    rcases Nat.eq_zero_or_pos d₁.val with h0 | h0
    · rw [h0, Nat.cast_zero, add_zero] at hj; subst hj; omega
    · have := kup_ge (c := c) j; have := kup_le (c := c) i; omega
  simp only [semigroupMul]
  by_cases h1 : j = i + (d₁.val : ZMod n) ∧ d₁.val + d₂.val < kupischLen c i
  · rw [dif_pos h1]
    simp only
    by_cases h2 : k = i + ((d₁.val + d₂.val : ℕ) : ZMod n) ∧
        d₁.val + d₂.val + d₃.val < kupischLen c i
    · rw [dif_pos h2]
      have h3 : k = j + (d₂.val : ZMod n) ∧ d₂.val + d₃.val < kupischLen c j := by
        refine ⟨?_, key _ _ h1.1 (by omega)⟩
        rw [h2.1, Nat.cast_add, ← add_assoc, ← h1.1]
      rw [dif_pos h3]
      simp only
      rw [dif_pos ⟨h1.1, by omega⟩]
      simp only [Option.some.injEq]
      congr 1
      exact Fin.ext (by simp [Nat.add_assoc])
    · rw [dif_neg h2]
      by_cases h3 : k = j + (d₂.val : ZMod n) ∧ d₂.val + d₃.val < kupischLen c j
      · rw [dif_pos h3]
        simp only
        rw [dif_neg]
        rintro ⟨-, h4⟩
        apply h2
        refine ⟨?_, by omega⟩
        rw [h3.1, Nat.cast_add, ← add_assoc, ← h1.1]
      · rw [dif_neg h3]
  · rw [dif_neg h1]
    by_cases h3 : k = j + (d₂.val : ZMod n) ∧ d₂.val + d₃.val < kupischLen c j
    · rw [dif_pos h3]
      simp only
      rw [dif_neg (fun h4 => h1 ⟨h4.1, by have := h4.2; omega⟩)]
    · rw [dif_neg h3]

theorem card_eq [NeZero n] :
    Fintype.card (NecklaceSemigroup c) =
      1 + n * n + (Finset.univ.filter fun i : ZMod n => c i = true).card := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have : ∀ i : ZMod n, kupischLen c i = n + (if c i = true then 1 else 0) := by
    intro i; unfold kupischLen; split_ifs <;> simp_all
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  ring


section Alg
universe u
variable {K : Type u} [Field K] [NeZero n]

theorem sumqL (o : NecklaceSemigroup c) (r p : NecklacePath c) (v : K) :
    (∑ q : NecklacePath c, if semigroupMul (some q) (some r) = some p then
      (if o = some q then v else 0) else 0) =
      if semigroupMul o (some r) = some p then v else 0 := by
  rcases o with _ | q0
  · simp [semigroupMul]
  · simp only [Option.some.injEq]
    rw [Finset.sum_eq_single q0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

theorem sumqR (o : NecklaceSemigroup c) (q p : NecklacePath c) (v : K) :
    (∑ r : NecklacePath c, if semigroupMul (some q) (some r) = some p then
      (if o = some r then v else 0) else 0) =
      if semigroupMul (some q) o = some p then v else 0 := by
  rcases o with _ | r0
  · simp only [reduceCtorEq, if_false, ite_self, Finset.sum_const_zero]
    simp [semigroupMul]
  · simp only [Option.some.injEq]
    rw [Finset.sum_eq_single r0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

theorem ite_sum_zero {ι : Type*} (s : Finset ι) (P : Prop) [Decidable P] (f : ι → K) :
    (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if P then f i else 0 := by
  split_ifs <;> simp

theorem algMul_assoc (x y z : NecklaceAlg K c) :
    algMul (algMul x y) z = algMul x (algMul y z) := by
  funext p
  have L : algMul (algMul x y) z p = ∑ r : NecklacePath c, ∑ a : NecklacePath c,
      ∑ b : NecklacePath c, if semigroupMul (semigroupMul (some a) (some b)) (some r) = some p
        then x a * y b * z r else 0 := by
    simp only [algMul, Finset.sum_mul, ite_mul, zero_mul, ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact sumqL _ r p _
  have R : algMul x (algMul y z) p = ∑ q : NecklacePath c, ∑ a : NecklacePath c,
      ∑ b : NecklacePath c, if semigroupMul (some q) (semigroupMul (some a) (some b)) = some p
        then x q * (y a * z b) else 0 := by
    simp only [algMul, Finset.mul_sum, mul_ite, mul_zero, ite_sum_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact sumqR _ q p _
  rw [L, R, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sm_assoc, mul_assoc]


theorem algMul_add_left (x x' y : NecklaceAlg K c) :
    algMul (x + x') y = algMul x y + algMul x' y := by
  funext p; simp only [algMul, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem algMul_add_right (x y y' : NecklaceAlg K c) :
    algMul x (y + y') = algMul x y + algMul x y' := by
  funext p; simp only [algMul, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem algMul_smul_left (a : K) (x y : NecklaceAlg K c) :
    algMul (a • x) y = a • algMul x y := by
  funext p; simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [mul_assoc]

theorem algMul_smul_right (a : K) (x y : NecklaceAlg K c) :
    algMul x (a • y) = a • algMul x y := by
  funext p; simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [mul_left_comm]

theorem algMul_zero_left (y : NecklaceAlg K c) : algMul 0 y = 0 := by
  funext p; simp [algMul]

theorem algMul_zero_right (x : NecklaceAlg K c) : algMul x 0 = 0 := by
  funext p; simp [algMul]

theorem algMul_bL (a : NecklacePath c) (y : NecklaceAlg K c) (p : NecklacePath c) :
    algMul (basisElem a) y p =
      ∑ r : NecklacePath c, if semigroupMul (some a) (some r) = some p then y r else 0 := by
  simp only [algMul, basisElem, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
  · intro b _ hb; simp [hb]
  · simp

theorem algMul_bR (x : NecklaceAlg K c) (b : NecklacePath c) (p : NecklacePath c) :
    algMul x (basisElem b) p =
      ∑ q : NecklacePath c, if semigroupMul (some q) (some b) = some p then x q else 0 := by
  simp only [algMul, basisElem, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro r _ hr; simp [hr]
  · simp

def e0 (i : ZMod n) : NecklacePath c :=
  ⟨i, ⟨0, by have := kup_ge (c := c) i; have := NeZero.pos n; omega⟩⟩

theorem idem_eq (i : ZMod n) : (idem i : NecklaceAlg K c) = basisElem (e0 i) := rfl

theorem sm_e0_left (i : ZMod n) (r p : NecklacePath c) :
    semigroupMul (some (e0 i)) (some r) = some p ↔ i = p.1 ∧ r = p := by
  rw [sm_some]
  obtain ⟨j, d⟩ := r
  obtain ⟨k, d'⟩ := p
  simp only [e0, Nat.cast_zero, add_zero, zero_add]
  constructor
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨rfl, by congr 1; exact Fin.ext h.symm⟩
  · rintro ⟨rfl, h⟩
    cases h
    exact ⟨rfl, rfl, rfl⟩

theorem sm_e0_right (j : ZMod n) (q p : NecklacePath c) :
    semigroupMul (some q) (some (e0 j)) = some p ↔ j = q.1 + (q.2.val : ZMod n) ∧ q = p := by
  rw [sm_some]
  obtain ⟨i, d⟩ := q
  obtain ⟨k, d'⟩ := p
  simp only [e0, add_zero]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨h1, by congr 1; exact Fin.ext h2.symm⟩
  · rintro ⟨h1, h⟩
    cases h
    exact ⟨rfl, h1, rfl⟩

theorem idem_mul_apply (i : ZMod n) (y : NecklaceAlg K c) (p : NecklacePath c) :
    algMul (idem i) y p = if i = p.1 then y p else 0 := by
  rw [idem_eq, algMul_bL]
  simp only [sm_e0_left]
  by_cases h : i = p.1
  · rw [Finset.sum_eq_single p]
    · simp [h]
    · intro b _ hb; simp [hb]
    · simp
  · simp [h]

theorem mul_idem_apply (j : ZMod n) (x : NecklaceAlg K c) (p : NecklacePath c) :
    algMul x (idem j) p = if j = p.1 + (p.2.val : ZMod n) then x p else 0 := by
  rw [idem_eq, algMul_bR]
  simp only [sm_e0_right]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb; simp [hb]
  · simp

def oneA : NecklaceAlg K c := ∑ i : ZMod n, idem i

theorem one_mul' (y : NecklaceAlg K c) : algMul oneA y = y := by
  funext p
  have : ∀ (s : Finset (ZMod n)), algMul (∑ i ∈ s, idem i) y p =
      ∑ i ∈ s, algMul (idem (K := K) (c := c) i) y p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [algMul_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, algMul_add_left, Pi.add_apply, ih]
  rw [oneA, this]
  simp only [idem_mul_apply]
  simp

theorem mul_one' (x : NecklaceAlg K c) : algMul x oneA = x := by
  funext p
  have : ∀ (s : Finset (ZMod n)), algMul x (∑ i ∈ s, idem i) p =
      ∑ i ∈ s, algMul x (idem (K := K) (c := c) i) p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [algMul_zero_right]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, algMul_add_right, Pi.add_apply, ih]
  rw [oneA, this]
  simp only [mul_idem_apply]
  simp

def AlgA (K : Type u) [Field K] {n : ℕ} (c : ZMod n → Bool) : Type u := NecklaceAlg K c

instance instACG : AddCommGroup (AlgA K c) :=
  inferInstanceAs (AddCommGroup (NecklacePath c → K))

instance instMod : Module K (AlgA K c) :=
  inferInstanceAs (Module K (NecklacePath c → K))

instance instRing : Ring (AlgA K c) :=
  { instACG with
    mul := fun x y => algMul (K := K) (c := c) x y
    one := (oneA : NecklaceAlg K c)
    mul_assoc := fun x y z => algMul_assoc (K := K) (c := c) x y z
    one_mul := fun y => one_mul' (K := K) (c := c) y
    mul_one := fun x => mul_one' (K := K) (c := c) x
    left_distrib := fun x y z => algMul_add_right (K := K) (c := c) x y z
    right_distrib := fun x y z => algMul_add_left (K := K) (c := c) x y z
    zero_mul := fun y => algMul_zero_left (K := K) (c := c) y
    mul_zero := fun x => algMul_zero_right (K := K) (c := c) x }

instance instAlg : Algebra K (AlgA K c) :=
  Algebra.ofModule (fun r x y => algMul_smul_left (K := K) (c := c) r x y)
    (fun r x y => algMul_smul_right (K := K) (c := c) r x y)

def eA : AlgA K c ≃ₗ[K] NecklaceAlg K c := LinearEquiv.refl K (NecklaceAlg K c)

theorem eA_mul (x y : AlgA K c) : eA (x * y) = algMul (eA x) (eA y) := rfl

theorem eA_one : eA (1 : AlgA K c) = ∑ i : ZMod n, idem i := rfl


theorem idem_idem (i j : ZMod n) :
    algMul (idem (K := K) (c := c) i) (idem j) = if i = j then idem i else 0 := by
  funext p
  rw [idem_mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    split_ifs with h
    · rfl
    · simp only [idem_eq, basisElem]
      rw [if_neg]
      rintro rfl
      exact h rfl
  · rw [if_neg hij, Pi.zero_apply]
    split_ifs with h
    · simp only [idem_eq, basisElem]
      rw [if_neg]
      rintro rfl
      exact hij h
    · rfl

theorem idem_left_iff (i : ZMod n) (x : NecklaceAlg K c) :
    algMul (idem i) x = x ↔ ∀ p : NecklacePath c, p.1 ≠ i → x p = 0 := by
  constructor
  · intro h p hp
    rw [← h, idem_mul_apply, if_neg (Ne.symm hp)]
  · intro h
    funext p
    rw [idem_mul_apply]
    split_ifs with h1
    · rfl
    · exact (h p (Ne.symm h1)).symm


theorem path_ext {p q : NecklacePath c} (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  simp only at h1 h2
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

theorem algMul_sub_left (x x' y : NecklaceAlg K c) :
    algMul (x - x') y = algMul x y - algMul x' y := by
  funext p; simp only [algMul, Pi.sub_apply, sub_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem exists_bw (h1 : ∃ i, c i = true) (h2 : ∃ i, c i = false) :
    ∃ i, c i = true ∧ c (i + 1) = false := by
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := h1
  obtain ⟨i1, hi1⟩ := h2
  have hall : ∀ k : ℕ, c (i0 + k) = true := by
    intro k
    induction k with
    | zero => simpa using hi0
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have := hne _ ih
      revert this
      cases c (i0 + ↑k + 1) <;> simp
  have := hall (i1 - i0).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
  rw [this] at hi1
  exact Bool.noConfusion hi1

theorem frob_mono (hn : 2 ≤ n) (f : NecklaceAlg K c →ₗ[K] K) (hf : IsFrobeniusFunctional f) :
    (∀ i : ZMod n, c i = false) ∨ (∀ i : ZMod n, c i = true) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i1, hi1⟩, ⟨i0, hi0⟩⟩ := hcon
  obtain ⟨i, hi, hi'⟩ := exists_bw ⟨i1, by simpa using hi1⟩ ⟨i0, by simpa using hi0⟩
  have kp : kupischLen c i = n + 1 := by simp [kupischLen, hi]
  have kq : kupischLen c (i + 1) = n := by simp [kupischLen, hi']
  let p : NecklacePath c := ⟨i, ⟨n, by omega⟩⟩
  let q : NecklacePath c := ⟨i + 1, ⟨n - 1, by omega⟩⟩
  have hcast : (i + 1) + ((n - 1 : ℕ) : ZMod n) = i := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have PL : ∀ y : NecklaceAlg K c, algMul (basisElem p) y = y (e0 i) • basisElem p := by
    intro y; funext t
    rw [algMul_bL, Pi.smul_apply, smul_eq_mul]
    simp only [basisElem]
    by_cases ht : t = p
    · subst ht
      rw [if_pos rfl, mul_one, Finset.sum_eq_single (e0 i)]
      · rw [if_pos]; rw [sm_some]; refine ⟨rfl, ?_, ?_⟩
        · simp [e0, p, ZMod.natCast_self]
        · simp [e0, p]
      · intro r _ hr
        rw [if_neg]
        rw [sm_some]; rintro ⟨-, h2, h3⟩
        apply hr; apply path_ext
        · simp only [p] at h2; rw [h2, ZMod.natCast_self, add_zero]; rfl
        · simp only [p] at h3; simp only [e0]; omega
      · simp
    · rw [if_neg ht, mul_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      rw [sm_some]; rintro ⟨h1, -, h3⟩
      apply ht; apply path_ext h1
      have := t.2.isLt; have hk := congrArg (kupischLen c) h1
      simp only [p] at h3 hk ⊢; omega
  have QL : ∀ y : NecklaceAlg K c, algMul (basisElem q) y = y (e0 i) • basisElem q := by
    intro y; funext t
    rw [algMul_bL, Pi.smul_apply, smul_eq_mul]
    simp only [basisElem]
    by_cases ht : t = q
    · subst ht
      rw [if_pos rfl, mul_one, Finset.sum_eq_single (e0 i)]
      · rw [if_pos]; rw [sm_some]; refine ⟨rfl, ?_, ?_⟩
        · simp only [e0, q]; rw [hcast]
        · simp [e0, q]
      · intro r _ hr
        rw [if_neg]
        rw [sm_some]; rintro ⟨-, h2, h3⟩
        apply hr; apply path_ext
        · simp only [q] at h2; rw [h2, hcast]; rfl
        · simp only [q] at h3; simp only [e0]; omega
      · simp
    · rw [if_neg ht, mul_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      rw [sm_some]; rintro ⟨h1, -, h3⟩
      apply ht; apply path_ext h1
      have := t.2.isLt; have hk := congrArg (kupischLen c) h1
      simp only [q] at h3 hk ⊢; omega
  have hpq : q ≠ p := by
    intro h
    have := congrArg (fun t : NecklacePath c => t.2.val) h
    simp only [p, q] at this; omega
  have hfP : f (basisElem p) ≠ 0 := by
    obtain ⟨y, hy⟩ := hf.1 (basisElem p) (by
      intro h; have := congrFun h p; simp [basisElem] at this)
    rw [PL, map_smul, smul_eq_mul] at hy
    exact right_ne_zero_of_mul hy
  let x : NecklaceAlg K c := f (basisElem q) • (basisElem p : NecklaceAlg K c) -
    f (basisElem p) • (basisElem q : NecklaceAlg K c)
  have hx : x ≠ 0 := by
    intro h
    have := congrFun h q
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisElem, if_neg hpq,
      if_true, mul_zero, mul_one, zero_sub, Pi.zero_apply, neg_eq_zero] at this
    exact hfP this
  obtain ⟨y, hy⟩ := hf.1 x hx
  apply hy
  simp only [x, algMul_sub_left, algMul_smul_left, PL, QL, map_sub, map_smul, smul_eq_mul]
  ring


def topF (L : ℕ) : NecklaceAlg K c →ₗ[K] K where
  toFun x := ∑ p : NecklacePath c, if p.2.val + 1 = L then x p else 0
  map_add' x y := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp

theorem topF_single {L : ℕ} (x : NecklaceAlg K c) (i : ZMod n) (v : K)
    (hx : ∀ p : NecklacePath c, p.2.val + 1 = L → x p = if p.1 = i then v else 0)
    (hL : ∀ j, kupischLen c j = L) (hL0 : 0 < L) :
    topF L x = v := by
  show (∑ p : NecklacePath c, if p.2.val + 1 = L then x p else 0) = v
  let pt : NecklacePath c := ⟨i, ⟨L - 1, by have := hL i; omega⟩⟩
  rw [Finset.sum_eq_single pt]
  · rw [if_pos (by simp only [pt]; omega), hx pt (by simp only [pt]; omega), if_pos rfl]
  · intro p _ hp
    split_ifs with h1
    · rw [hx p h1, if_neg]
      intro h2; apply hp; apply path_ext h2; simp only [pt]; omega
    · rfl
  · simp

theorem frob_of_const {L : ℕ} (hL : ∀ j, kupischLen c j = L) (hL0 : 0 < L) :
    IsFrobeniusFunctional (topF (K := K) (c := c) L) := by
  constructor
  · intro x hx
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hx
    have hqlt : q.2.val < L := by have := q.2.isLt; have := hL q.1; omega
    let r : NecklacePath c := ⟨q.1 + (q.2.val : ZMod n), ⟨L - 1 - q.2.val, by
      have := hL (q.1 + (q.2.val : ZMod n)); omega⟩⟩
    refine ⟨basisElem r, ?_⟩
    rw [topF_single _ q.1 (x q) _ hL hL0]
    · exact hq
    intro p hp
    rw [algMul_bR]
    by_cases hp1 : p.1 = q.1
    · rw [if_pos hp1, Finset.sum_eq_single q]
      · rw [if_pos]
        rw [sm_some]
        refine ⟨hp1, rfl, ?_⟩
        simp only [r]; omega
      · intro q' _ hq'
        rw [if_neg]
        rw [sm_some]
        rintro ⟨h1, h2, h3⟩
        apply hq'
        simp only [r] at h2 h3
        have e2 : q'.2.val = q.2.val := by omega
        rw [e2] at h2
        exact path_ext (add_right_cancel h2).symm e2
      · simp
    · rw [if_neg hp1]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [if_neg]
      rw [sm_some]
      rintro ⟨h1, h2, h3⟩
      simp only [r] at h2 h3
      have e2 : q'.2.val = q.2.val := by omega
      rw [e2] at h2
      exact hp1 (h1.trans (add_right_cancel h2).symm)
  · intro y hy
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hy
    have hrlt : r.2.val < L := by have := r.2.isLt; have := hL r.1; omega
    let q : NecklacePath c := ⟨r.1 - ((L - 1 - r.2.val : ℕ) : ZMod n), ⟨L - 1 - r.2.val, by
      have := hL (r.1 - ((L - 1 - r.2.val : ℕ) : ZMod n)); omega⟩⟩
    have hq1 : q.1 + (q.2.val : ZMod n) = r.1 := by simp only [q]; ring
    refine ⟨basisElem q, ?_⟩
    rw [topF_single _ q.1 (y r) _ hL hL0]
    · exact hr
    intro p hp
    rw [algMul_bL]
    by_cases hp1 : p.1 = q.1
    · rw [if_pos hp1, Finset.sum_eq_single r]
      · rw [if_pos]
        rw [sm_some]
        refine ⟨hp1, hq1.symm, ?_⟩
        simp only [q]; omega
      · intro r' _ hr'
        rw [if_neg]
        rw [sm_some]
        rintro ⟨h1, h2, h3⟩
        apply hr'
        simp only [q] at h3
        refine path_ext (h2.trans hq1) ?_
        omega
      · simp
    · rw [if_neg hp1]
      refine Finset.sum_eq_zero fun r' _ => ?_
      rw [if_neg]
      rw [sm_some]
      rintro ⟨h1, h2, h3⟩
      exact hp1 h1

theorem mono_frob (h : (∀ i : ZMod n, c i = false) ∨ (∀ i : ZMod n, c i = true)) :
    ∃ f : NecklaceAlg K c →ₗ[K] K, IsFrobeniusFunctional f := by
  rcases h with h | h
  · exact ⟨topF n, frob_of_const (fun i => by simp [kupischLen, h i]) (NeZero.pos n)⟩
  · exact ⟨topF (n + 1), frob_of_const (fun i => by simp [kupischLen, h i]) (by omega)⟩

theorem rs_sub {M : Set (NecklaceAlg K c)} (hM : IsRightSubmodule M) {x y : NecklaceAlg K c}
    (hx : x ∈ M) (hy : y ∈ M) : x - y ∈ M := by
  have := hM.2.1 x ((-1 : K) • y) hx (hM.2.2.1 (-1) y hy)
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem piece_top (i : ZMod n) (x : NecklaceAlg K c)
    (hx : x ∈ radicalPiece (K := K) (c := c) i (kupischLen c i)) : x = 0 := by
  funext p
  by_cases hp : p.1 = i
  · obtain ⟨j, d⟩ := p
    simp only at hp
    subst hp
    exact hx.2 d d.isLt
  · exact hx.1 p hp

theorem basis_mem_piece (i : ZMod n) (d : Fin (kupischLen c i)) (r : ℕ) :
    (basisElem ⟨i, d⟩ : NecklaceAlg K c) ∈ radicalPiece i r ↔ r ≤ d.val := by
  constructor
  · intro h
    by_contra hlt
    have := h.2 d (by omega)
    simp [basisElem] at this
  · intro h
    refine ⟨fun p hp => ?_, fun d' hd' => ?_⟩
    · simp only [basisElem]; rw [if_neg]; rintro rfl; exact hp rfl
    · simp only [basisElem]; rw [if_neg]
      intro he
      have := congrArg (fun t : NecklacePath c => t.2.val) he
      simp only at this; omega

theorem uni_step {M : Set (NecklaceAlg K c)} (hM : IsRightSubmodule M) (i : ZMod n) (r s : ℕ)
    (x : NecklaceAlg K c) (hxM : x ∈ M) (hx : x ∈ radicalPiece i r) (hr : r < kupischLen c i)
    (hx0 : x ⟨i, ⟨r, hr⟩⟩ ≠ 0) (hrs : r ≤ s) (hs : s < kupischLen c i)
    (ih : radicalPiece i (s + 1) ⊆ M) : radicalPiece i s ⊆ M := by
  let ps : NecklacePath c := ⟨i, ⟨s, hs⟩⟩
  let pr : NecklacePath c := ⟨i, ⟨r, hr⟩⟩
  have ht : s - r < kupischLen c (i + (r : ZMod n)) := by
    by_cases hr0 : r = 0
    · subst hr0; simp only [Nat.cast_zero, add_zero]; omega
    · have := kup_ge (c := c) (i + (r : ZMod n)); have := kup_le (c := c) i; omega
  let t : NecklacePath c := ⟨i + (r : ZMod n), ⟨s - r, ht⟩⟩
  have hbs : (basisElem ps : NecklaceAlg K c) ∈ M := by
    let y : NecklaceAlg K c := algMul x (basisElem t) - x pr • basisElem ps
    have hy : y ∈ radicalPiece i (s + 1) := by
      refine ⟨fun p hp => ?_, fun d hd => ?_⟩
      · simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, algMul_bR]
        have h2 : (basisElem ps : NecklaceAlg K c) p = 0 := by
          simp only [basisElem]; rw [if_neg]; rintro rfl; exact hp rfl
        rw [h2, mul_zero, sub_zero]
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with h
        · rw [sm_some] at h
          exact hx.1 q (h.1 ▸ hp)
        · rfl
      · simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, algMul_bR]
        rw [Finset.sum_eq_single pr]
        · simp only [basisElem]
          by_cases hds : d.val = s
          · rw [if_pos, if_pos]
            · simp
            · exact path_ext rfl hds
            · rw [sm_some]; refine ⟨rfl, rfl, ?_⟩; simp only [t, pr]; omega
          · rw [if_neg, if_neg]
            · simp
            · intro he
              have := congrArg (fun t : NecklacePath c => t.2.val) he
              simp only [ps] at this; exact hds this
            · rw [sm_some]; rintro ⟨-, -, h3⟩; simp only [t, pr] at h3; omega
        · intro q _ hq
          split_ifs with h
          · rw [sm_some] at h
            obtain ⟨h1, h2, h3⟩ := h
            simp only [t] at h2 h3
            obtain ⟨j, e⟩ := q
            simp only at h1 h2 h3
            subst h1
            rcases Nat.lt_or_ge e.val r with hlt | hge
            · exact hx.2 e hlt
            · exact (hq (path_ext (p := ⟨i, e⟩) (q := pr) rfl (show e.val = r by omega))).elim
          · rfl
        · simp
    have h1 : algMul x (basisElem t) - y ∈ M := rs_sub hM (hM.2.2.2 _ _ hxM) (ih hy)
    have h2 : algMul x (basisElem t) - y = x pr • basisElem ps := by simp [y]
    rw [h2] at h1
    have := hM.2.2.1 (x pr)⁻¹ _ h1
    rwa [smul_smul, inv_mul_cancel₀ hx0, one_smul] at this
  intro z hz
  have hw : z - z ps • basisElem ps ∈ radicalPiece i (s + 1) := by
    refine ⟨fun p hp => ?_, fun d hd => ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisElem]
      rw [hz.1 p hp, if_neg]; · simp
      rintro rfl; exact hp rfl
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisElem]
      by_cases hds : d.val = s
      · have : (⟨i, d⟩ : NecklacePath c) = ps := path_ext rfl hds
        rw [this]; simp
      · rw [if_neg, hz.2 d (by omega)]; · simp
        intro he
        have := congrArg (fun t : NecklacePath c => t.2.val) he
        simp only [ps] at this; exact hds this
  have := hM.2.1 _ _ (ih hw) (hM.2.2.1 (z ps) _ hbs)
  rwa [sub_add_cancel] at this

theorem uniserial (i : ZMod n) (M : Set (NecklaceAlg K c)) (hM : IsRightSubmodule M)
    (hi : ∀ x ∈ M, algMul (idem i) x = x) :
    ∃! r : Fin (kupischLen c i + 1), M = radicalPiece i r.val := by
  have hsupp : ∀ x ∈ M, ∀ p : NecklacePath c, p.1 ≠ i → x p = 0 :=
    fun x hx => (idem_left_iff i x).mp (hi x hx)
  have hex : ∃ r : Fin (kupischLen c i + 1), M = radicalPiece i r.val := by
    by_cases hP : ∃ d : ℕ, ∃ x ∈ M, ∃ h : d < kupischLen c i, x ⟨i, ⟨d, h⟩⟩ ≠ 0
    · classical
      let r := Nat.find hP
      obtain ⟨x0, hx0M, hr, hx0⟩ := Nat.find_spec hP
      have hsub : M ⊆ radicalPiece i r := by
        intro x hx
        refine ⟨hsupp x hx, fun d hd => ?_⟩
        by_contra hne
        exact Nat.find_min hP hd ⟨x, hx, d.isLt, hne⟩
      refine ⟨⟨r, by omega⟩, Set.Subset.antisymm hsub ?_⟩
      have key : ∀ k, k ≤ kupischLen c i - r → radicalPiece i (kupischLen c i - k) ⊆ M := by
        intro k
        induction k with
        | zero =>
          intro _ z hz
          rw [Nat.sub_zero] at hz
          rw [piece_top i z hz]; exact hM.1
        | succ k ihk =>
          intro hk
          have e : kupischLen c i - k = kupischLen c i - (k + 1) + 1 := by omega
          have := ihk (by omega)
          rw [e] at this
          exact uni_step hM i r _ x0 hx0M (hsub hx0M) hr hx0 (by omega) (by omega) this
      have := key (kupischLen c i - r) le_rfl
      rwa [Nat.sub_sub_self (by omega)] at this
    · push Not at hP
      refine ⟨Fin.last _, Set.Subset.antisymm ?_ ?_⟩
      · intro x hx
        exact ⟨hsupp x hx, fun d _ => hP d.val x hx d.isLt⟩
      · intro z hz
        rw [piece_top i z hz]; exact hM.1
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun r' hr' => ?_⟩
  have hsame : radicalPiece (K := K) (c := c) i r'.val = radicalPiece i r.val := hr'.symm.trans hr
  have aux : ∀ a b : Fin (kupischLen c i + 1), radicalPiece (K := K) (c := c) i a.val =
      radicalPiece i b.val → a.val < b.val → False := by
    intro a b hab hlt
    have hmem := (basis_mem_piece (K := K) (c := c) i ⟨a.val, by omega⟩ a.val).mpr le_rfl
    rw [hab, basis_mem_piece] at hmem
    simp only at hmem; omega
  rcases lt_trichotomy r'.val r.val with h | h | h
  · exact (aux _ _ hsame h).elim
  · exact Fin.ext h
  · exact (aux _ _ hsame.symm h).elim

def Dg (g : ZMod n → K) (b : ℕ) : NecklaceAlg K c := fun p => if p.2.val = b then g p.1 else 0

theorem D_mul (hw : ∀ i, c i = false) (g h : ZMod n → K) (b b' : ℕ) :
    algMul (Dg (c := c) g b) (Dg h b') = Dg (fun i => g i * h (i + (b : ZMod n))) (b + b') := by
  have hk : ∀ i, kupischLen c i = n := fun i => by simp [kupischLen, hw i]
  funext p
  by_cases hp : p.2.val = b + b'
  · have hb : b < kupischLen c p.1 := by have := p.2.isLt; omega
    have hb' : b' < kupischLen c (p.1 + (b : ZMod n)) := by
      have := p.2.isLt; have := hk p.1; have := hk (p.1 + (b : ZMod n)); omega
    simp only [algMul]
    rw [Finset.sum_eq_single ⟨p.1, ⟨b, hb⟩⟩]
    · rw [Finset.sum_eq_single ⟨p.1 + (b : ZMod n), ⟨b', hb'⟩⟩]
      · rw [if_pos ((sm_some (⟨p.1, ⟨b, hb⟩⟩ : NecklacePath c) ⟨p.1 + (b : ZMod n), ⟨b', hb'⟩⟩ p).mpr
          ⟨rfl, rfl, hp⟩)]
        simp [Dg, hp]
      · intro r _ hr
        rw [if_neg]
        rw [sm_some]
        rintro ⟨-, h2, h3⟩
        apply hr
        exact path_ext h2 (by simp only at h3 ⊢; omega)
      · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · rw [sm_some] at h
        obtain ⟨h1, h2, h3⟩ := h
        simp only [Dg]
        by_cases hq2 : q.2.val = b
        · exact absurd (path_ext (p := q) (q := ⟨p.1, ⟨b, hb⟩⟩) h1.symm hq2) hq
        · rw [if_neg hq2, zero_mul]
      · rfl
    · simp
  · have : Dg (c := c) (fun i => g i * h (i + (b : ZMod n))) (b + b') p = 0 := by
      simp only [Dg]; rw [if_neg hp]
    rw [this]
    simp only [algMul]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h : semigroupMul (some q) (some r) = some p
    · rw [if_pos h]
      rw [sm_some] at h
      by_cases h1 : q.2.val = b
      · by_cases h2 : r.2.val = b'
        · exact absurd (by omega) hp
        · simp [Dg, h2]
      · simp [Dg, h1]
    · rw [if_neg h]

theorem oneA_eq : (oneA : NecklaceAlg K c) = Dg 1 0 := by
  funext p
  simp only [oneA, Finset.sum_apply, idem_eq, basisElem, Dg, Pi.one_apply]
  rw [Finset.sum_eq_single p.1]
  · by_cases h : p.2.val = 0
    · rw [if_pos (path_ext (p := p) (q := e0 p.1) rfl h), if_pos h]
    · rw [if_neg, if_neg h]
      intro he; apply h; rw [he]; rfl
  · intro j _ hj
    rw [if_neg]
    intro he; apply hj; rw [he]; rfl
  · simp

theorem Dg_top (hw : ∀ i, c i = false) (g : ZMod n → K) : Dg (c := c) g n = 0 := by
  funext p
  simp only [Dg, Pi.zero_apply]
  rw [if_neg]
  have := p.2.isLt
  have : kupischLen c p.1 = n := by simp [kupischLen, hw p.1]
  omega

theorem upow_eq {u : K} (hu : u ^ n = 1) {a b : ℕ} (h : (a : ZMod n) = (b : ZMod n)) :
    u ^ a = u ^ b := by
  rw [ZMod.natCast_eq_natCast_iff' a b n] at h
  rw [← Nat.mod_add_div a n, ← Nat.mod_add_div b n, pow_add, pow_add, pow_mul, pow_mul, hu,
    one_pow, one_pow, h]

theorem taft (hn : 2 ≤ n) (hw : ∀ i, c i = false) (u : K) (hu : u ^ n = 1)
    (hprim : ∀ k : ℕ, 0 < k → k < n → u ^ k ≠ 1) :
    ∃ C X : AlgA K c, C ^ n = 1 ∧ X ^ n = 0 ∧ X * C = u • (C * X) ∧
      ∀ z : AlgA K c, ∃! coeff : Fin n → Fin n → K,
        z = ∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val) := by
  have hk : ∀ i, kupischLen c i = n := fun i => by simp [kupischLen, hw i]
  let C : AlgA K c := eA.symm (Dg (fun i => u ^ i.val) 0)
  let X : AlgA K c := eA.symm (Dg 1 1)
  have hC : ∀ a : ℕ, eA (C ^ a) = Dg (fun i => u ^ (a * i.val)) 0 := by
    intro a
    induction a with
    | zero =>
      rw [pow_zero, eA_one]
      show (oneA : NecklaceAlg K c) = _
      rw [oneA_eq]; congr 1; funext i; simp
    | succ a ih =>
      rw [pow_succ, eA_mul, ih]
      simp only [C, LinearEquiv.apply_symm_apply]
      rw [D_mul hw]
      congr 1; funext i
      simp only [Nat.cast_zero, add_zero]
      ring
  have hX : ∀ b : ℕ, eA (X ^ b) = Dg 1 b := by
    intro b
    induction b with
    | zero => rw [pow_zero, eA_one]; exact oneA_eq
    | succ b ih =>
      rw [pow_succ, eA_mul, ih]
      simp only [X, LinearEquiv.apply_symm_apply]
      rw [D_mul hw]
      congr 1; funext i; simp
  have hCX : ∀ a b : ℕ, eA (C ^ a * X ^ b) = Dg (fun i => u ^ (a * i.val)) b := by
    intro a b
    rw [eA_mul, hC, hX, D_mul hw]
    congr 1
    · funext i; simp
    · simp
  refine ⟨C, X, ?_, ?_, ?_, ?_⟩
  · apply eA.injective
    rw [hC, eA_one]
    show _ = (oneA : NecklaceAlg K c)
    rw [oneA_eq]; congr 1; funext i; simp [pow_mul, hu]
  · apply eA.injective
    rw [hX, Dg_top hw, map_zero]
  · apply eA.injective
    rw [map_smul, eA_mul, eA_mul]
    simp only [C, X, LinearEquiv.apply_symm_apply]
    rw [D_mul hw, D_mul hw]
    funext p
    simp only [Dg, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    split_ifs
    · rw [one_mul, mul_one, ← pow_succ']
      apply upow_eq hu
      simp
    · simp
  · have hval : ∀ (coeff : Fin n → Fin n → K) (p : NecklacePath c),
        eA (∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val)) p =
          ∑ a : Fin n, coeff a ⟨p.2.val, by have := p.2.isLt; have := hk p.1; omega⟩ *
            u ^ (a.val * p.1.val) := by
      intro coeff p
      simp only [map_sum, map_smul, hCX, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single ⟨p.2.val, by have := p.2.isLt; have := hk p.1; omega⟩]
      · simp [Dg]
      · intro b _ hb
        simp only [Dg]
        rw [if_neg, mul_zero]
        intro h; apply hb; exact Fin.ext h.symm
      · simp
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hu; exact zero_ne_one hu
    have hinj : Function.Injective (fun j : Fin n => u ^ j.val) := by
      have aux : ∀ j j' : Fin n, j.val < j'.val → u ^ j.val = u ^ j'.val → False := by
        intro j j' hlt h
        apply hprim (j'.val - j.val) (by omega) (by omega)
        have : u ^ j.val * u ^ (j'.val - j.val) = u ^ j.val * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, h]
        exact mul_left_cancel₀ (pow_ne_zero _ hu0) this
      intro j j' h
      simp only at h
      rcases lt_trichotomy j.val j'.val with hlt | heq | hlt
      · exact (aux j j' hlt h).elim
      · exact Fin.ext heq
      · exact (aux j' j hlt h.symm).elim
    let V : Matrix (Fin n) (Fin n) K := Matrix.vandermonde (fun j : Fin n => u ^ j.val)
    have hVd : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
    have hV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (Ne.isUnit hVd)
    let w : AlgA K c → Fin n → Fin n → K := fun z b j =>
      eA z ⟨((j.val : ℕ) : ZMod n), ⟨b.val, by
        have := hk ((j.val : ℕ) : ZMod n); omega⟩⟩
    have key : ∀ (z : AlgA K c) (coeff : Fin n → Fin n → K),
        z = ∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val) ↔
        ∀ b : Fin n, Matrix.mulVec V (fun a => coeff a b) = w z b := by
      intro z coeff
      constructor
      · rintro rfl b
        funext j
        simp only [w, hval, Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply]
        rw [ZMod.val_natCast_of_lt j.isLt]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← pow_mul]; ring
      · intro h
        apply eA.injective
        funext p
        rw [hval]
        have hb : p.2.val < n := by have := p.2.isLt; have := hk p.1; omega
        have h1 := congrFun (h ⟨p.2.val, hb⟩) ⟨p.1.val, ZMod.val_lt p.1⟩
        simp only [w, Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply] at h1
        have hp : (⟨((p.1.val : ℕ) : ZMod n), ⟨p.2.val, by
            have := hk ((p.1.val : ℕ) : ZMod n); omega⟩⟩ : NecklacePath c) = p :=
          path_ext (ZMod.natCast_zmod_val p.1) rfl
        rw [hp] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← pow_mul]; ring
    intro z
    obtain ⟨Vi, hVi⟩ : ∃ Vi : Matrix (Fin n) (Fin n) K, V * Vi = 1 :=
      ⟨V⁻¹, Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV)⟩
    have hinjV := Matrix.mulVec_injective_iff_isUnit.mpr hV
    refine ⟨fun a b => (Matrix.mulVec Vi (w z b)) a, (key z _).mpr fun b => ?_, fun coeff hc => ?_⟩
    · show Matrix.mulVec V (Matrix.mulVec Vi (w z b)) = _
      rw [Matrix.mulVec_mulVec, hVi, Matrix.one_mulVec]
    · funext a b
      have h1 := (key z coeff).mp hc b
      have : (fun a => coeff a b) = Matrix.mulVec Vi (w z b) :=
        hinjV (by rw [h1, Matrix.mulVec_mulVec, hVi, Matrix.one_mulVec])
      exact congrFun this a

theorem solution' {K : Type u} [Field K] {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : ZMod n → Bool) :
      ((∀ x y z : NecklaceSemigroup c,
          semigroupMul (semigroupMul x y) z = semigroupMul x (semigroupMul y z)) ∧
       (∀ x : NecklaceSemigroup c, semigroupMul none x = none ∧ semigroupMul x none = none) ∧
       Fintype.card (NecklaceSemigroup c) =
         1 + n * n + (Finset.univ.filter fun i : ZMod n => c i = true).card) ∧
      (∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (e : A ≃ₗ[K] NecklaceAlg K c),
        (∀ x y : A, e (x * y) = algMul (e x) (e y)) ∧
        (e 1 = ∑ i : ZMod n, idem i) ∧
        (∀ i j : ZMod n, algMul (idem (K := K) (c := c) i) (idem j) =
          if i = j then idem i else 0) ∧
        (∀ i : ZMod n, ∀ x : NecklaceAlg K c,
          algMul (idem i) x = x ↔ ∀ p : NecklacePath c, p.1 ≠ i → x p = 0) ∧
        ((∀ i : ZMod n, c i = false) →
          ∀ u : K, u ^ n = 1 → (∀ k : ℕ, 0 < k → k < n → u ^ k ≠ 1) → (n : K) ≠ 0 →
            ∃ C X : A,
              C ^ n = 1 ∧
              X ^ n = 0 ∧
              X * C = u • (C * X) ∧
              ∀ z : A, ∃! coeff : Fin n → Fin n → K,
                z = ∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val))) ∧
      (∀ (i : ZMod n) (M : Set (NecklaceAlg K c)),
        IsRightSubmodule M →
        (∀ x ∈ M, algMul (idem i) x = x) →
        ∃! r : Fin (kupischLen c i + 1), M = radicalPiece i r.val) ∧
      ((∃ f : NecklaceAlg K c →ₗ[K] K, IsFrobeniusFunctional f) ↔
        ((∀ i : ZMod n, c i = false) ∨ (∀ i : ZMod n, c i = true))) := by
  refine ⟨⟨sm_assoc, fun x => ⟨rfl, by cases x <;> rfl⟩, card_eq⟩,
    ⟨AlgA K c, instRing, instAlg, eA, eA_mul, eA_one, idem_idem, idem_left_iff,
      fun hw u hu hprim _ => taft hn hw u hu hprim⟩,
    fun i M hM hi => uniserial i M hM hi, ⟨fun ⟨f, hf⟩ => frob_mono hn f hf, mono_frob⟩⟩

end Alg

end OMA.S_mo_369835

theorem OMA.solution : type_of% @OMA.S_mo_369835.main := by
  intro K _ n _ hn c
  exact OMA.S_mo_369835.solution' hn c

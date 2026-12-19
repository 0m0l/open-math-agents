import OMAReductions.R_Erdos944_erdos_944_R1_H1_R1

-- Derived from the merged proof of Erdos944.erdos_944.R1.H1.
-- The helper declarations below are the first part of that merged proof (credit: @MrSeizy,
-- adapted from the Lean proof of Erdos Problem 944 by Liam Kruer and Jensen Kohlmeyer),
-- up to its cyclic arithmetic data and character rigidity; H2 is read off from them.

namespace Erdos944Proof

/-- Allowed differences in a punctured cyclic three-coloring. -/
def NormalDifference (n s : Nat) : Prop :=
  s = 1 ∨ s = n - 1 ∨ s % 3 = 2

theorem normalDifference_neg {n s : Nat} (hn : n % 3 = 1)
    (_hs0 : 0 < s) (hsn : s < n) (hs : NormalDifference n s) :
    NormalDifference n (n - s) := by
  rcases hs with hs | hs | hs
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (by omega))

/-- The integral shortfall of a character from the middle third. -/
def characterDeficit (n : Nat) (x : Int) : Int :=
  max 0 ((n : Int) - 3 * min (x % n) ((n : Int) - x % n))

/-- A proper connection is proper at every translate, not just at one selected edge. -/
def GoodDirection {A : Type*} [Add A] (c : A → Fin 3) (s : A) : Prop :=
  ∀ v, c v ≠ c (v + s)

def ThreeStepReachable {A : Type*} [Add A] (c : A → Fin 3) (s : A) : Prop :=
  ∃ a b d : A, a + b + d = s ∧ GoodDirection c a ∧ GoodDirection c b ∧ GoodDirection c d

def SignedDistinct {A : Type*} [Neg A] (a b : A) : Prop := a ≠ b ∧ a ≠ -b

theorem SignedDistinct.symm {A : Type*} [InvolutiveNeg A] {a b : A}
    (h : SignedDistinct a b) : SignedDistinct b a := by
  refine ⟨h.1.symm, ?_⟩
  intro he
  apply h.2
  simpa only [neg_neg] using (congrArg Neg.neg he).symm

theorem GoodDirection.neg {A : Type*} [AddCommGroup A] {c : A → Fin 3} {s : A}
    (hs : GoodDirection c s) : GoodDirection c (-s) := by
  intro v
  have h := hs (v + -s)
  simpa only [add_assoc, neg_add_cancel, add_zero] using h.symm

/-- Both the total deficit estimate and all compatible flux witnesses use the same character. -/

theorem ThreeStepReachable.neg {A : Type*} [AddCommGroup A] {c : A → Fin 3} {s : A}
    (hs : ThreeStepReachable c s) : ThreeStepReachable c (-s) := by
  obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := hs
  exact ⟨-a, -b, -d, by abel, ha.neg, hb.neg, hd.neg⟩

/-- The cyclic connection graph with an Andrásfai graph inserted into every designated gap. -/




def HasSignedWords {A : Type*} [AddCommGroup A] (J : Finset A) (r : Nat) (s : A) : Prop :=
  ∃ W : Fin r → Fin 3 → A,
    (∀ i, W i 0 + W i 1 + W i 2 = s) ∧
    (∀ i p, W i p ∈ J ∨ -W i p ∈ J) ∧
    (∀ i p, SignedDistinct s (W i p)) ∧
    (∀ i j, i ≠ j → ∀ p q, SignedDistinct (W i p) (W j q))

/-- The entire graph construction is reduced to finite arithmetic conditions on cyclic data. -/

theorem normalDifference_pos {n s : Nat} (hn : 1 < n) (hs : NormalDifference n s) :
    0 < s := by
  rcases hs with h | h | h <;> omega

theorem normalDifference_zmod_neg {n : Nat} [NeZero n] (hn : n % 3 = 1) (hn' : 1 < n)
    {s : ZMod n} (hs : NormalDifference n s.val) : NormalDifference n (-s).val := by
  have hspos := normalDifference_pos hn' hs
  let : NeZero s := ⟨fun hz => by simp only [hz, ZMod.val_zero] at hspos; omega⟩
  rw [ZMod.val_neg_of_ne_zero]
  exact normalDifference_neg hn hspos (ZMod.val_lt s) hs

noncomputable def canonicalConnections {n : Nat} [NeZero n] {I : Type*}
    (a : I → (ZMod n)ˣ) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter (fun s => 0 < s.val ∧ 2 * s.val < n ∧
    ∀ i, NormalDifference n (((↑(a i)⁻¹ : ZMod n) * s).val))

theorem mem_canonicalConnections {n : Nat} [NeZero n] {I : Type*} (a : I → (ZMod n)ˣ)
    (s : ZMod n) : s ∈ canonicalConnections a ↔ 0 < s.val ∧ 2 * s.val < n ∧
      ∀ i, NormalDifference n (((↑(a i)⁻¹ : ZMod n) * s).val) := by
  classical
  simp only [canonicalConnections, Finset.mem_filter, Finset.mem_univ, true_and]

theorem canonicalConnections_no_inverse_pairs {n : Nat} [NeZero n] {I : Type*}
    (a : I → (ZMod n)ˣ) :
    ∀ s ∈ canonicalConnections a, ∀ s' ∈ canonicalConnections a, s ≠ -s' := by
  intro s hs s' hs' he
  obtain ⟨_, hslt, _⟩ := (mem_canonicalConnections a s).mp hs
  obtain ⟨hspos', hslt', _⟩ := (mem_canonicalConnections a s').mp hs'
  let : NeZero s' := ⟨fun hz => by simp only [hz, ZMod.val_zero] at hspos'; omega⟩
  rw [he, ZMod.val_neg_of_ne_zero] at hslt
  have hsn := ZMod.val_lt s'
  omega

theorem canonicalConnections_normal {n : Nat} [NeZero n] {I : Type*}
    (a : I → (ZMod n)ˣ) (i : I) {s : ZMod n} (hs : s ∈ canonicalConnections a) :
    NormalDifference n (((↑(a i)⁻¹ : ZMod n) * s).val) :=
  ((mem_canonicalConnections a s).mp hs).2.2 i

theorem canonicalConnections_rep {n : Nat} [NeZero n] {I : Type*}
    (hn : n % 3 = 1) (hn' : 1 < n) (a : I → (ZMod n)ˣ) {s : ZMod n}
    (hs : s ≠ 0) (hinv : s ≠ -s)
    (hnormal : ∀ i, NormalDifference n (((↑(a i)⁻¹ : ZMod n) * s).val)) :
    s ∈ canonicalConnections a ∨ -s ∈ canonicalConnections a := by
  let : NeZero s := ⟨hs⟩
  have hspos : 0 < s.val := ZMod.val_pos.mpr hs
  have hsn := ZMod.val_lt s
  by_cases hhalf : 2 * s.val < n
  · exact Or.inl ((mem_canonicalConnections a s).mpr ⟨hspos, hhalf, hnormal⟩)
  · apply Or.inr
    apply (mem_canonicalConnections a (-s)).mpr
    have hneq : 2 * s.val ≠ n := by
      intro he
      apply hinv
      apply ZMod.val_injective n
      rw [ZMod.val_neg_of_ne_zero]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [ZMod.val_neg_of_ne_zero]
      omega
    · rw [ZMod.val_neg_of_ne_zero]
      omega
    · intro i
      rw [mul_neg]
      exact normalDifference_zmod_neg hn hn' (hnormal i)

theorem unit_ne_neg {n : Nat} [NeZero n] (hn : 2 < n) (a : (ZMod n)ˣ) :
    (a : ZMod n) ≠ -(a : ZMod n) := by
  intro he
  have h : (1 : ZMod n) = -1 := by
    simpa only [mul_neg, Units.inv_mul] using congrArg (fun x => (↑a⁻¹ : ZMod n) * x) he
  have htwo : (2 : ZMod n) = 0 := by
    calc
      (2 : ZMod n) = 1 - -1 := by ring
      _ = 0 := by rw [← h, sub_self]
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp htwo
  have hle := Nat.le_of_dvd (by omega : 0 < 2) hd
  omega

theorem unit_ne_zero_of_two_lt {n : Nat} [NeZero n] (hn : 2 < n) (a : (ZMod n)ˣ) :
    (a : ZMod n) ≠ 0 := by
  intro he
  exact unit_ne_neg hn a (by simp only [he, neg_zero])

/-- Off-diagonal normalized unit ratios are short and have residue two modulo three. -/
def ShortCompatible {n : Nat} {I : Type*} (q : Nat) (a : I → (ZMod n)ˣ) : Prop :=
  ∀ i j, i ≠ j → q * (((↑(a i)⁻¹ : ZMod n) * (a j : ZMod n)).val) < n ∧
    (((↑(a i)⁻¹ : ZMod n) * (a j : ZMod n)).val) % 3 = 2

theorem ShortCompatible.normal {n : Nat} [NeZero n] {I : Type*} {q : Nat}
    (hn : 1 < n) {a : I → (ZMod n)ˣ} (ha : ShortCompatible q a) (i j : I) :
    NormalDifference n (((↑(a i)⁻¹ : ZMod n) * (a j : ZMod n)).val) := by
  by_cases hij : i = j
  · subst j
    rw [Units.inv_mul, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
    exact Or.inl rfl
  · exact Or.inr (Or.inr (ha i j hij).2)

theorem ShortCompatible.signedDistinct {n : Nat} [NeZero n] {I : Type*} {q : Nat}
    (hn : n % 3 = 1) (hn' : 2 < n) {a : I → (ZMod n)ˣ} (ha : ShortCompatible q a)
    {i j : I} (hij : i ≠ j) : SignedDistinct (a i : ZMod n) (a j : ZMod n) := by
  have hm := (ha i j hij).2
  have hval : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hneone : (1 : ZMod n) ≠ 0 := by
    intro he
    simp only [he, ZMod.val_zero] at hval
    omega
  let : NeZero (1 : ZMod n) := ⟨hneone⟩
  refine ⟨?_, ?_⟩
  · intro he
    rw [← he, Units.inv_mul, hval] at hm
    omega
  · intro he
    have he' : (1 : ZMod n) = -((↑(a i)⁻¹ : ZMod n) * (a j : ZMod n)) := by
      simpa only [mul_neg, Units.inv_mul] using congrArg (fun x => (↑(a i)⁻¹ : ZMod n) * x) he
    have hr : (↑(a i)⁻¹ : ZMod n) * (a j : ZMod n) = -1 := by
      simpa only [neg_neg] using (congrArg Neg.neg he').symm
    rw [hr, ZMod.val_neg_of_ne_zero, hval] at hm
    omega

theorem ShortCompatible.rep {n : Nat} [NeZero n] {I : Type*} {q : Nat}
    (hn : n % 3 = 1) (hn' : 2 < n) {a : I → (ZMod n)ˣ} (ha : ShortCompatible q a) (i : I) :
    (a i : ZMod n) ∈ canonicalConnections a ∨ -(a i : ZMod n) ∈ canonicalConnections a := by
  exact canonicalConnections_rep hn (by omega) a (unit_ne_zero_of_two_lt hn' (a i))
    (unit_ne_neg hn' (a i)) (fun j => ha.normal (by omega) j i)

/-- Only the word and character conditions remain after constructing short compatible units. -/

theorem disjoint_words_of_avoidance {A : Type*} [AddCommGroup A] (J : Finset A)
    (s : A) (B r : Nat)
    (hex : ∀ F : Finset A, F.card ≤ B → ∃ w : Fin 3 → A,
      w 0 + w 1 + w 2 = s ∧ (∀ p, w p ∈ J ∨ -w p ∈ J) ∧ (∀ p, w p ∉ F)) :
    ∀ F : Finset A, F.card + 6 * r ≤ B → ∃ W : Fin r → Fin 3 → A,
      (∀ i, W i 0 + W i 1 + W i 2 = s) ∧
      (∀ i p, W i p ∈ J ∨ -W i p ∈ J) ∧ (∀ i p, W i p ∉ F) ∧
      (∀ i j, i ≠ j → ∀ p q, SignedDistinct (W i p) (W j q)) := by
  classical
  induction r with
  | zero =>
    intro F _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro F hF
    obtain ⟨w, hw, hwmem, hwavoid⟩ := hex F (by omega)
    let S : Finset A := Finset.univ.image w ∪ Finset.univ.image (fun p => -w p)
    let F' := F ∪ S
    have hS : S.card ≤ 6 := by
      have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := w)
      have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun p => -w p)
      have h₃ := Finset.card_union_le (Finset.univ.image w) (Finset.univ.image (fun p => -w p))
      simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
      dsimp [S]
      omega
    have hF' : F'.card + 6 * r ≤ B := by
      have h := Finset.card_union_le F S
      dsimp [F']
      omega
    obtain ⟨T, hTsum, hTmem, hTavoid, hTsep⟩ := ih F' hF'
    have hTF : ∀ i p, T i p ∉ F := by
      intro i p h
      exact hTavoid i p (Finset.mem_union_left S h)
    have hTw : ∀ i p q, SignedDistinct (T i p) (w q) := by
      intro i p q
      constructor
      · intro he
        apply hTavoid i p
        apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, he.symm⟩
      · intro he
        apply hTavoid i p
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, he.symm⟩
    let W : Fin (r + 1) → Fin 3 → A := Fin.cases w T
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.cases hw hTsum i
    · intro i
      exact Fin.cases hwmem hTmem i
    · intro i
      exact Fin.cases hwavoid hTF i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro h
          exact False.elim (h rfl)
        · intro _ p q
          exact (hTw j' q p).symm
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _ p q
          exact hTw i' p q
        · intro h p q
          exact hTsep i' j' (fun he => h (congrArg Fin.succ he)) p q

theorem hasSignedWords_of_avoidance {A : Type*} [AddCommGroup A]
    (J : Finset A) (r : Nat) (s : A)
    (hex : ∀ F : Finset A, F.card ≤ 6 * r + 2 → ∃ w : Fin 3 → A,
      w 0 + w 1 + w 2 = s ∧ (∀ p, w p ∈ J ∨ -w p ∈ J) ∧ (∀ p, w p ∉ F)) :
    HasSignedWords J r s := by
  classical
  let F : Finset A := {s, -s}
  have hF : F.card ≤ 2 := Finset.card_le_two
  obtain ⟨W, hsum, hmem, havoid, hsep⟩ :=
    disjoint_words_of_avoidance J s (6 * r + 2) r hex F (by omega)
  refine ⟨W, hsum, hmem, ?_, hsep⟩
  intro i p
  have hw : W i p ≠ s ∧ W i p ≠ -s := by
    simpa only [F, Finset.mem_insert, Finset.mem_singleton, not_or] using havoid i p
  exact (show SignedDistinct (W i p) s from hw).symm





theorem exists_large_crt {I : Type*} [Fintype I] (m a : I → Nat)
    (hm : ∀ i, 0 < m i) (hcop : Pairwise (fun i j => (m i).Coprime (m j))) (B : Nat) :
    ∃ x : Nat, B < x ∧ ∀ i, x % m i = a i % m i := by
  classical
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset a m Finset.univ
    (fun i _ => Nat.ne_of_gt (hm i)) (fun i _ j _ hij => hcop hij)
  let P := ∏ i : I, m i
  have hP : 0 < P := Finset.prod_pos (fun i _ => hm i)
  refine ⟨x + (B + 1) * P, ?_, ?_⟩
  · nlinarith
  · intro i
    have hi : m i ∣ P := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    change (x + (B + 1) * P) % m i = a i % m i
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hi, Nat.mul_zero,
      Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    exact hx i (Finset.mem_univ i)

theorem coprime_fifteen_of_remainders {q : Nat} (hq₃ : q % 3 = 1) (hq₅ : q % 5 ≠ 0) :
    q.Coprime 15 := by
  have hcases : q % 15 = 1 ∨ q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13 := by omega
  change Nat.gcd q 15 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

theorem exists_gap_parameter (r : Nat) :
    ∃ t : Nat, r ≤ t ∧ t ≤ r + 1 ∧ (3 * t + 1).Coprime 15 := by
  by_cases h : (3 * r + 1) % 5 = 0
  · exact ⟨r + 1, by omega, le_rfl, coprime_fifteen_of_remainders (by omega) (by omega)⟩
  · exact ⟨r, le_rfl, by omega, coprime_fifteen_of_remainders (by omega) h⟩

theorem canonical_deficit_one (m : Nat) : characterDeficit (3 * m + 1) (m : Int) = 1 := by
  unfold characterDeficit
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), min_eq_left (by omega)]
  have he : ((3 * m + 1 : Nat) : Int) - 3 * (m : Int) = 1 := by omega
  rw [he]
  decide

def crtFactor (q κ : Nat) : Nat := 30 * q * (κ - 1) + 1

structure ParameterFamily (q N : Nat) where
  kappa : Fin N → Nat
  large : ∀ i, 6 ≤ kappa i
  mod_three : ∀ i, kappa i % 3 = 0
  mod_aux : ∀ i, kappa i % (5 * (30 * q - 1)) = 1
  start : ∀ i, 10 * q < 5 * crtFactor q (kappa i)
  separated : ∀ i j, i < j → 10 * q * (5 * crtFactor q (kappa i)) <
    5 * crtFactor q (kappa j)
  coprime : Pairwise (fun i j => (crtFactor q (kappa i)).Coprime (crtFactor q (kappa j)))
  cross : ∀ i j, i < j → (kappa i * crtFactor q (kappa j)) % crtFactor q (kappa i) = 1

theorem coprime_of_remainder_one {a m : Nat} (h : a % m = 1) : a.Coprime m := by
  change Nat.gcd a m = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, h, Nat.gcd_one_left]

theorem crtFactor_pos (q κ : Nat) : 0 < crtFactor q κ := by
  unfold crtFactor
  omega

theorem crtFactor_mod_fifteen (q κ : Nat) : crtFactor q κ % 15 = 1 := by
  norm_num [crtFactor, Nat.add_mod, Nat.mul_mod]

theorem crtFactor_mod_base {q κ : Nat} (hq : 0 < q) : crtFactor q κ % (30 * q) = 1 := by
  have hD : 1 < 30 * q := by omega
  simp [crtFactor, Nat.add_mod, Nat.mod_eq_of_lt hD]

theorem crtFactor_add {q κ : Nat} (hq : 0 < q) (hk : 1 ≤ κ) :
    crtFactor q κ + (30 * q - 1) = 30 * q * κ := by
  unfold crtFactor
  have hD : 30 * q - 1 + 1 = 30 * q := by omega
  have hκ : κ - 1 + 1 = κ := by omega
  nlinarith

theorem kappa_coprime_crtFactor {q κ : Nat} (hq : 0 < q) (hk : 1 ≤ κ)
    (hκ : κ % (5 * (30 * q - 1)) = 1) : κ.Coprime (crtFactor q κ) := by
  have hc : κ.Coprime (30 * q - 1) :=
    (coprime_of_remainder_one hκ).coprime_mul_left_right
  have hgκ := Nat.gcd_dvd_left κ (crtFactor q κ)
  have hgd := Nat.gcd_dvd_right κ (crtFactor q κ)
  have hgD : Nat.gcd κ (crtFactor q κ) ∣ 30 * q - 1 := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right hgκ (30 * q)) hgd
    rwa [← crtFactor_add hq hk, Nat.add_sub_cancel_left] at h
  have h := Nat.dvd_gcd hgκ hgD
  rw [hc.gcd_eq_one] at h
  exact Nat.eq_one_of_dvd_one h

theorem crtFactor_mod_aux {q κ : Nat} (hq : 0 < q) (hk : 1 ≤ κ)
    (hκ : κ % (5 * (30 * q - 1)) = 1) :
    crtFactor q κ % (5 * (30 * q - 1)) = 1 := by
  have hA : 1 < 5 * (30 * q - 1) := by omega
  have he : Nat.ModEq (5 * (30 * q - 1)) 1 κ := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hA] using hκ.symm
  have hd : 5 * (30 * q - 1) ∣ κ - 1 := (Nat.modEq_iff_dvd' hk).mp he
  simp [crtFactor, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt hA]

theorem kappa_mod_fifteen {q κ : Nat} (h₃ : κ % 3 = 0)
    (hκ : κ % (5 * (30 * q - 1)) = 1) : κ % 15 = 6 := by
  have h₅ : κ % 5 = 1 := by
    have h := Nat.mod_mod_of_dvd κ (dvd_mul_right 5 (30 * q - 1))
    rw [hκ] at h
    exact h.symm
  omega

theorem crtFactor_coprime_aux {q κ : Nat} (hq : 0 < q) (hk : 1 ≤ κ)
    (hκ : κ % (5 * (30 * q - 1)) = 1) :
    (crtFactor q κ).Coprime (3 * (5 * (30 * q - 1))) := by
  have h₃ : crtFactor q κ % 3 = 1 := by
    have h := Nat.mod_mod_of_dvd (crtFactor q κ) (by decide : 3 ∣ 15)
    rw [crtFactor_mod_fifteen] at h
    exact h.symm
  exact (coprime_of_remainder_one h₃).mul_right
    (coprime_of_remainder_one (crtFactor_mod_aux hq hk hκ))

theorem exists_large_crt_with_base {I : Type*} [Fintype I] (b c : Nat) (hb : 0 < b)
    (m a : I → Nat) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (hbase : ∀ i, (m i).Coprime b) (B : Nat) :
    ∃ x : Nat, B < x ∧ x % b = c % b ∧ ∀ i, x % m i = a i % m i := by
  let m' : Option I → Nat := fun i => match i with | none => b | some j => m j
  let a' : Option I → Nat := fun i => match i with | none => c | some j => a j
  have hm' : ∀ i, 0 < m' i := by
    intro i
    cases i with
    | none => exact hb
    | some i => exact hm i
  have hcop' : Pairwise (fun i j => (m' i).Coprime (m' j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact (hbase j).symm
    | some i =>
      cases j with
      | none => exact hbase i
      | some j => exact hcop (fun he => hij (congrArg some he))
  obtain ⟨x, hx, hmods⟩ := exists_large_crt m' a' hm' hcop' B
  exact ⟨x, hx, hmods none, fun i => hmods (some i)⟩

theorem exists_inverse_residue {a m : Nat} (hm : 1 < m) (ha : a.Coprime m) :
    ∃ b : Nat, (a * b) % m = 1 := by
  let : NeZero m := ⟨by omega⟩
  let b := ((a : ZMod m)⁻¹).val
  have he : (a : ZMod m) * (b : ZMod m) = 1 := by
    simpa only [b, ZMod.natCast_zmod_val] using ZMod.coe_mul_inv_eq_one a ha
  have hr : Nat.ModEq m (a * b) 1 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul, Nat.cast_one] using he)
  exact ⟨b, Eq.trans hr (Nat.mod_eq_of_lt hm)⟩

theorem crtFactor_ge_kappa {q κ : Nat} (hq : 0 < q) (hk : 1 ≤ κ) :
    κ ≤ crtFactor q κ := by
  unfold crtFactor
  have hD : 1 ≤ 30 * q := by omega
  have hκ : κ - 1 + 1 = κ := by omega
  nlinarith [Nat.mul_le_mul_right (κ - 1) hD]

theorem exists_parameter_extension {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) (B : Nat) :
    ∃ κ : Nat, 6 ≤ κ ∧ B < crtFactor q κ ∧ κ % 3 = 0 ∧
      κ % (5 * (30 * q - 1)) = 1 ∧
      ∀ i, (p.kappa i * crtFactor q κ) % crtFactor q (p.kappa i) = 1 := by
  classical
  let D := 30 * q
  let A := 5 * (30 * q - 1)
  let d := fun i => crtFactor q (p.kappa i)
  have hA : 1 < A := by dsimp [A]; omega
  have hA₃ : A % 3 = 1 := by dsimp [A]; omega
  have hbase : (3 : Nat).Coprime A := (coprime_of_remainder_one hA₃).symm
  let c := Nat.chineseRemainder hbase 0 1
  have hd : ∀ i, 1 < d i := by
    intro i
    have hi := p.large i
    dsimp [d, crtFactor]
    have hki : 0 < p.kappa i - 1 := by omega
    have hprod := Nat.mul_pos (show 0 < 30 * q by omega) hki
    omega
  have hi : ∀ i, (D * p.kappa i).Coprime (d i) := by
    intro i
    have hD : D.Coprime (d i) := (coprime_of_remainder_one (crtFactor_mod_base hq)).symm
    exact hD.mul_left (kappa_coprime_crtFactor hq (by have h := p.large i; omega) (p.mod_aux i))
  choose v hv using fun i => exists_inverse_residue (hd i) (hi i)
  let a := fun i => v i * (1 + p.kappa i * (D - 1))
  obtain ⟨κ, hκ, hκbase, hκmods⟩ := exists_large_crt_with_base (3 * A) c.val
    (Nat.mul_pos (by decide) (by omega)) d a (fun i => by have h := hd i; omega)
    p.coprime (fun i => crtFactor_coprime_aux hq (by have h := p.large i; omega) (p.mod_aux i))
    (B + 6)
  have hlarge : 6 ≤ κ := by omega
  have hκge : 1 ≤ κ := by omega
  have hmod : Nat.ModEq (3 * A) κ c.val := hκbase
  have hthree : κ % 3 = 0 := (hmod.of_dvd (dvd_mul_right 3 A)).trans c.property.1
  have haux : κ % A = 1 := by
    have h := (hmod.of_dvd (dvd_mul_left A 3)).trans c.property.2
    exact Eq.trans h (Nat.mod_eq_of_lt hA)
  refine ⟨κ, hlarge, lt_of_lt_of_le (by omega : B < κ) (crtFactor_ge_kappa hq hκge),
    hthree, haux, ?_⟩
  intro i
  have hki : Nat.ModEq (d i) κ (a i) := hκmods i
  have hvi : Nat.ModEq (d i) (D * p.kappa i * v i) 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hd i)] using hv i
  have hlin : Nat.ModEq (d i) (D * p.kappa i * κ) (1 + p.kappa i * (D - 1)) := by
    calc
      D * p.kappa i * κ ≡ D * p.kappa i * a i [MOD d i] := hki.mul_left _
      _ = (D * p.kappa i * v i) * (1 + p.kappa i * (D - 1)) := by dsimp [a]; ring
      _ ≡ 1 * (1 + p.kappa i * (D - 1)) [MOD d i] := hvi.mul_right _
      _ = 1 + p.kappa i * (D - 1) := one_mul _
  have he : D * p.kappa i * κ = p.kappa i * crtFactor q κ + p.kappa i * (D - 1) := by
    have h := crtFactor_add hq hκge
    dsimp [D]
    nlinarith [congrArg (fun x => p.kappa i * x) h]
  rw [he] at hlin
  exact Eq.trans (hlin.add_right_cancel' _) (Nat.mod_eq_of_lt (hd i))

theorem parameterFamily_extend {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N) :
    Nonempty (ParameterFamily q (N + 1)) := by
  classical
  let B := 10 * q + ∑ i : Fin N, 10 * q * (5 * crtFactor q (p.kappa i))
  obtain ⟨κ, hlarge, hB, hthree, haux, hcross⟩ := exists_parameter_extension hq p B
  have hstart : 10 * q < 5 * crtFactor q κ := by
    dsimp [B] at hB
    omega
  have hsep : ∀ i, 10 * q * (5 * crtFactor q (p.kappa i)) < 5 * crtFactor q κ := by
    intro i
    have hi : 10 * q * (5 * crtFactor q (p.kappa i)) ≤
        ∑ j : Fin N, 10 * q * (5 * crtFactor q (p.kappa j)) :=
      Finset.single_le_sum
        (f := fun j : Fin N => 10 * q * (5 * crtFactor q (p.kappa j)))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp [B] at hB
    omega
  have hcop : ∀ i, (crtFactor q κ).Coprime (crtFactor q (p.kappa i)) := by
    intro i
    have hi : 1 < crtFactor q (p.kappa i) := by
      have h := crtFactor_ge_kappa (κ := p.kappa i) hq (by have h := p.large i; omega)
      have hlargei := p.large i
      omega
    apply Nat.coprime_of_mul_modEq_one (p.kappa i)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mul_comm] using hcross i
  refine ⟨{
    kappa := Fin.snoc p.kappa κ
    large := ?_
    mod_three := ?_
    mod_aux := ?_
    start := ?_
    separated := ?_
    coprime := ?_
    cross := ?_
  }⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hlarge
    · simpa only [Fin.snoc_castSucc] using p.large j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hthree
    · simpa only [Fin.snoc_castSucc] using p.mod_three j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using haux
    · simpa only [Fin.snoc_castSucc] using p.mod_aux j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hstart
    · simpa only [Fin.snoc_castSucc] using p.start j
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro h
      have hj := j.isLt
      have hh : N < j.val := h
      omega
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hsep i'
      · intro h
        simpa only [Fin.snoc_castSucc] using p.separated i' j' h
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h
        exact False.elim (h rfl)
      · intro _
        simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hcop j'
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hcop i').symm
      · intro h
        simpa only [Fin.snoc_castSucc] using p.coprime (fun he => h (congrArg Fin.castSucc he))
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro h
      have hj := j.isLt
      have hh : N < j.val := h
      omega
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hcross i'
      · intro h
        simpa only [Fin.snoc_castSucc] using p.cross i' j' h

theorem exists_parameter_family (q : Nat) (hq : 0 < q) (N : Nat) :
    Nonempty (ParameterFamily q N) := by
  induction N with
  | zero =>
    exact ⟨{
      kappa := Fin.elim0
      large := fun i => Fin.elim0 i
      mod_three := fun i => Fin.elim0 i
      mod_aux := fun i => Fin.elim0 i
      start := fun i => Fin.elim0 i
      separated := fun i => Fin.elim0 i
      coprime := fun i => Fin.elim0 i
      cross := fun i => Fin.elim0 i
    }⟩
  | succ N ih =>
    obtain ⟨p⟩ := ih
    exact parameterFamily_extend hq p

theorem exists_negative_inverse_residue {a m : Nat} (hm : 1 < m) (ha : a.Coprime m) :
    ∃ b : Nat, (a * b + 1) % m = 0 := by
  obtain ⟨v, hv⟩ := exists_inverse_residue hm ha
  have hv' : Nat.ModEq m (a * v) 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hm] using hv
  refine ⟨(m - 1) * v, ?_⟩
  have he : Nat.ModEq m (a * ((m - 1) * v) + 1) m := by
    calc
      a * ((m - 1) * v) + 1 = (a * v) * (m - 1) + 1 := by ring
      _ ≡ 1 * (m - 1) + 1 [MOD m] := (hv'.mul_right _).add_right 1
      _ = m := by omega
  exact Eq.trans he (Nat.mod_self m)

theorem coprime_of_dvd_mul_add_one {a κ n : Nat} (h : a ∣ κ * n + 1) :
    a.Coprime n := by
  have hc : n.Coprime (κ * n + 1) :=
    (Nat.coprime_mul_right_add_right n 1 κ).mpr (Nat.coprime_one_right n)
  exact (Nat.Coprime.coprime_dvd_right h hc).symm

theorem exists_graph_order {q N : Nat} (hq : 0 < q) (hq15 : q.Coprime 15)
    (p : ParameterFamily q N) (B : Nat) :
    ∃ n : Nat, B < n ∧ n % 3 = 1 ∧ q ∣ n ∧ n % 5 = 4 ∧
      ∀ i, 5 * crtFactor q (p.kappa i) ∣ p.kappa i * n + 1 := by
  classical
  let d := fun i => crtFactor q (p.kappa i)
  have hd : ∀ i, 1 < d i := by
    intro i
    change 1 < crtFactor q (p.kappa i)
    have h := crtFactor_ge_kappa (κ := p.kappa i) hq (by have h := p.large i; omega)
    have hi := p.large i
    omega
  have hk : ∀ i, (p.kappa i).Coprime (d i) := fun i =>
    kappa_coprime_crtFactor hq (by have h := p.large i; omega) (p.mod_aux i)
  choose a ha using fun i => exists_negative_inverse_residue (hd i) (hk i)
  let c := Nat.chineseRemainder hq15 0 4
  have hbase : ∀ i, (d i).Coprime (q * 15) := by
    intro i
    have hi : (d i).Coprime q :=
      (coprime_of_remainder_one (crtFactor_mod_base hq)).coprime_mul_left_right
    exact hi.mul_right (coprime_of_remainder_one (crtFactor_mod_fifteen q (p.kappa i)))
  obtain ⟨n, hn, hnbase, hnmods⟩ := exists_large_crt_with_base (q * 15) c.val
    (Nat.mul_pos hq (by decide)) d a (fun i => by have h := hd i; omega)
    p.coprime hbase B
  have hbase' : Nat.ModEq (q * 15) n c.val := hnbase
  have hnq : q ∣ n := Nat.dvd_of_mod_eq_zero
    ((hbase'.of_dvd (dvd_mul_right q 15)).trans c.property.1)
  have hn15 : n % 15 = 4 := Eq.trans
    ((hbase'.of_dvd (dvd_mul_left 15 q)).trans c.property.2) (by decide : 4 % 15 = 4)
  have hn3 : n % 3 = 1 := by omega
  have hn5 : n % 5 = 4 := by omega
  refine ⟨n, hn, hn3, hnq, hn5, ?_⟩
  intro i
  have hκ5 : p.kappa i % 5 = 1 := by
    have h := kappa_mod_fifteen (p.mod_three i) (p.mod_aux i)
    omega
  have hfive : 5 ∣ p.kappa i * n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    simp [Nat.add_mod, Nat.mul_mod, hκ5, hn5]
  have hdi : d i ∣ p.kappa i * n + 1 := by
    have h : Nat.ModEq (d i) n (a i) := hnmods i
    exact Nat.dvd_of_mod_eq_zero (Eq.trans ((h.mul_left (p.kappa i)).add_right 1) (ha i))
  have hcop : (5 : Nat).Coprime (d i) :=
    (Nat.Coprime.coprime_dvd_right (by decide : 5 ∣ 15)
      (coprime_of_remainder_one (crtFactor_mod_fifteen q (p.kappa i)))).symm
  exact hcop.mul_dvd_of_dvd_of_dvd hfive hdi

theorem exists_graph_order_with_units {q N : Nat} (hq : 0 < q) (hq15 : q.Coprime 15)
    (p : ParameterFamily q N) (B : Nat) :
    ∃ n : Nat, B < n ∧ n % 3 = 1 ∧ q ∣ n ∧ n % 5 = 4 ∧
      ∀ i, 5 * crtFactor q (p.kappa i) ∣ p.kappa i * n + 1 ∧
        (5 * crtFactor q (p.kappa i)).Coprime n := by
  obtain ⟨n, hn, hn3, hnq, hn5, ha⟩ := exists_graph_order hq hq15 p B
  exact ⟨n, hn, hn3, hnq, hn5, fun i => ⟨ha i, coprime_of_dvd_mul_add_one (ha i)⟩⟩

def ParameterFamily.period {q N : Nat} (p : ParameterFamily q N) : Nat :=
  15 * ∏ i : Fin N, crtFactor q (p.kappa i)

def ParameterFamily.orientation {q N : Nat} (p : ParameterFamily q N) : Fin (N + 1) → Nat :=
  Fin.cons 1 (fun i => 5 * crtFactor q (p.kappa i))

theorem parameter_period_pos {q N : Nat} (p : ParameterFamily q N) : 0 < p.period := by
  exact Nat.mul_pos (by decide) (Finset.prod_pos (fun i _ => crtFactor_pos q (p.kappa i)))

theorem orientation_pos {q N : Nat} (p : ParameterFamily q N) (i : Fin (N + 1)) :
    0 < p.orientation i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Nat.zero_lt_one
  · exact Nat.mul_pos (by decide) (crtFactor_pos q (p.kappa j))

theorem orientation_dvd_period {q N : Nat} (p : ParameterFamily q N) (i : Fin (N + 1)) :
    p.orientation i ∣ p.period := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact one_dvd _
  · obtain ⟨v, hv⟩ := Finset.dvd_prod_of_mem (fun j : Fin N => crtFactor q (p.kappa j))
      (Finset.mem_univ j)
    refine ⟨3 * v, ?_⟩
    change 15 * (∏ j : Fin N, crtFactor q (p.kappa j)) = (5 * crtFactor q (p.kappa j)) * (3 * v)
    rw [hv]
    ring

theorem orientation_mod_three {q N : Nat} (p : ParameterFamily q N) (i : Fin N) :
    p.orientation i.succ % 3 = 2 := by
  have h : crtFactor q (p.kappa i) % 3 = 1 := by
    have h := crtFactor_mod_fifteen q (p.kappa i)
    omega
  change (5 * crtFactor q (p.kappa i)) % 3 = 2
  simp [Nat.mul_mod, h]

structure CyclicIntegerData (r : Nat) where
  t : Nat
  gap_lower : r ≤ t
  gap_upper : t ≤ r + 1
  gap_coprime : (3 * t + 1).Coprime 15
  family : ParameterFamily (3 * t + 1) (3 * t)
  n : Nat
  large_order : 1000 * (r + 1) * (3 * t + 1) * family.period ^ 2 < n
  order_three : n % 3 = 1
  gap_divides : 3 * t + 1 ∣ n
  order_five : n % 5 = 4
  inverse_congruence : ∀ i, 5 * crtFactor (3 * t + 1) (family.kappa i) ∣ family.kappa i * n + 1
  direction_coprime : ∀ i, (5 * crtFactor (3 * t + 1) (family.kappa i)).Coprime n

theorem exists_cyclic_integer_data (r : Nat) : Nonempty (CyclicIntegerData r) := by
  obtain ⟨t, hrt, htr, hq15⟩ := exists_gap_parameter r
  obtain ⟨p⟩ := exists_parameter_family (3 * t + 1) (by omega) (3 * t)
  obtain ⟨n, hn, hn3, hnq, hn5, hi⟩ := exists_graph_order_with_units (by omega) hq15 p
    (1000 * (r + 1) * (3 * t + 1) * p.period ^ 2)
  exact ⟨{
    t := t
    gap_lower := hrt
    gap_upper := htr
    gap_coprime := hq15
    family := p
    n := n
    large_order := hn
    order_three := hn3
    gap_divides := hnq
    order_five := hn5
    inverse_congruence := fun i => (hi i).1
    direction_coprime := fun i => (hi i).2
  }⟩

theorem cyclic_data_period_lt_order {r : Nat} (p : CyclicIntegerData r) : p.family.period < p.n := by
  have hP : p.family.period ≤ p.family.period ^ 2 := Nat.le_self_pow (by decide) _
  have hC : 0 < 1000 * (r + 1) * (3 * p.t + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact lt_of_le_of_lt (hP.trans (Nat.le_mul_of_pos_left _ hC)) p.large_order

theorem cyclic_data_order_pos {r : Nat} (p : CyclicIntegerData r) : 0 < p.n :=
  (parameter_period_pos p.family).trans (cyclic_data_period_lt_order p)

theorem cyclic_data_orientation_lt_order {r : Nat} (p : CyclicIntegerData r)
    (i : Fin (3 * p.t + 1)) : p.family.orientation i < p.n :=
  lt_of_le_of_lt (Nat.le_of_dvd (parameter_period_pos p.family) (orientation_dvd_period p.family i))
    (cyclic_data_period_lt_order p)

theorem cyclic_data_orientation_coprime {r : Nat} (p : CyclicIntegerData r)
    (i : Fin (3 * p.t + 1)) : (p.family.orientation i).Coprime p.n := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Nat.coprime_one_left _
  · exact p.direction_coprime j

def CyclicIntegerData.unitDirection {r : Nat} (p : CyclicIntegerData r)
    (i : ZMod (3 * p.t + 1)) : (ZMod p.n)ˣ :=
  ZMod.unitOfCoprime (p.family.orientation ⟨i.val, ZMod.val_lt i⟩)
    (cyclic_data_orientation_coprime p _)

theorem cyclic_data_unitDirection_val {r : Nat} (p : CyclicIntegerData r)
    (i : ZMod (3 * p.t + 1)) :
    ((p.unitDirection i : (ZMod p.n)ˣ) : ZMod p.n).val =
      p.family.orientation ⟨i.val, ZMod.val_lt i⟩ := by
  let : NeZero p.n := ⟨Nat.ne_of_gt (cyclic_data_order_pos p)⟩
  change (p.family.orientation ⟨i.val, ZMod.val_lt i⟩ : ZMod p.n).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (cyclic_data_orientation_lt_order p _)]

theorem coordinate_numerator_dvd {a κ n s : Nat} (h : a ∣ κ * n + 1) :
    a ∣ s + (κ * s % a) * n := by
  have he : Nat.ModEq a (κ * s % a) (κ * s) := Nat.mod_modEq _ _
  have he' := (he.mul_right n).add_left s
  have hid : s + (κ * s) * n = s * (κ * n + 1) := by ring
  rw [hid] at he'
  exact Nat.dvd_of_mod_eq_zero
    (Eq.trans he' (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h s)))

theorem normalized_coordinate_formula {a κ n s : Nat} (hn : 0 < n) (ha : 0 < a)
    (hs : s < n) (h : a ∣ κ * n + 1) :
    ((a : ZMod n)⁻¹ * (s : ZMod n)).val = (s + (κ * s % a) * n) / a := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e := κ * s % a
  let R := (s + e * n) / a
  have hR : a * R = s + e * n := Nat.mul_div_cancel' (coordinate_numerator_dvd h)
  have he : e < a := Nat.mod_lt _ ha
  have hRlt : R < n := by
    have hsize : s + e * n < a * n := by nlinarith
    nlinarith
  have hc : a.Coprime n := coprime_of_dvd_mul_add_one h
  have hz : (a : ZMod n) * (R : ZMod n) = (s : ZMod n) := by
    rw [← Nat.cast_mul, hR]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  have hinv : (a : ZMod n)⁻¹ * (a : ZMod n) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one a hc
  have hval : (a : ZMod n)⁻¹ * (s : ZMod n) = (R : ZMod n) := by
    rw [← hz, ← mul_assoc, hinv, one_mul]
  rw [hval, ZMod.val_natCast, Nat.mod_eq_of_lt hRlt]

theorem normalized_coordinate_mul {a κ n s : Nat} (hn : 0 < n) (ha : 0 < a)
    (hs : s < n) (h : a ∣ κ * n + 1) :
    a * ((a : ZMod n)⁻¹ * (s : ZMod n)).val = s + (κ * s % a) * n := by
  rw [normalized_coordinate_formula hn ha hs h]
  exact Nat.mul_div_cancel' (coordinate_numerator_dvd h)

theorem normalized_coordinate_mod_three {a κ n s : Nat} (hn : 0 < n) (ha : 0 < a)
    (hs : s < n) (h : a ∣ κ * n + 1) (ha3 : a % 3 = 2) (hn3 : n % 3 = 1)
    (hs3 : s % 3 = 2) (he3 : (κ * s % a) % 3 = 2) :
    ((a : ZMod n)⁻¹ * (s : ZMod n)).val % 3 = 2 := by
  have he := congrArg (fun x : Nat => x % 3) (normalized_coordinate_mul hn ha hs h)
  rw [Nat.mul_mod a _ 3, ha3, Nat.add_mod s _ 3, hs3,
    Nat.mul_mod (κ * s % a) n 3, he3, hn3] at he
  omega

theorem crtFactor_sub_kappa {q κ : Nat} (hq : 0 < q) (hk : 1 ≤ κ) :
    crtFactor q κ - κ = (30 * q - 1) * (κ - 1) := by
  have hD : 30 * q = (30 * q - 1) + 1 := by omega
  unfold crtFactor
  rw [hD, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.sub_add_cancel hk,
    Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem orientation_cross_identity {q κ μ : Nat} (hq : 0 < q) (hk : 1 ≤ κ) (hm : 1 ≤ μ) :
    (5 * crtFactor q κ) * μ = (5 * crtFactor q μ) * (κ - 1) +
      (5 * μ + 5 * (crtFactor q κ - κ)) := by
  rw [crtFactor_sub_kappa hq hk]
  have hD : (30 * q - 1) + 1 = 30 * q := by omega
  have hμ : (μ - 1) + 1 = μ := by omega
  have hD' := congrArg (fun x => 5 * (κ - 1) * x) hD
  have hμ' := congrArg (fun x => 5 * (30 * q) * (κ - 1) * x) hμ
  unfold crtFactor
  nlinarith only [hD', hμ']

theorem kappa_short_bound {q κ : Nat} (hq : 0 < q) (hk : 6 ≤ κ) :
    40 * q * κ < 5 * crtFactor q κ := by
  have he := crtFactor_add (κ := κ) hq (by omega)
  have hD : (30 * q - 1) + 1 = 30 * q := by omega
  have hκq := Nat.mul_le_mul_left q hk
  nlinarith

theorem forward_residual {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    {i j : Fin N} (hij : i < j) :
    (p.orientation i.succ * p.kappa j) % p.orientation j.succ =
      5 * p.kappa j + 5 * (crtFactor q (p.kappa i) - p.kappa i) ∧
    4 * q * ((p.orientation i.succ * p.kappa j) % p.orientation j.succ) <
      p.orientation j.succ := by
  let E := 5 * p.kappa j + 5 * (crtFactor q (p.kappa i) - p.kappa i)
  have hE : E ≤ 5 * p.kappa j + p.orientation i.succ := by
    change 5 * p.kappa j + 5 * (crtFactor q (p.kappa i) - p.kappa i) ≤
      5 * p.kappa j + 5 * crtFactor q (p.kappa i)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.sub_le _ _)) _
  have hκ : 40 * q * p.kappa j < p.orientation j.succ := kappa_short_bound hq (p.large j)
  have hsep : 10 * q * p.orientation i.succ < p.orientation j.succ := p.separated i j hij
  have hsmall : 4 * q * E < p.orientation j.succ := by
    nlinarith [Nat.mul_le_mul_left (8 * q) hE]
  have hElt : E < p.orientation j.succ :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < 4 * q)) hsmall
  have he : p.orientation i.succ * p.kappa j =
      p.orientation j.succ * (p.kappa i - 1) + E :=
    orientation_cross_identity (κ := p.kappa i) (μ := p.kappa j) hq
      (by have h := p.large i; omega) (by have h := p.large j; omega)
  have hmod : (p.orientation i.succ * p.kappa j) % p.orientation j.succ = E := by
    rw [he]
    simp [Nat.mod_eq_of_lt hElt]
  exact ⟨hmod, by rw [hmod]; exact hsmall⟩

theorem reverse_residual {q N : Nat} (p : ParameterFamily q N)
    {i j : Fin N} (hji : j < i) :
    (p.orientation i.succ * p.kappa j) % p.orientation j.succ = 5 := by
  change ((5 * crtFactor q (p.kappa i)) * p.kappa j) % (5 * crtFactor q (p.kappa j)) = 5
  rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_comm (crtFactor q (p.kappa i)) (p.kappa j),
    p.cross j i hji, Nat.mul_one]

theorem positive_residual_mod_three {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    {i j : Fin N} (hij : i ≠ j) :
    ((p.orientation i.succ * p.kappa j) % p.orientation j.succ) % 3 = 2 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [(forward_residual hq p hlt).1]
    have hd : crtFactor q (p.kappa i) % 3 = 1 := by
      have h := crtFactor_mod_fifteen q (p.kappa i)
      omega
    have hki := p.mod_three i
    have hkj := p.mod_three j
    have hle := crtFactor_ge_kappa (κ := p.kappa i) hq (by have h := p.large i; omega)
    have hsub : (crtFactor q (p.kappa i) - p.kappa i) % 3 = 1 := by omega
    simp [Nat.add_mod, Nat.mul_mod, hkj, hsub]
  · rw [reverse_residual p hgt]

theorem positive_residual_short {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    {i j : Fin N} (hij : i ≠ j) :
    q * ((p.orientation i.succ * p.kappa j) % p.orientation j.succ) < p.orientation j.succ := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := (forward_residual hq p hlt).2
    nlinarith
  · rw [reverse_residual p hgt]
    have h : 10 * q < p.orientation j.succ := p.start j
    omega

theorem normalized_coordinate_short {a κ n s q : Nat} (hn : 0 < n) (ha : 0 < a)
    (hs : s < n) (h : a ∣ κ * n + 1) (hqs : q * s < n)
    (he : q * (κ * s % a) < a) :
    q * ((a : ZMod n)⁻¹ * (s : ZMod n)).val < n := by
  have hR := congrArg (fun x => q * x) (normalized_coordinate_mul hn ha hs h)
  have he' := Nat.mul_le_mul_right n (Nat.succ_le_of_lt he)
  apply lt_of_not_ge
  intro hle
  have hm := Nat.mul_le_mul_left a hle
  nlinarith only [hqs, hR, he', hm]

theorem normalized_coordinate_mod_three_of_phase {a κ n s : Nat} (hn : 0 < n) (ha : 0 < a)
    (hs : s < n) (h : a ∣ κ * n + 1) (ha3 : a % 3 = 2) (hn3 : n % 3 = 1)
    (hphase : (s + (κ * s % a)) % 3 = 1) :
    ((a : ZMod n)⁻¹ * (s : ZMod n)).val % 3 = 2 := by
  have he := congrArg (fun x : Nat => x % 3) (normalized_coordinate_mul hn ha hs h)
  rw [Nat.mul_mod a _ 3, ha3, Nat.add_mod s _ 3,
    Nat.mul_mod (κ * s % a) n 3, hn3, Nat.mul_one] at he
  simp only [Nat.mod_mod] at he
  rw [Nat.add_mod] at hphase
  rw [hphase] at he
  omega

theorem cyclic_data_gap_period_lt_order {r : Nat} (p : CyclicIntegerData r) :
    (3 * p.t + 1) * p.family.period < p.n := by
  have hP : p.family.period ≤ p.family.period ^ 2 := Nat.le_self_pow (by decide) _
  have hC : 0 < 1000 * (r + 1) := by omega
  apply lt_of_le_of_lt ?_ p.large_order
  calc
    (3 * p.t + 1) * p.family.period ≤ (3 * p.t + 1) * p.family.period ^ 2 :=
      Nat.mul_le_mul_left _ hP
    _ ≤ (1000 * (r + 1)) * ((3 * p.t + 1) * p.family.period ^ 2) :=
      Nat.le_mul_of_pos_left _ hC
    _ = 1000 * (r + 1) * (3 * p.t + 1) * p.family.period ^ 2 := by ring

theorem cyclic_data_gap_lt_order {r : Nat} (p : CyclicIntegerData r) : 3 * p.t + 1 < p.n :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (parameter_period_pos p.family))
    (cyclic_data_gap_period_lt_order p)

theorem cyclic_data_orientation_short {r : Nat} (p : CyclicIntegerData r)
    (i : Fin (3 * p.t + 1)) : (3 * p.t + 1) * p.family.orientation i < p.n := by
  have hi := Nat.le_of_dvd (parameter_period_pos p.family) (orientation_dvd_period p.family i)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) (cyclic_data_gap_period_lt_order p)

theorem cyclic_data_natural_ratios {r : Nat} (p : CyclicIntegerData r)
    (i j : Fin (3 * p.t + 1)) (hij : i ≠ j) :
    (3 * p.t + 1) * (((p.family.orientation i : Nat) : ZMod p.n)⁻¹ *
      ((p.family.orientation j : Nat) : ZMod p.n)).val < p.n ∧
    ((((p.family.orientation i : Nat) : ZMod p.n)⁻¹ *
      ((p.family.orientation j : Nat) : ZMod p.n)).val) % 3 = 2 := by
  let : NeZero p.n := ⟨Nat.ne_of_gt (cyclic_data_order_pos p)⟩
  have hn := cyclic_data_order_pos p
  have hq : 0 < 3 * p.t + 1 := by omega
  have hz : p.family.orientation (0 : Fin (3 * p.t + 1)) = 1 := by
    simp [ParameterFamily.orientation]
  revert hij
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · intro h
      exact False.elim (h rfl)
    · intro _
      have hv : (((p.family.orientation 0 : Nat) : ZMod p.n)⁻¹ *
          ((p.family.orientation j'.succ : Nat) : ZMod p.n)).val = p.family.orientation j'.succ := by
        rw [hz, Nat.cast_one, ZMod.inv_one, one_mul, ZMod.val_natCast,
          Nat.mod_eq_of_lt (cyclic_data_orientation_lt_order p _)]
      rw [hv]
      exact ⟨cyclic_data_orientation_short p _, orientation_mod_three p.family j'⟩
  · refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      rw [hz]
      have hκ : (3 * p.t + 1) * p.family.kappa i' < p.family.orientation i'.succ := by
        have h := kappa_short_bound hq (p.family.large i')
        change 40 * (3 * p.t + 1) * p.family.kappa i' < p.family.orientation i'.succ at h
        nlinarith
      have hκlt : p.family.kappa i' < p.family.orientation i'.succ :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hq) hκ
      have he : (p.family.kappa i' * 1) % p.family.orientation i'.succ = p.family.kappa i' := by
        rw [Nat.mul_one, Nat.mod_eq_of_lt hκlt]
      have hs : 1 < p.n := by have h := cyclic_data_gap_lt_order p; omega
      have hqs : (3 * p.t + 1) * 1 < p.n := by simpa only [Nat.mul_one] using cyclic_data_gap_lt_order p
      have hphase : (1 + (p.family.kappa i' * 1 % p.family.orientation i'.succ)) % 3 = 1 := by
        rw [he, Nat.add_mod, p.family.mod_three i']
      exact ⟨normalized_coordinate_short hn (orientation_pos p.family i'.succ) hs
          (p.inverse_congruence i') hqs (by rw [he]; exact hκ),
        normalized_coordinate_mod_three_of_phase hn (orientation_pos p.family i'.succ) hs
          (p.inverse_congruence i') (orientation_mod_three p.family i') p.order_three hphase⟩
    · intro h
      have hne : j' ≠ i' := by
        intro he
        exact h (congrArg Fin.succ he.symm)
      have heShort : (3 * p.t + 1) * (p.family.kappa i' * p.family.orientation j'.succ %
          p.family.orientation i'.succ) < p.family.orientation i'.succ := by
        rw [Nat.mul_comm (p.family.kappa i') (p.family.orientation j'.succ)]
        exact positive_residual_short hq p.family hne
      have heThree : (p.family.kappa i' * p.family.orientation j'.succ %
          p.family.orientation i'.succ) % 3 = 2 := by
        rw [Nat.mul_comm (p.family.kappa i') (p.family.orientation j'.succ)]
        exact positive_residual_mod_three hq p.family hne
      exact ⟨normalized_coordinate_short hn (orientation_pos p.family i'.succ)
          (cyclic_data_orientation_lt_order p j'.succ) (p.inverse_congruence i')
          (cyclic_data_orientation_short p j'.succ) heShort,
        normalized_coordinate_mod_three hn (orientation_pos p.family i'.succ)
          (cyclic_data_orientation_lt_order p j'.succ) (p.inverse_congruence i')
          (orientation_mod_three p.family i') p.order_three
          (orientation_mod_three p.family j') heThree⟩

theorem cyclic_data_shortCompatible {r : Nat} (p : CyclicIntegerData r) :
    ShortCompatible (3 * p.t + 1) p.unitDirection := by
  intro i j hij
  have hidx : (⟨i.val, ZMod.val_lt i⟩ : Fin (3 * p.t + 1)) ≠ ⟨j.val, ZMod.val_lt j⟩ := by
    intro he
    exact hij (ZMod.val_injective _ (congrArg Fin.val he))
  exact cyclic_data_natural_ratios p _ _ hidx

def ParameterFamily.GenericResidue {q N : Nat} (p : ParameterFamily q N) (s : Nat) : Prop :=
  s % 3 = 2 ∧ ∀ i, (p.kappa i * s % p.orientation i.succ) % 3 = 2

theorem three_dvd_parameter_period {q N : Nat} (p : ParameterFamily q N) : 3 ∣ p.period := by
  refine ⟨5 * ∏ i : Fin N, crtFactor q (p.kappa i), ?_⟩
  unfold ParameterFamily.period
  ring

theorem five_dvd_parameter_period {q N : Nat} (p : ParameterFamily q N) : 5 ∣ p.period := by
  refine ⟨3 * ∏ i : Fin N, crtFactor q (p.kappa i), ?_⟩
  unfold ParameterFamily.period
  ring

theorem genericResidue_modEq {q N : Nat} (p : ParameterFamily q N) {s z : Nat}
    (he : Nat.ModEq p.period s z) : p.GenericResidue s ↔ p.GenericResidue z := by
  have h₃ : s % 3 = z % 3 := he.of_dvd (three_dvd_parameter_period p)
  have hc : ∀ i, p.kappa i * s % p.orientation i.succ =
      p.kappa i * z % p.orientation i.succ := fun i =>
    (he.of_dvd (orientation_dvd_period p i.succ)).mul_left (p.kappa i)
  constructor
  · intro hs
    exact ⟨h₃.symm.trans hs.1, fun i => by rw [← hc i]; exact hs.2 i⟩
  · intro hz
    exact ⟨h₃.trans hz.1, fun i => by rw [hc i]; exact hz.2 i⟩

theorem genericResidue_mod_period {q N : Nat} (p : ParameterFamily q N) (s : Nat) :
    p.GenericResidue (s % p.period) ↔ p.GenericResidue s :=
  genericResidue_modEq p (Nat.mod_modEq _ _)

theorem cyclic_data_generic_coordinates {r : Nat} (p : CyclicIntegerData r)
    {s : Nat} (hs : s < p.n) (hgen : p.family.GenericResidue s)
    (i : Fin (3 * p.t + 1)) :
    (((p.family.orientation i : Nat) : ZMod p.n)⁻¹ * (s : ZMod p.n)).val % 3 = 2 := by
  let : NeZero p.n := ⟨Nat.ne_of_gt (cyclic_data_order_pos p)⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · have hz : p.family.orientation (0 : Fin (3 * p.t + 1)) = 1 := by
      simp [ParameterFamily.orientation]
    rw [hz, Nat.cast_one, ZMod.inv_one, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hs]
    exact hgen.1
  · exact normalized_coordinate_mod_three (cyclic_data_order_pos p)
      (orientation_pos p.family j.succ) hs (p.inverse_congruence j)
      (orientation_mod_three p.family j) p.order_three hgen.1 (hgen.2 j)

theorem cyclic_data_generic_unit_coordinates {r : Nat} (p : CyclicIntegerData r)
    {s : Nat} (hs : s < p.n) (hgen : p.family.GenericResidue s)
    (i : ZMod (3 * p.t + 1)) :
    ((↑(p.unitDirection i)⁻¹ : ZMod p.n) * (s : ZMod p.n)).val % 3 = 2 :=
  cyclic_data_generic_coordinates p hs hgen ⟨i.val, ZMod.val_lt i⟩

theorem exists_prescribed_coordinates {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (E : Fin N → Nat) (z : Nat) (hE : ∀ i, E i < p.orientation i.succ)
    (hE5 : ∀ i, E i % 5 = z % 5) (B : Nat) :
    ∃ s : Nat, B < s ∧ s % 3 = 2 ∧ s % 5 = z % 5 ∧
      ∀ i, p.kappa i * s % p.orientation i.succ = E i := by
  classical
  let d := fun i => crtFactor q (p.kappa i)
  have hd : ∀ i, 1 < d i := by
    intro i
    change 1 < crtFactor q (p.kappa i)
    have h := crtFactor_ge_kappa (κ := p.kappa i) hq (by have h := p.large i; omega)
    have hi := p.large i
    omega
  have hk : ∀ i, (p.kappa i).Coprime (d i) := fun i =>
    kappa_coprime_crtFactor hq (by have h := p.large i; omega) (p.mod_aux i)
  choose v hv using fun i => exists_inverse_residue (hd i) (hk i)
  let a := fun i => v i * E i
  let c := Nat.chineseRemainder (by decide : (3 : Nat).Coprime 5) 2 z
  obtain ⟨s, hs, hsbase, hsmods⟩ := exists_large_crt_with_base 15 c.val (by decide) d a
    (fun i => by have h := hd i; omega) p.coprime
    (fun i => coprime_of_remainder_one (crtFactor_mod_fifteen q (p.kappa i))) B
  have hbase : Nat.ModEq 15 s c.val := hsbase
  have hs3 : s % 3 = 2 := (hbase.of_dvd (by decide : 3 ∣ 15)).trans c.property.1
  have hs5 : s % 5 = z % 5 := (hbase.of_dvd (by decide : 5 ∣ 15)).trans c.property.2
  refine ⟨s, hs, hs3, hs5, ?_⟩
  intro i
  have hv' : Nat.ModEq (d i) (p.kappa i * v i) 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hd i)] using hv i
  have hm : Nat.ModEq (d i) s (a i) := hsmods i
  have hdi : Nat.ModEq (d i) (p.kappa i * s) (E i) := by
    calc
      p.kappa i * s ≡ p.kappa i * a i [MOD d i] := hm.mul_left _
      _ = (p.kappa i * v i) * E i := by dsimp [a]; ring
      _ ≡ 1 * E i [MOD d i] := hv'.mul_right _
      _ = E i := one_mul _
  have hκ5 : p.kappa i % 5 = 1 := by
    have h := kappa_mod_fifteen (p.mod_three i) (p.mod_aux i)
    omega
  have h5 : Nat.ModEq 5 (p.kappa i * s) (E i) := by
    simp [Nat.ModEq, Nat.mul_mod, hκ5, hs5, hE5 i]
  have hcop : (5 : Nat).Coprime (d i) :=
    (Nat.Coprime.coprime_dvd_right (by decide : 5 ∣ 15)
      (coprime_of_remainder_one (crtFactor_mod_fifteen q (p.kappa i)))).symm
  have he : Nat.ModEq (5 * d i) (p.kappa i * s) (E i) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h5, hdi⟩
  exact Eq.trans he (Nat.mod_eq_of_lt (hE i))

theorem exists_generic_with_coordinates {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (E : Fin N → Nat) (z : Nat) (hE : ∀ i, E i < p.orientation i.succ)
    (hE5 : ∀ i, E i % 5 = z % 5) (hE3 : ∀ i, E i % 3 = 2) (B : Nat) :
    ∃ s : Nat, B < s ∧ p.GenericResidue s ∧ s % 5 = z % 5 ∧
      ∀ i, p.kappa i * s % p.orientation i.succ = E i := by
  obtain ⟨s, hs, hs3, hs5, hc⟩ := exists_prescribed_coordinates hq p E z hE hE5 B
  exact ⟨s, hs, ⟨hs3, fun i => by rw [hc i]; exact hE3 i⟩, hs5, hc⟩

theorem orientation_gt_hundred {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (i : Fin N) : 100 < p.orientation i.succ := by
  have h := kappa_short_bound hq (p.large i)
  change 40 * q * p.kappa i < p.orientation i.succ at h
  have hκq := Nat.mul_le_mul_left (p.kappa i) (show 1 ≤ q by omega)
  have hk := p.large i
  nlinarith

theorem generic_residue_in_each_block {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (h : Fin 5) : ∃ ρ : Nat, ρ < p.period ∧ p.GenericResidue ρ ∧ ρ % 5 = (2 + 3 * h.val) % 5 := by
  let E : Fin N → Nat := fun _ => 2 + 3 * h.val
  have hE : ∀ i, E i < p.orientation i.succ := by
    intro i
    have hi := orientation_gt_hundred hq p i
    have hh := h.isLt
    dsimp [E]
    omega
  obtain ⟨s, _, hs, hs5, _⟩ := exists_generic_with_coordinates hq p E (2 + 3 * h.val) hE
    (fun _ => rfl) (fun _ => by dsimp [E]; omega) 0
  refine ⟨s % p.period, Nat.mod_lt _ (parameter_period_pos p),
    (genericResidue_mod_period p s).mpr hs, ?_⟩
  rw [Nat.mod_mod_of_dvd s (five_dvd_parameter_period p)]
  exact hs5

def gridBound (d : Nat) (h : Fin 5) : Nat :=
  if h.val = 0 then (d - 1) / 3 else (d - 1) / 3 - 1

theorem grid_coordinate_range {d y : Nat} (hd : 1 < d) (hd15 : d % 15 = 1) (h : Fin 5) :
    2 + 3 * h.val + 15 * y < 5 * d ↔ y ≤ gridBound d h := by
  have hh := h.isLt
  unfold gridBound
  split_ifs with hz <;> omega

theorem exists_generic_grid_class {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (h : Fin 5) (y : Fin N → Nat) (hy : ∀ i, y i ≤ gridBound (crtFactor q (p.kappa i)) h) :
    ∃ ρ : Nat, ρ < p.period ∧ p.GenericResidue ρ ∧ ρ % 5 = (2 + 3 * h.val) % 5 ∧
      ∀ i, p.kappa i * ρ % p.orientation i.succ = 2 + 3 * h.val + 15 * y i := by
  let E := fun i => 2 + 3 * h.val + 15 * y i
  have hE : ∀ i, E i < p.orientation i.succ := by
    intro i
    have hd : 1 < crtFactor q (p.kappa i) := by
      have hg := crtFactor_ge_kappa (κ := p.kappa i) hq (by have h := p.large i; omega)
      have hi := p.large i
      omega
    exact (grid_coordinate_range hd (crtFactor_mod_fifteen q (p.kappa i)) h).mpr (hy i)
  obtain ⟨s, _, hs, hs5, hc⟩ := exists_generic_with_coordinates hq p E (2 + 3 * h.val) hE
    (fun i => by dsimp [E]; omega) (fun i => by dsimp [E]; omega) 0
  refine ⟨s % p.period, Nat.mod_lt _ (parameter_period_pos p),
    (genericResidue_mod_period p s).mpr hs, ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd s (five_dvd_parameter_period p)]
    exact hs5
  · intro i
    have hm := (Nat.mod_modEq s p.period).of_dvd (orientation_dvd_period p i.succ)
    exact Eq.trans (hm.mul_left (p.kappa i)) (hc i)

theorem generic_residue_avoids_class {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N) (x : Nat) :
    ∃ ρ : Nat, ρ < p.period ∧ p.GenericResidue ρ ∧ ρ ≠ x := by
  obtain ⟨s, hs, hsg, hs5⟩ := generic_residue_in_each_block hq p (0 : Fin 5)
  obtain ⟨z, hz, hzg, hz5⟩ := generic_residue_in_each_block hq p (1 : Fin 5)
  have hsz : s ≠ z := by
    norm_num at hs5 hz5
    omega
  by_cases hx : s = x
  · exact ⟨z, hz, hzg, fun he => hsz (hx.trans he.symm)⟩
  · exact ⟨s, hs, hsg, hx⟩

theorem modEq_finset_product {I : Type*} (F : Finset I) (m : I → Nat)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j))) {s z : Nat}
    (hmods : ∀ i ∈ F, Nat.ModEq (m i) s z) : Nat.ModEq (∏ i ∈ F, m i) s z := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert i F hi ih =>
    rw [Finset.prod_insert hi]
    have hc : (m i).Coprime (∏ j ∈ F, m j) := Nat.Coprime.prod_right (fun j hj =>
      hcop (fun he => hi (he ▸ hj)))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hmods i (Finset.mem_insert_self _ _), ih (fun j hj => hmods j (Finset.mem_insert_of_mem hj))⟩

theorem parameter_coordinates_determine_class {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) {s z : Nat} (h3 : Nat.ModEq 3 s z) (h5 : Nat.ModEq 5 s z)
    (hc : ∀ i, p.kappa i * s % p.orientation i.succ = p.kappa i * z % p.orientation i.succ) :
    Nat.ModEq p.period s z := by
  let d := fun i => crtFactor q (p.kappa i)
  have hd : ∀ i, Nat.ModEq (d i) s z := by
    intro i
    have hκ := kappa_coprime_crtFactor (κ := p.kappa i) hq (by have h := p.large i; omega)
      (p.mod_aux i)
    have he : Nat.ModEq (5 * d i) (p.kappa i * s) (p.kappa i * z) := hc i
    exact Nat.ModEq.cancel_left_of_coprime hκ.symm (he.of_dvd (dvd_mul_left (d i) 5))
  have hprod : Nat.ModEq (∏ i : Fin N, d i) s z :=
    modEq_finset_product Finset.univ d p.coprime (fun i _ => hd i)
  have h15 : Nat.ModEq 15 s z :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (3 : Nat).Coprime 5)).mp ⟨h3, h5⟩
  have hcop : (15 : Nat).Coprime (∏ i : Fin N, d i) := Nat.Coprime.prod_right (fun i _ =>
    (coprime_of_remainder_one (crtFactor_mod_fifteen q (p.kappa i))).symm)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h15, hprod⟩

/-- A finite witness in the representation required by the parent reduction. -/


theorem exists_fin_value_outside {A : Type*} [DecidableEq A] {M : Nat}
    (f : Fin (M + 1) → A) (hf : Function.Injective f) (F : Finset A) (hF : F.card ≤ M) :
    ∃ i, f i ∉ F := by
  classical
  by_contra h
  have hsub : Finset.univ.image f ⊆ F := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    by_contra hi
    exact h ⟨i, hi⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem exists_progression_point_avoiding {L : Nat} (hL : 0 < L) (ρ A M : Nat)
    (F : Finset Nat) (hF : F.card ≤ M) :
    ∃ s : Nat, A < s ∧ s < A + (M + 2) * L ∧ s % L = ρ % L ∧ s ∉ F := by
  let b := ρ % L + L * (A / L + 1)
  let f : Fin (M + 1) → Nat := fun i => b + i.val * L
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    dsimp [f] at hij
    nlinarith
  obtain ⟨i, hi⟩ := exists_fin_value_outside f hf F hF
  have hA := Nat.mod_add_div A L
  have hAm := Nat.mod_lt A hL
  have hρ := Nat.mod_lt ρ hL
  have hii := i.isLt
  have himul := Nat.mul_le_mul_right L (show i.val ≤ M by omega)
  refine ⟨f i, ?_, ?_, ?_, hi⟩
  · dsimp [f, b]
    nlinarith only [hA, hAm, Nat.zero_le (ρ % L), Nat.zero_le (i.val * L)]
  · dsimp [f, b]
    nlinarith only [hA, hρ, himul, Nat.zero_le (A % L)]
  · simp [f, b, Nat.add_mod]

theorem split_three_residue_coordinates {a M : Nat} (ha : 100 < a)
    (hlo : a < M) (hhi : M < 2 * a) (hM : M % 3 = 0) :
    ∃ E T : Nat, E % 15 = 2 ∧ 0 < E ∧ E < a ∧ 0 < T ∧ T < a ∧ T % 3 = 2 ∧
      E + E + T = M := by
  let E := 2 + 15 * ((M / 3 - 2) / 15)
  have hQ := Nat.mod_add_div M 3
  rw [hM, Nat.zero_add] at hQ
  have hdiv := Nat.mod_add_div (M / 3 - 2) 15
  have hmod := Nat.mod_lt (M / 3 - 2) (by decide : 0 < 15)
  refine ⟨E, M - 2 * E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [E] <;> omega

theorem fifteen_le_parameter_period {q N : Nat} (p : ParameterFamily q N) : 15 ≤ p.period :=
  Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun i _ => crtFactor_pos q (p.kappa i)))

theorem cyclic_data_twice_period_lt_order {r : Nat} (p : CyclicIntegerData r) :
    2 * p.family.period < p.n := by
  have hp := fifteen_le_parameter_period p.family
  have hP : 2 * p.family.period ≤ p.family.period ^ 2 := by nlinarith
  have hC : 0 < 1000 * (r + 1) * (3 * p.t + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact lt_of_le_of_lt (hP.trans (Nat.le_mul_of_pos_left _ hC)) p.large_order

theorem cyclic_data_order_gt_two {r : Nat} (p : CyclicIntegerData r) : 2 < p.n := by
  have h := cyclic_data_twice_period_lt_order p
  have hp := fifteen_le_parameter_period p.family
  omega

theorem cyclic_data_orientation_half {r : Nat} (p : CyclicIntegerData r)
    (i : Fin (3 * p.t + 1)) : 2 * p.family.orientation i < p.n :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (Nat.le_of_dvd (parameter_period_pos p.family) (orientation_dvd_period p.family i)))
    (cyclic_data_twice_period_lt_order p)

theorem cyclic_data_unitDirection_of_fin {r : Nat} (p : CyclicIntegerData r)
    (i : Fin (3 * p.t + 1)) :
    p.unitDirection (i.val : ZMod (3 * p.t + 1)) =
      ZMod.unitOfCoprime (p.family.orientation i) (cyclic_data_orientation_coprime p i) := by
  unfold CyclicIntegerData.unitDirection
  have he : (⟨(i.val : ZMod (3 * p.t + 1)).val, ZMod.val_lt _⟩ : Fin (3 * p.t + 1)) = i := by
    apply Fin.ext
    change (i.val : ZMod (3 * p.t + 1)).val = i.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  simp only [he]

theorem cyclic_data_generic_signed_mem {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    {s : Nat} (hs : 0 < s) (hsn : s < p.n) (hinv : 2 * s ≠ p.n)
    (hgen : p.family.GenericResidue s) :
    (s : ZMod p.n) ∈ canonicalConnections p.unitDirection ∨
      -(s : ZMod p.n) ∈ canonicalConnections p.unitDirection := by
  have hval : (s : ZMod p.n).val = s := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsn]
  have hzero : (s : ZMod p.n) ≠ 0 := by
    intro he
    have h := congrArg ZMod.val he
    rw [hval, ZMod.val_zero] at h
    omega
  let : NeZero (s : ZMod p.n) := ⟨hzero⟩
  apply canonicalConnections_rep p.order_three (by have h := cyclic_data_order_gt_two p; omega)
    p.unitDirection hzero
  · intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_neg_of_ne_zero, hval] at hv
    omega
  · intro i
    exact Or.inr (Or.inr (cyclic_data_generic_unit_coordinates p hsn hgen i))

theorem zmod_val_neg_one_of_pos {n : Nat} (hn : 0 < n) : (-1 : ZMod n).val = n - 1 := by
  cases n with
  | zero => omega
  | succ n => simpa only [Nat.add_sub_cancel] using ZMod.val_neg_one n

theorem normalized_val_one_iff {n : Nat} [NeZero n] (hn : 1 < n)
    (a : (ZMod n)ˣ) (s : ZMod n) : ((↑a⁻¹ : ZMod n) * s).val = 1 ↔ s = (a : ZMod n) := by
  constructor
  · intro h
    have he : (↑a⁻¹ : ZMod n) * s = 1 := by
      apply ZMod.val_injective n
      rw [h, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
    calc
      s = (a : ZMod n) * ((↑a⁻¹ : ZMod n) * s) := by rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = (a : ZMod n) := by rw [he, mul_one]
  · intro h
    rw [h, Units.inv_mul, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]

theorem normalized_val_neg_one_iff {n : Nat} [NeZero n] (hn : 1 < n)
    (a : (ZMod n)ˣ) (s : ZMod n) :
    ((↑a⁻¹ : ZMod n) * s).val = n - 1 ↔ s = -(a : ZMod n) := by
  constructor
  · intro h
    have he : (↑a⁻¹ : ZMod n) * s = -1 := by
      apply ZMod.val_injective n
      rw [h, zmod_val_neg_one_of_pos (by omega : 0 < n)]
    calc
      s = (a : ZMod n) * ((↑a⁻¹ : ZMod n) * s) := by rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = -(a : ZMod n) := by rw [he, mul_neg_one]
  · intro h
    rw [h, mul_neg, Units.inv_mul, zmod_val_neg_one_of_pos (by omega : 0 < n)]

theorem cyclic_data_canonical_ne_neg_unit {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    {s : ZMod p.n} (hs : s ∈ canonicalConnections p.unitDirection) (i : ZMod (3 * p.t + 1)) :
    s ≠ -(p.unitDirection i : ZMod p.n) := by
  have hS := ((mem_canonicalConnections p.unitDirection s).mp hs).2.1
  have hu : 2 * (p.unitDirection i : ZMod p.n).val < p.n := by
    rw [cyclic_data_unitDirection_val]
    exact cyclic_data_orientation_half p _
  let : NeZero (p.unitDirection i : ZMod p.n) :=
    ⟨unit_ne_zero_of_two_lt (cyclic_data_order_gt_two p) (p.unitDirection i)⟩
  intro he
  rw [he, ZMod.val_neg_of_ne_zero] at hS
  have hv := ZMod.val_lt (p.unitDirection i : ZMod p.n)
  omega


theorem cyclic_data_unitDirection_zero {r : Nat} (p : CyclicIntegerData r) :
    p.unitDirection 0 = 1 := by
  have h := cyclic_data_unitDirection_of_fin p 0
  simp only [Fin.val_zero, Nat.cast_zero] at h
  rw [h]
  apply Units.ext
  change (p.family.orientation (0 : Fin (3 * p.t + 1)) : ZMod p.n) = 1
  simp [ParameterFamily.orientation]

theorem cyclic_data_canonical_val_one_or_two {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    {s : ZMod p.n} (hs : s ∈ canonicalConnections p.unitDirection) :
    s.val = 1 ∨ s.val % 3 = 2 := by
  have h := canonicalConnections_normal p.unitDirection 0 hs
  simp only [cyclic_data_unitDirection_zero, inv_one, Units.val_one, one_mul] at h
  rcases h with h₁ | hneg | h₃
  · exact Or.inl h₁
  · have hhalf := ((mem_canonicalConnections p.unitDirection s).mp hs).2.1
    have hn := cyclic_data_order_gt_two p
    omega
  · exact Or.inr h₃

theorem cyclic_data_canonical_residual {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    {s : ZMod p.n} (hs : s ∈ canonicalConnections p.unitDirection) (hs₃ : s.val % 3 = 2)
    (i : Fin (3 * p.t)) :
    p.family.kappa i * s.val % p.family.orientation i.succ = 0 ∨
      (p.family.kappa i * s.val % p.family.orientation i.succ) % 3 = 2 := by
  have hn : 1 < p.n := by have h := cyclic_data_order_gt_two p; omega
  rcases canonicalConnections_normal p.unitDirection (i.succ.val : ZMod (3 * p.t + 1)) hs
    with h₁ | hneg | h₃
  · have heq := (normalized_val_one_iff hn _ s).mp h₁
    have hv : s.val = p.family.orientation i.succ := by
      rw [heq, cyclic_data_unitDirection_of_fin]
      change (p.family.orientation i.succ : ZMod p.n).val = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (cyclic_data_orientation_lt_order p i.succ)]
    exact Or.inl (by rw [hv]; simp)
  · exact False.elim (cyclic_data_canonical_ne_neg_unit p hs _
      ((normalized_val_neg_one_iff hn _ s).mp hneg))
  · rw [cyclic_data_unitDirection_of_fin] at h₃
    have hR : (((p.family.orientation i.succ : Nat) : ZMod p.n)⁻¹ * s).val % 3 = 2 := h₃
    have he := normalized_coordinate_mul (cyclic_data_order_pos p) (orientation_pos p.family i.succ)
      (ZMod.val_lt s) (p.inverse_congruence i)
    rw [ZMod.natCast_zmod_val] at he
    have hm := congrArg (fun x : Nat => x % 3) he
    rw [Nat.mul_mod (p.family.orientation i.succ) _ 3, orientation_mod_three p.family i,
      hR, Nat.add_mod s.val _ 3, hs₃,
      Nat.mul_mod (p.family.kappa i * s.val % p.family.orientation i.succ) p.n 3, p.order_three] at hm
    exact Or.inr (by omega)

theorem exists_three_progression_avoiding {n L W B : Nat} (hL : 0 < L)
    (hn : 24 * (2 * B + 2) * L ≤ n) (hWlo : n < W) (hWhi : W ≤ 2 * n + 1)
    (hW3 : W % 3 = 0) (ρ : Nat) (F : Finset Nat) (hF : F.card ≤ B) :
    ∃ s₁ s₂ s₃ : Nat, s₁ + s₂ + s₃ = W ∧
      0 < s₁ ∧ s₁ < n ∧ 0 < s₂ ∧ s₂ < n ∧ 0 < s₃ ∧ s₃ < n ∧
      s₁ % L = ρ % L ∧ s₂ % L = ρ % L ∧ s₁ ∉ F ∧ s₂ ∉ F ∧ s₃ ∉ F := by
  let C := W / 3
  let b := n / 24
  let A := C - b
  have hW : 3 * C = W := by dsimp [C]; omega
  have hb : (2 * B + 2) * L ≤ b := by
    dsimp [b]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).2
    nlinarith only [hn]
  have hbn : 24 * b ≤ n := by dsimp [b]; omega
  have hn48 : 48 ≤ n := by nlinarith only [hn, hL, Nat.zero_le (B * L)]
  have hbC : b ≤ C := by omega
  have hAb : A + b = C := Nat.sub_add_cancel hbC
  have hCn : C + 2 * b < n := by omega
  obtain ⟨s₁, h₁A, h₁hi, h₁mod, h₁F⟩ := exists_progression_point_avoiding hL ρ A (2 * B) F
    (by omega)
  have h₁C : s₁ < C := by omega
  let F₂ := F ∪ F.image (fun x => W - s₁ - x)
  have hF₂ : F₂.card ≤ 2 * B := by
    have hc := Finset.card_union_le F (F.image (fun x => W - s₁ - x))
    have hi := Finset.card_image_le (s := F) (f := fun x => W - s₁ - x)
    dsimp [F₂]
    omega
  obtain ⟨s₂, h₂A, h₂hi, h₂mod, h₂F⟩ := exists_progression_point_avoiding hL ρ A (2 * B) F₂ hF₂
  have h₂C : s₂ < C := by omega
  let s₃ := W - s₁ - s₂
  have hsum : s₁ + s₂ + s₃ = W := by dsimp [s₃]; omega
  have h₃pos : 0 < s₃ := by omega
  have h₃hi : s₃ < n := by omega
  have h₂not : s₂ ∉ F := fun h => h₂F (Finset.mem_union_left _ h)
  have h₃not : s₃ ∉ F := by
    intro h
    apply h₂F
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨s₃, h, by omega⟩
  exact ⟨s₁, s₂, s₃, hsum, by omega, by omega, by omega, by omega,
    h₃pos, h₃hi, h₁mod, h₂mod, h₁F, h₂not, h₃not⟩

theorem cyclic_data_word_window_bound {r : Nat} (p : CyclicIntegerData r) :
    24 * (2 * (6 * r + 3) + 2) * p.family.period ≤ p.n := by
  have hL := parameter_period_pos p.family
  have hq : 0 < 3 * p.t + 1 := by omega
  have hcoeff : 24 * (2 * (6 * r + 3) + 2) ≤ 1000 * (r + 1) := by omega
  have hsq : p.family.period ≤ p.family.period ^ 2 := by nlinarith
  have hbase : p.family.period ≤ (3 * p.t + 1) * p.family.period ^ 2 :=
    hsq.trans (Nat.le_mul_of_pos_left _ hq)
  exact (Nat.mul_le_mul hcoeff hbase).trans (Nat.le_of_lt (by
    simpa only [Nat.mul_assoc] using p.large_order))

theorem exists_split_word_coordinate {a κ n z : Nat} (ha : 100 < a)
    (hκ : 6 ≤ κ) (hκa : κ < a) (hκ₃ : κ % 3 = 0) (ha₃ : a % 3 = 2)
    (hinv : a ∣ κ * n + 1)
    (hres : z ≠ 1 → κ * z % a = 0 ∨ (κ * z % a) % 3 = 2) :
    ∃ E T : Nat, E % 15 = 2 ∧ 0 < E ∧ E < a ∧ 0 < T ∧ T < a ∧ T % 3 = 2 ∧
      Nat.ModEq a (E + E + T) (κ * (z + (if z = 1 then 2 else 1) * n)) := by
  let c := if z = 1 then 2 else 1
  let M := if z = 1 then a + κ - 2 else if κ * z % a = 0 then 2 * a - 1 else a + κ * z % a - 1
  have he_lt : κ * z % a < a := Nat.mod_lt _ (by omega)
  have hM : a < M ∧ M < 2 * a ∧ M % 3 = 0 := by
    by_cases hz : z = 1
    · simp only [M, if_pos hz]
      omega
    · rcases hres hz with he | he
      · simp only [M, if_neg hz, if_pos he]
        omega
      · have he0 : κ * z % a ≠ 0 := by omega
        simp only [M, if_neg hz, if_neg he0]
        omega
  have hMc : Nat.ModEq a (M + c) (κ * z) := by
    by_cases hz : z = 1
    · have hsum : M + c = a + κ := by simp only [M, c, if_pos hz]; omega
      change (M + c) % a = κ * z % a
      rw [hsum, hz, mul_one]
      simp
    · by_cases he : κ * z % a = 0
      · have hsum : M + c = 2 * a := by simp only [M, c, if_neg hz, if_pos he]; omega
        change (M + c) % a = κ * z % a
        rw [hsum, he]
        simp
      · have hsum : M + c = a + κ * z % a := by
          simp only [M, c, if_neg hz, if_neg he]
          omega
        change (M + c) % a = κ * z % a
        rw [hsum]
        simp
  have hi : Nat.ModEq a (κ * n + 1) 0 := by
    exact (Nat.mod_eq_zero_of_dvd hinv).trans (Nat.zero_mod a).symm
  have hkc : Nat.ModEq a (κ * (z + c * n) + c) (κ * z) := by
    calc
      κ * (z + c * n) + c = κ * z + c * (κ * n + 1) := by ring
      _ ≡ κ * z + c * 0 [MOD a] := (hi.mul_left c).add_left (κ * z)
      _ = κ * z := by simp
  have hmod : Nat.ModEq a M (κ * (z + c * n)) :=
    Nat.ModEq.add_right_cancel' c (hMc.trans hkc.symm)
  obtain ⟨E, T, hE15, hEpos, hEa, hTpos, hTa, hT3, hsum⟩ :=
    split_three_residue_coordinates ha hM.1 hM.2.1 hM.2.2
  exact ⟨E, T, hE15, hEpos, hEa, hTpos, hTa, hT3, by rw [hsum]; exact hmod⟩

theorem cyclic_data_generic_word {r : Nat} (p : CyclicIntegerData r) (z : Nat)
    (hzpos : 0 < z) (hzhalf : 2 * z < p.n) (hz₃ : z = 1 ∨ z % 3 = 2)
    (hres : z ≠ 1 → ∀ i, p.family.kappa i * z % p.family.orientation i.succ = 0 ∨
      (p.family.kappa i * z % p.family.orientation i.succ) % 3 = 2)
    (F : Finset Nat) (hF : F.card ≤ 6 * r + 3) :
    ∃ s₁ s₂ s₃ : Nat, s₁ + s₂ + s₃ = z + (if z = 1 then 2 else 1) * p.n ∧
      0 < s₁ ∧ s₁ < p.n ∧ 0 < s₂ ∧ s₂ < p.n ∧ 0 < s₃ ∧ s₃ < p.n ∧
      p.family.GenericResidue s₁ ∧ p.family.GenericResidue s₂ ∧ p.family.GenericResidue s₃ ∧
      s₁ ∉ F ∧ s₂ ∉ F ∧ s₃ ∉ F := by
  classical
  let W := z + (if z = 1 then 2 else 1) * p.n
  have hq : 0 < 3 * p.t + 1 := by omega
  have hWlo : p.n < W := by dsimp [W]; split_ifs <;> omega
  have hWhi : W ≤ 2 * p.n + 1 := by dsimp [W]; split_ifs <;> omega
  have hW₃ : W % 3 = 0 := by
    have hn₃ := p.order_three
    dsimp [W]
    split_ifs <;> omega
  have hsplit : ∀ i : Fin (3 * p.t), ∃ E T : Nat,
      E % 15 = 2 ∧ 0 < E ∧ E < p.family.orientation i.succ ∧
      0 < T ∧ T < p.family.orientation i.succ ∧ T % 3 = 2 ∧
      Nat.ModEq (p.family.orientation i.succ) (E + E + T) (p.family.kappa i * W) := by
    intro i
    have hshort : 40 * (3 * p.t + 1) * p.family.kappa i < p.family.orientation i.succ :=
      kappa_short_bound hq (p.family.large i)
    have hκa : p.family.kappa i < p.family.orientation i.succ :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < 40 * (3 * p.t + 1))) hshort
    exact exists_split_word_coordinate (orientation_gt_hundred hq p.family i)
      (p.family.large i) hκa (p.family.mod_three i) (orientation_mod_three p.family i)
      (p.inverse_congruence i) (fun h => hres h i)
  choose E T hE15 _hEpos hEa _hTpos hTa hT₃ hmod using hsplit
  obtain ⟨ρ, _, hρgen, _, hρcoords⟩ := exists_generic_with_coordinates hq p.family E 2 hEa
    (fun i => by have h := hE15 i; omega) (fun i => by have h := hE15 i; omega) 0
  obtain ⟨s₁, s₂, s₃, hsum, h₁pos, h₁n, h₂pos, h₂n, h₃pos, h₃n,
      h₁mod, h₂mod, h₁F, h₂F, h₃F⟩ := exists_three_progression_avoiding
    (parameter_period_pos p.family) (cyclic_data_word_window_bound p) hWlo hWhi hW₃ ρ F hF
  have h₁gen : p.family.GenericResidue s₁ :=
    (genericResidue_modEq p.family h₁mod).mpr hρgen
  have h₂gen : p.family.GenericResidue s₂ :=
    (genericResidue_modEq p.family h₂mod).mpr hρgen
  have h₁coords : ∀ i, p.family.kappa i * s₁ % p.family.orientation i.succ = E i := by
    intro i
    have h : Nat.ModEq p.family.period s₁ ρ := h₁mod
    exact Eq.trans ((h.of_dvd (orientation_dvd_period p.family i.succ)).mul_left _) (hρcoords i)
  have h₂coords : ∀ i, p.family.kappa i * s₂ % p.family.orientation i.succ = E i := by
    intro i
    have h : Nat.ModEq p.family.period s₂ ρ := h₂mod
    exact Eq.trans ((h.of_dvd (orientation_dvd_period p.family i.succ)).mul_left _) (hρcoords i)
  have h₃gen : p.family.GenericResidue s₃ := by
    refine ⟨?_, fun i => ?_⟩
    · have h₁ := h₁gen.1
      have h₂ := h₂gen.1
      omega
    · have h₁ : Nat.ModEq (p.family.orientation i.succ) (p.family.kappa i * s₁) (E i) := by
        change _ % _ = _ % _
        rw [h₁coords i, Nat.mod_eq_of_lt (hEa i)]
      have h₂ : Nat.ModEq (p.family.orientation i.succ) (p.family.kappa i * s₂) (E i) := by
        change _ % _ = _ % _
        rw [h₂coords i, Nat.mod_eq_of_lt (hEa i)]
      have hall : Nat.ModEq (p.family.orientation i.succ)
          (p.family.kappa i * s₁ + p.family.kappa i * s₂ + p.family.kappa i * s₃)
          (E i + E i + T i) := by
        calc
          p.family.kappa i * s₁ + p.family.kappa i * s₂ + p.family.kappa i * s₃ =
              p.family.kappa i * (s₁ + s₂ + s₃) := by ring
          _ = p.family.kappa i * W := by rw [hsum]
          _ ≡ E i + E i + T i [MOD p.family.orientation i.succ] := (hmod i).symm
      have h₃ := (h₁.add h₂).add_left_cancel hall
      have heq := Eq.trans h₃ (Nat.mod_eq_of_lt (hTa i))
      rw [heq]
      exact hT₃ i
  exact ⟨s₁, s₂, s₃, hsum, h₁pos, h₁n, h₂pos, h₂n, h₃pos, h₃n,
    h₁gen, h₂gen, h₃gen, h₁F, h₂F, h₃F⟩

theorem cyclic_data_word_avoidance {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    {s : ZMod p.n} (hs : s ∈ canonicalConnections p.unitDirection)
    (F : Finset (ZMod p.n)) (hF : F.card ≤ 6 * r + 2) :
    ∃ w : Fin 3 → ZMod p.n, w 0 + w 1 + w 2 = s ∧
      (∀ j, w j ∈ canonicalConnections p.unitDirection ∨
        -w j ∈ canonicalConnections p.unitDirection) ∧ (∀ j, w j ∉ F) := by
  classical
  let FNat := insert (p.n / 2) (F.image ZMod.val)
  have hFNat : FNat.card ≤ 6 * r + 3 := by
    have hi := Finset.card_image_le (s := F) (f := ZMod.val)
    have h := Finset.card_insert_le (p.n / 2) (F.image ZMod.val)
    dsimp [FNat]
    omega
  obtain ⟨hspos, hshalf, _⟩ := (mem_canonicalConnections p.unitDirection s).mp hs
  have hs₃ := cyclic_data_canonical_val_one_or_two p hs
  obtain ⟨s₁, s₂, s₃, hsum, h₁pos, h₁n, h₂pos, h₂n, h₃pos, h₃n,
      h₁gen, h₂gen, h₃gen, h₁F, h₂F, h₃F⟩ := cyclic_data_generic_word p s.val hspos hshalf hs₃
    (fun h i => cyclic_data_canonical_residual p hs (by omega) i) FNat hFNat
  have hmem : ∀ v : Nat, 0 < v → v < p.n → p.family.GenericResidue v → v ∉ FNat →
      (v : ZMod p.n) ∈ canonicalConnections p.unitDirection ∨
        -(v : ZMod p.n) ∈ canonicalConnections p.unitDirection := by
    intro v hvpos hvn hvgen hvF
    apply cyclic_data_generic_signed_mem p hvpos hvn _ hvgen
    intro he
    apply hvF
    simp only [FNat, Finset.mem_insert]
    exact Or.inl (by omega)
  have havoid : ∀ v : Nat, v < p.n → v ∉ FNat → (v : ZMod p.n) ∉ F := by
    intro v hvn hvF hv
    apply hvF
    simp only [FNat, Finset.mem_insert]
    right
    exact Finset.mem_image.mpr ⟨(v : ZMod p.n), hv, by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hvn]⟩
  refine ⟨![(s₁ : ZMod p.n), (s₂ : ZMod p.n), (s₃ : ZMod p.n)], ?_, ?_, ?_⟩
  · change (s₁ : ZMod p.n) + (s₂ : ZMod p.n) + (s₃ : ZMod p.n) = s
    have h := congrArg (fun x : Nat => (x : ZMod p.n)) hsum
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.natCast_zmod_val] using h
  · intro j
    fin_cases j
    · exact hmem s₁ h₁pos h₁n h₁gen h₁F
    · exact hmem s₂ h₂pos h₂n h₂gen h₂F
    · exact hmem s₃ h₃pos h₃n h₃gen h₃F
  · intro j
    fin_cases j
    · exact havoid s₁ h₁n h₁F
    · exact havoid s₂ h₂n h₂F
    · exact havoid s₃ h₃n h₃F

theorem int_modEq_eq_in_short_interval {n A B x y : Int} (hwidth : B - A < n)
    (hx : A ≤ x ∧ x ≤ B) (hy : A ≤ y ∧ y ≤ B) (he : Int.ModEq n x y) : x = y := by
  have h : Int.ModEq n (x - A) (y - A) := he.sub (Int.ModEq.refl A)
  change (x - A) % n = (y - A) % n at h
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ x - A) (by omega : x - A < n),
    Int.emod_eq_of_lt (by omega : 0 ≤ y - A) (by omega : y - A < n)] at h
  omega

theorem int_modular_steps_eq_in_short_arc {n A B x y x' y' : Int}
    (hwidth : 2 * (B - A) < n) (hx : A ≤ x ∧ x ≤ B) (hy : A ≤ y ∧ y ≤ B)
    (hx' : A ≤ x' ∧ x' ≤ B) (hy' : A ≤ y' ∧ y' ≤ B)
    (he : Int.ModEq n (y - x) (y' - x')) : y - x = y' - x' :=
  int_modEq_eq_in_short_interval (A := A - B) (B := B - A) (by omega)
    (by omega) (by omega) he

theorem integer_progression_affine_in_short_arc {n A B d : Int} {M : Nat} (hM : 0 < M)
    (hwidth : 2 * (B - A) < n) (f : Nat → Int)
    (hf : ∀ i, i ≤ M → A ≤ f i ∧ f i ≤ B)
    (hstep : ∀ i, i < M → Int.ModEq n (f (i + 1) - f i) d) :
    ∃ δ : Int, Int.ModEq n δ d ∧ (∀ i, i ≤ M → f i = f 0 + (i : Int) * δ) ∧
      -(B - A) ≤ (M : Int) * δ ∧ (M : Int) * δ ≤ B - A := by
  let δ := f 1 - f 0
  have hfirst : Int.ModEq n δ d := hstep 0 hM
  have hconst : ∀ i, i < M → f (i + 1) - f i = δ := by
    intro i hi
    exact int_modular_steps_eq_in_short_arc hwidth (hf i (by omega)) (hf (i + 1) (by omega))
      (hf 0 (by omega)) (hf 1 (by omega)) ((hstep i hi).trans hfirst.symm)
  have hval : ∀ i, i ≤ M → f i = f 0 + (i : Int) * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have hp := ih (by omega)
        have hs := hconst i (by omega)
        calc
          f (i + 1) = f i + δ := by omega
          _ = f 0 + (i : Int) * δ + δ := by rw [hp]
          _ = f 0 + ((i + 1 : Nat) : Int) * δ := by rw [Nat.cast_add, Nat.cast_one]; ring
  have h0 := hf 0 (by omega)
  have hN := hf M le_rfl
  have hv := hval M le_rfl
  exact ⟨δ, hfirst, hval, by omega, by omega⟩

theorem affine_integer_box_width {I : Type*} [Fintype I] (m : I → Nat) (δ : I → Int)
    (c A B : Int)
    (hbox : ∀ v : I → Nat, (∀ i, v i ≤ m i) →
      A ≤ c + ∑ i, (v i : Int) * δ i ∧ c + ∑ i, (v i : Int) * δ i ≤ B) :
    ∑ i, (m i : Int) * |δ i| ≤ B - A := by
  classical
  let vhi : I → Nat := fun i => if 0 ≤ δ i then m i else 0
  let vlo : I → Nat := fun i => if 0 ≤ δ i then 0 else m i
  have hhi := hbox vhi (fun i => by dsimp [vhi]; split_ifs <;> omega)
  have hlo := hbox vlo (fun i => by dsimp [vlo]; split_ifs <;> omega)
  calc
    ∑ i, (m i : Int) * |δ i| =
        ∑ i, ((vhi i : Int) * δ i - (vlo i : Int) * δ i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 ≤ δ i
      · simp [vhi, vlo, h, abs_of_nonneg h]
      · simp [vhi, vlo, h, abs_of_neg (by omega : δ i < 0)]
    _ = (c + ∑ i, (vhi i : Int) * δ i) - (c + ∑ i, (vlo i : Int) * δ i) := by
      rw [Finset.sum_sub_distrib]
      ring
    _ ≤ B - A := sub_le_sub hhi.2 hlo.1

theorem sparse_integer_coefficients_of_weighted_bound {I : Type*} [Fintype I]
    (L : Nat) (w : I → Nat) (z : I → Int) (hw : ∀ i, L < 6 * w i)
    (hbound : 3 * ∑ i, w i * (z i).natAbs ≤ L) :
    (∀ i, (z i).natAbs ≤ 1) ∧ (∀ i j, z i ≠ 0 → z j ≠ 0 → i = j) := by
  classical
  have hsingle : ∀ i, w i * (z i).natAbs ≤ ∑ j, w j * (z j).natAbs := by
    intro i
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (w j * (z j).natAbs)) (Finset.mem_univ i)
  have habs : ∀ i, (z i).natAbs ≤ 1 := by
    intro i
    by_contra h
    have htwo := Nat.mul_le_mul_left (w i) (show 2 ≤ (z i).natAbs by omega)
    have hi := hsingle i
    have hw' := hw i
    omega
  refine ⟨habs, ?_⟩
  intro i j hi hj
  by_contra hij
  have hi' : 1 ≤ (z i).natAbs := Int.natAbs_pos.mpr hi
  have hj' : 1 ≤ (z j).natAbs := Int.natAbs_pos.mpr hj
  have hpair : w i * (z i).natAbs + w j * (z j).natAbs ≤ ∑ k, w k * (z k).natAbs := by
    have h := Finset.sum_le_sum_of_subset (f := fun k => w k * (z k).natAbs)
      (Finset.subset_univ ({i, j} : Finset I))
    simpa only [Finset.sum_pair hij] using h
  have hwi := Nat.mul_le_mul_left (w i) hi'
  have hwj := Nat.mul_le_mul_left (w j) hj'
  have hiw := hw i
  have hjw := hw j
  omega

theorem int_eq_zero_or_unit_of_natAbs_le_one {z : Int} (h : z.natAbs ≤ 1) :
    z = 0 ∨ z = 1 ∨ z = -1 := by
  cases z with
  | ofNat n =>
      change n ≤ 1 at h
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
  | negSucc n => change n + 1 ≤ 1 at h; omega


theorem characterDeficit_nonneg (n : Nat) (x : Int) : 0 ≤ characterDeficit n x :=
  le_max_left _ _

theorem characterDeficit_congr {n : Nat} {x y : Int} (h : Int.ModEq n x y) :
    characterDeficit n x = characterDeficit n y := by
  change x % n = y % n at h
  simp only [characterDeficit, h]

theorem characterDeficit_neg (n : Nat) (x : Int) : characterDeficit n (-x) = characterDeficit n x := by
  by_cases h : (n : Int) ∣ x
  · simp [characterDeficit, Int.neg_emod, h, Int.emod_eq_zero_of_dvd h]
  · simp [characterDeficit, Int.neg_emod, h, min_comm]

theorem characterDeficit_le_iff_interval {n : Nat} {x R : Int} (hR : 0 ≤ R) :
    characterDeficit n x ≤ R ↔ (n : Int) - R ≤ 3 * (x % n) ∧
      3 * (x % n) ≤ 2 * (n : Int) + R := by
  unfold characterDeficit
  rw [Int.min_def]
  split <;> rw [Int.max_def] <;> split <;> omega

theorem characterDeficit_zmod_neg {n : Nat} [NeZero n] (K : Int) (s : ZMod n) :
    characterDeficit n (K * ((-s).val : Int)) = characterDeficit n (K * (s.val : Int)) := by
  by_cases hs : s = 0
  · simp [hs]
  · let : NeZero s := ⟨hs⟩
    have he : Int.ModEq n (K * ((-s).val : Int)) (-(K * (s.val : Int))) := by
      rw [ZMod.val_neg_of_ne_zero, Int.natCast_sub (Nat.le_of_lt (ZMod.val_lt s))]
      have hbase : Int.ModEq n (n : Int) 0 := by simp [Int.ModEq]
      simpa only [zero_sub, mul_neg] using (hbase.sub (Int.ModEq.refl (s.val : Int))).mul_left K
    exact (characterDeficit_congr he).trans (characterDeficit_neg n _)

theorem characterDeficit_le_connection_sum {n : Nat} [NeZero n] {I : Type*}
    (a : I → (ZMod n)ˣ) (K : Int) {s : ZMod n} (hs : s ∈ canonicalConnections a) :
    characterDeficit n (K * (s.val : Int)) ≤
      ∑ z ∈ canonicalConnections a, characterDeficit n (K * (z.val : Int)) :=
  Finset.single_le_sum (fun z _ => characterDeficit_nonneg n (K * (z.val : Int))) hs

theorem cyclic_data_generic_deficit_le {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    (K : Int) (hK : (∑ s ∈ canonicalConnections p.unitDirection,
      characterDeficit p.n (K * (s.val : Int))) ≤ (r : Int))
    {s : Nat} (hs : 0 < s) (hsn : s < p.n) (hinv : 2 * s ≠ p.n)
    (hgen : p.family.GenericResidue s) : characterDeficit p.n (K * (s : Int)) ≤ (r : Int) := by
  have hv : (s : ZMod p.n).val = s := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsn]
  rcases cyclic_data_generic_signed_mem p hs hsn hinv hgen with h | h
  · have hb := (characterDeficit_le_connection_sum p.unitDirection K h).trans hK
    rwa [hv] at hb
  · have hb := (characterDeficit_le_connection_sum p.unitDirection K h).trans hK
    rwa [characterDeficit_zmod_neg, hv] at hb

theorem cyclic_data_generic_phase_bounds {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    (K : Int) (hK : (∑ s ∈ canonicalConnections p.unitDirection,
      characterDeficit p.n (K * (s.val : Int))) ≤ (r : Int))
    {s : Nat} (hs : 0 < s) (hsn : s < p.n) (hinv : 2 * s ≠ p.n)
    (hgen : p.family.GenericResidue s) :
    (p.n : Int) - r ≤ 3 * ((K * (s : Int)) % p.n) ∧
      3 * ((K * (s : Int)) % p.n) ≤ 2 * (p.n : Int) + r :=
  (characterDeficit_le_iff_interval (by omega : (0 : Int) ≤ r)).mp
    (cyclic_data_generic_deficit_le p K hK hs hsn hinv hgen)

theorem full_residue_progression {n L ρ : Nat} (hL : 0 < L) (hρ : 0 < ρ) (hρL : ρ < L)
    (hn : 2 * L < n) :
    ∃ M : Nat, 0 < M ∧ (∀ i, i ≤ M → 0 < ρ + i * L ∧ ρ + i * L < n ∧
      (ρ + i * L) % L = ρ) ∧ n < M * L + 2 * L ∧ n ≤ ρ + M * L + L := by
  let M := (n - 1 - ρ) / L
  have he := Nat.mod_add_div (n - 1 - ρ) L
  have hr := Nat.mod_lt (n - 1 - ρ) hL
  have hsub : n - 1 - ρ + ρ + 1 = n := by omega
  have hlast : ρ + M * L < n := by
    dsimp [M]
    nlinarith only [he, hsub, Nat.zero_le ((n - 1 - ρ) % L)]
  have hnext : n ≤ ρ + M * L + L := by dsimp [M]; nlinarith only [he, hr, hsub]
  have hM : 0 < M := by
    by_contra h
    have hz : M = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, zero_mul, add_zero] at hnext
    omega
  refine ⟨M, hM, ?_, by omega, hnext⟩
  intro i hi
  have hmul := Nat.mul_le_mul_right L hi
  refine ⟨by omega, by omega, ?_⟩
  simp [Nat.add_mod, Nat.mod_eq_of_lt hρL]

theorem middle_third_rounding {n L R f T E : Int} (hn : 0 < n) (hL : 0 < L)
    (hL₃ : L % 3 = 0) (herr : R * L + 3 * E < 3 * n)
    (hf : n - R ≤ 3 * f ∧ 3 * f ≤ 2 * n + R)
    (hrel : -E ≤ L * f - n * T ∧ L * f - n * T ≤ E) :
    L ≤ 3 * T ∧ 3 * T ≤ 2 * L := by
  have hlo := mul_le_mul_of_nonneg_right hf.1 hL.le
  have hhi := mul_le_mul_of_nonneg_right hf.2 hL.le
  have hTlo : L - 3 < 3 * T := by
    by_contra h
    have hm := mul_le_mul_of_nonneg_left (show 3 * T ≤ L - 3 by omega) hn.le
    nlinarith only [hm, hlo, hrel.2, herr]
  have hThi : 3 * T < 2 * L + 3 := by
    by_contra h
    have hm := mul_le_mul_of_nonneg_left (show 2 * L + 3 ≤ 3 * T by omega) hn.le
    nlinarith only [hm, hhi, hrel.1, herr]
  omega

theorem cyclic_data_phase_largeness {r : Nat} (p : CyclicIntegerData r) :
    6 * p.family.period + 4 * r < p.n := by
  have hw := cyclic_data_word_window_bound p
  have hL := parameter_period_pos p.family
  have hR : r ≤ r * p.family.period := Nat.le_mul_of_pos_right r hL
  nlinarith only [hw, hL, hR, Nat.zero_le (r * p.family.period)]

theorem cyclic_data_small_character_slope {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    (K : Int) (hK : (∑ s ∈ canonicalConnections p.unitDirection,
      characterDeficit p.n (K * (s.val : Int))) ≤ (r : Int)) :
    ∃ P b : Int, K * p.family.period = P * p.n + b ∧ 2 * |b| < (p.family.period : Int) := by
  have hL := parameter_period_pos p.family
  have hlarge : 6 * (p.family.period : Int) + 4 * r < (p.n : Int) := by
    exact_mod_cast cyclic_data_phase_largeness p
  obtain ⟨ρ, hρL, hρgen, hρavoid⟩ := generic_residue_avoids_class
    (by omega : 0 < 3 * p.t + 1) p.family ((p.n / 2) % p.family.period)
  have hρ : 0 < ρ := by have h := hρgen.1; omega
  obtain ⟨M, hM, hs, hML, _⟩ := full_residue_progression hL hρ hρL (cyclic_data_twice_period_lt_order p)
  let f : Nat → Int := fun i => (K * ((ρ + i * p.family.period : Nat) : Int)) % p.n
  have hphase : ∀ i, i ≤ M → (p.n : Int) - r ≤ 3 * f i ∧
      3 * f i ≤ 2 * (p.n : Int) + r := by
    intro i hi
    obtain ⟨hpos, hlt, hmod⟩ := hs i hi
    have hgen : p.family.GenericResidue (ρ + i * p.family.period) := by
      apply (genericResidue_modEq p.family (show Nat.ModEq p.family.period
        (ρ + i * p.family.period) ρ from hmod.trans (Nat.mod_eq_of_lt hρL).symm)).mpr hρgen
    have hinv : 2 * (ρ + i * p.family.period) ≠ p.n := by
      intro h
      have he : ρ + i * p.family.period = p.n / 2 := by omega
      rw [he] at hmod
      exact hρavoid hmod.symm
    exact cyclic_data_generic_phase_bounds p K hK hpos hlt hinv hgen
  let A : Int := ((p.n : Int) - r + 2) / 3
  let B : Int := (2 * (p.n : Int) + r) / 3
  have hf : ∀ i, i ≤ M → A ≤ f i ∧ f i ≤ B := by
    intro i hi
    have h := hphase i hi
    dsimp [A, B]
    omega
  have hwidth : 2 * (B - A) < (p.n : Int) := by dsimp [A, B]; omega
  have hstep : ∀ i, i < M → Int.ModEq p.n (f (i + 1) - f i) (K * p.family.period) := by
    intro i _
    have h₁ : Int.ModEq p.n (f (i + 1)) (K * ((ρ + (i + 1) * p.family.period : Nat) : Int)) :=
      Int.mod_modEq _ _
    have h₀ : Int.ModEq p.n (f i) (K * ((ρ + i * p.family.period : Nat) : Int)) :=
      Int.mod_modEq _ _
    convert h₁.sub h₀ using 1
    push_cast
    ring
  obtain ⟨b, hbmod, hval, _, _⟩ := integer_progression_affine_in_short_arc hM hwidth f hf hstep
  have h0 := hphase 0 (by omega)
  have hlast := hphase M le_rfl
  have hv := hval M le_rfl
  have hb : 3 * (M : Int) * |b| ≤ (p.n : Int) + 2 * r := by
    by_cases h : 0 ≤ b
    · rw [abs_of_nonneg h]
      nlinarith only [h0.1, hlast.2, hv]
    · rw [abs_of_neg (by omega : b < 0)]
      nlinarith only [h0.2, hlast.1, hv]
  have hML' : (p.n : Int) < (M : Int) * p.family.period + 2 * p.family.period := by
    exact_mod_cast hML
  have hbsmall : 2 * |b| < (p.family.period : Int) := by
    by_contra h
    have hm := mul_le_mul_of_nonneg_left (show (p.family.period : Int) ≤ 2 * |b| by omega)
      (show (0 : Int) ≤ M by omega)
    nlinarith only [hm, hML', hb, hlarge]
  obtain ⟨P, hP⟩ := hbmod.dvd
  exact ⟨P, b, by nlinarith only [hP], hbsmall⟩

theorem cyclic_data_rounding_margin {r : Nat} (p : CyclicIntegerData r) :
    (2 * r + 3 * p.family.period) * p.family.period < p.n := by
  have hsq : p.family.period ≤ p.family.period ^ 2 := Nat.le_self_pow (by decide) _
  have hr := Nat.mul_le_mul_left r hsq
  have hsmall : (2 * r + 3 * p.family.period) * p.family.period ≤
      (2 * r + 3) * p.family.period ^ 2 := by nlinarith only [hr]
  have hc : 2 * r + 3 ≤ 1000 * (r + 1) * (3 * p.t + 1) :=
    (show 2 * r + 3 ≤ 1000 * (r + 1) by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 3 * p.t + 1))
  exact lt_of_le_of_lt (hsmall.trans (Nat.mul_le_mul_right (p.family.period ^ 2) hc)) p.large_order

theorem cyclic_data_endpoint_phase {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    (K P b : Int) (hK : (∑ s ∈ canonicalConnections p.unitDirection,
      characterDeficit p.n (K * (s.val : Int))) ≤ (r : Int))
    (he : K * p.family.period = P * p.n + b) (hb : 2 * |b| < (p.family.period : Int))
    {x : Nat} (hx : 0 < x) (hxn : x < p.n) (hinv : 2 * x ≠ p.n)
    (hgen : p.family.GenericResidue x) (a : Int)
    (hnear : -(p.family.period : Int) ≤ (x : Int) - a * p.n ∧
      (x : Int) - a * p.n ≤ p.family.period) :
    (p.family.period : Int) ≤ 3 * ((P * (x : Int) + a * b) % p.family.period) ∧
      3 * ((P * (x : Int) + a * b) % p.family.period) ≤ 2 * (p.family.period : Int) := by
  let L : Int := p.family.period
  let N : Int := p.n
  let T : Int := P * (x : Int) - L * ((K * (x : Int)) / N) + a * b
  have hL : 0 < L := by dsimp [L]; exact_mod_cast parameter_period_pos p.family
  have hN : 0 < N := by dsimp [N]; exact_mod_cast cyclic_data_order_pos p
  have hL₃ : L % 3 = 0 := by
    dsimp [L]
    exact_mod_cast Nat.mod_eq_zero_of_dvd (three_dvd_parameter_period p.family)
  have hmargin : ((2 * r : Int) + 3 * L) * L < N := by
    dsimp [L, N]
    exact_mod_cast cyclic_data_rounding_margin p
  have hbe : (r : Int) * L + 3 * (|b| * L) < 3 * N := by
    have hm := mul_lt_mul_of_pos_right hb hL
    change 2 * |b| * L < L * L at hm
    nlinarith only [hm, hmargin, hN]
  have hxhe := congrArg (fun z : Int => z * (x : Int)) he
  have hdiv := congrArg (fun z : Int => L * z) (Int.emod_add_mul_ediv (K * (x : Int)) N)
  have hidentity : L * ((K * (x : Int)) % N) - N * T = b * ((x : Int) - a * N) := by
    dsimp [T, L, N] at *
    nlinarith only [hxhe, hdiv]
  have habs : |L * ((K * (x : Int)) % N) - N * T| ≤ |b| * L := by
    rw [hidentity, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hnear) (abs_nonneg b)
  have hT := middle_third_rounding hN hL hL₃ hbe
    (cyclic_data_generic_phase_bounds p K hK hx hxn hinv hgen) (abs_le.mp habs)
  have htmod : T % L = T := Int.emod_eq_of_lt (by omega) (by omega)
  have hemod : Int.ModEq L T (P * (x : Int) + a * b) := by
    have hm : Int.ModEq L (L * ((K * (x : Int)) / N)) 0 := by simp [Int.ModEq]
    simpa only [T, sub_zero] using
      ((Int.ModEq.refl (P * (x : Int))).sub hm).add_right (a * b)
  have ht : T = (P * (x : Int) + a * b) % L := htmod.symm.trans hemod
  rwa [ht] at hT

theorem cyclic_data_rounded_endpoints {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    (K P b : Int) (hK : (∑ s ∈ canonicalConnections p.unitDirection,
      characterDeficit p.n (K * (s.val : Int))) ≤ (r : Int))
    (he : K * p.family.period = P * p.n + b) (hb : 2 * |b| < (p.family.period : Int))
    {ρ : Nat} (hρL : ρ < p.family.period) (hρgen : p.family.GenericResidue ρ) :
    ((p.family.period : Int) ≤ 3 * ((P * (ρ : Int)) % p.family.period) ∧
      3 * ((P * (ρ : Int)) % p.family.period) ≤ 2 * (p.family.period : Int)) ∧
    ((p.family.period : Int) ≤ 3 * ((P * (ρ : Int) + b) % p.family.period) ∧
      3 * ((P * (ρ : Int) + b) % p.family.period) ≤ 2 * (p.family.period : Int)) := by
  have hρ : 0 < ρ := by have h := hρgen.1; omega
  have hL := parameter_period_pos p.family
  have hn := cyclic_data_twice_period_lt_order p
  have hfirst := cyclic_data_endpoint_phase p K P b hK he hb hρ (by omega) (by omega) hρgen 0
    (by simp only [zero_mul, sub_zero]; constructor <;> omega)
  simp only [zero_mul, add_zero] at hfirst
  obtain ⟨M, _, hs, _, hlast⟩ := full_residue_progression hL hρ hρL hn
  obtain ⟨hx, hxn, hxmod⟩ := hs M le_rfl
  have hxgen : p.family.GenericResidue (ρ + M * p.family.period) :=
    (genericResidue_modEq p.family (show Nat.ModEq p.family.period
      (ρ + M * p.family.period) ρ from hxmod.trans (Nat.mod_eq_of_lt hρL).symm)).mpr hρgen
  have hnear : -(p.family.period : Int) ≤ ((ρ + M * p.family.period : Nat) : Int) - 1 * p.n ∧
      ((ρ + M * p.family.period : Nat) : Int) - 1 * p.n ≤ p.family.period := by
    have hlast' : (p.n : Int) ≤ ((ρ + M * p.family.period : Nat) : Int) + p.family.period := by
      exact_mod_cast hlast
    omega
  have hend := cyclic_data_endpoint_phase p K P b hK he hb hx hxn (by omega) hxgen 1 hnear
  simp only [one_mul] at hend
  have hxm : Int.ModEq p.family.period ((ρ + M * p.family.period : Nat) : Int) (ρ : Int) := by
    have hm : Int.ModEq p.family.period ((M : Int) * p.family.period) 0 := by simp [Int.ModEq]
    simpa only [Nat.cast_add, Nat.cast_mul, add_zero] using hm.add_left (ρ : Int)
  have hphase : (P * ((ρ + M * p.family.period : Nat) : Int) + b) % p.family.period =
      (P * (ρ : Int) + b) % p.family.period := (hxm.mul_left P).add_right b
  rw [hphase] at hend
  exact ⟨hfirst, hend⟩

theorem cyclic_data_rounded_character {r : Nat} (p : CyclicIntegerData r) [NeZero p.n]
    (K : Int) (hK : (∑ s ∈ canonicalConnections p.unitDirection,
      characterDeficit p.n (K * (s.val : Int))) ≤ (r : Int)) :
    ∃ P b : Int, K * p.family.period = P * p.n + b ∧ 2 * |b| < (p.family.period : Int) ∧
      ∀ ρ : Nat, ρ < p.family.period → p.family.GenericResidue ρ →
        ((p.family.period : Int) ≤ 3 * ((P * (ρ : Int)) % p.family.period) ∧
          3 * ((P * (ρ : Int)) % p.family.period) ≤ 2 * (p.family.period : Int)) ∧
        ((p.family.period : Int) ≤ 3 * ((P * (ρ : Int) + b) % p.family.period) ∧
          3 * ((P * (ρ : Int) + b) % p.family.period) ≤ 2 * (p.family.period : Int)) := by
  obtain ⟨P, b, he, hb⟩ := cyclic_data_small_character_slope p K hK
  exact ⟨P, b, he, hb, fun _ hρ hgen => cyclic_data_rounded_endpoints p K P b hK he hb hρ hgen⟩

def ParameterFamily.MiddleThirdCharacter {q N : Nat} (p : ParameterFamily q N) (P b : Int) : Prop :=
  ∀ ρ : Nat, ρ < p.period → p.GenericResidue ρ →
    ((p.period : Int) ≤ 3 * ((P * (ρ : Int)) % p.period) ∧
      3 * ((P * (ρ : Int)) % p.period) ≤ 2 * (p.period : Int)) ∧
    ((p.period : Int) ≤ 3 * ((P * (ρ : Int) + b) % p.period) ∧
      3 * ((P * (ρ : Int) + b) % p.period) ≤ 2 * (p.period : Int))

theorem int_modEq_eq_of_twice_abs_lt {n x y : Int} (hx : 2 * |x| < n) (hy : 2 * |y| < n)
    (he : Int.ModEq n x y) : x = y := by
  have hx0 := neg_abs_le x
  have hx1 := le_abs_self x
  have hy0 := neg_abs_le y
  have hy1 := le_abs_self y
  exact int_modEq_eq_in_short_interval (A := -((n - 1) / 2)) (B := (n - 1) / 2)
    (by omega) (by omega) (by omega) he

theorem middle_third_phase_shift {L X b : Int} (hL : 0 < L) (hb : 2 * |b| < L)
    (hx : L ≤ 3 * (X % L) ∧ 3 * (X % L) ≤ 2 * L)
    (hy : L ≤ 3 * ((X + b) % L) ∧ 3 * ((X + b) % L) ≤ 2 * L) :
    (X + b) % L = X % L + b := by
  have hdiff : 2 * |(X + b) % L - X % L| < L := by
    by_cases hd : 0 ≤ (X + b) % L - X % L
    · rw [abs_of_nonneg hd]
      omega
    · rw [abs_of_neg (by omega : (X + b) % L - X % L < 0)]
      omega
  have hmod : Int.ModEq L ((X + b) % L - X % L) b := by
    have h := (Int.mod_modEq (X + b) L).sub (Int.mod_modEq X L)
    simpa only [add_sub_cancel_left] using h
  have he := int_modEq_eq_of_twice_abs_lt hdiff hb hmod
  omega


theorem integer_box_affine_of_constant_steps {I : Type*} [Fintype I] [DecidableEq I]
    (m : I → Nat) (f : (I → Nat) → Int) (δ : I → Int)
    (hstep : ∀ v : I → Nat, (∀ i, v i ≤ m i) → ∀ i, v i < m i →
      f (Function.update v i (v i + 1)) - f v = δ i) :
    ∀ v : I → Nat, (∀ i, v i ≤ m i) →
      f v = f (fun _ => 0) + ∑ i, (v i : Int) * δ i := by
  classical
  have hmain : ∀ n : Nat, ∀ v : I → Nat, (∑ i, v i) = n → (∀ i, v i ≤ m i) →
      f v = f (fun _ => 0) + ∑ i, (v i : Int) * δ i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hvn hv
      by_cases hz : ∀ i, v i = 0
      · have he : v = fun _ => 0 := funext hz
        simp [he]
      · obtain ⟨i, hi⟩ := not_forall.mp hz
        have hipos : 0 < v i := Nat.pos_of_ne_zero hi
        let w : I → Nat := Function.update v i (v i - 1)
        have hwi : w i = v i - 1 := by simp [w]
        have hwle : ∀ j, w j ≤ v j := by
          intro j
          by_cases hj : j = i
          · subst j; simp [w]
          · simp [w, Function.update_of_ne hj]
        have hwm : ∀ j, w j ≤ m j := fun j => (hwle j).trans (hv j)
        have hsumlt : (∑ j, w j) < n := by
          rw [← hvn]
          apply Finset.sum_lt_sum (fun j _ => hwle j)
          exact ⟨i, Finset.mem_univ i, by omega⟩
        have hw := ih _ hsumlt w rfl hwm
        have hup : Function.update w i (w i + 1) = v := by
          ext j
          by_cases hj : j = i
          · subst j; simp [w, Nat.sub_add_cancel hipos]
          · simp [w, hj]
        have hs := hstep w hwm i (by have h := hv i; omega)
        rw [hup] at hs
        have hsum : (∑ j, (v j : Int) * δ j) =
            (∑ j, (w j : Int) * δ j) + δ i := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          have he : (∑ j ∈ Finset.univ.erase i, (v j : Int) * δ j) =
              ∑ j ∈ Finset.univ.erase i, (w j : Int) * δ j := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [w, (Finset.mem_erase.mp hj).1]
          rw [he, hwi]
          have hc : (v i : Int) = ((v i - 1 : Nat) : Int) + 1 := by omega
          rw [hc]
          ring
        rw [hsum]
        omega
  intro v hv
  exact hmain _ v rfl hv

theorem integer_box_affine_in_short_arc {I : Type*} [Fintype I] [DecidableEq I]
    (m : I → Nat) (hm : ∀ i, 0 < m i) (f : (I → Nat) → Int)
    (n A B : Int) (hwidth : 2 * (B - A) < n)
    (hf : ∀ v : I → Nat, (∀ i, v i ≤ m i) → A ≤ f v ∧ f v ≤ B)
    (hstep : ∀ v : I → Nat, (∀ i, v i ≤ m i) → ∀ i, v i < m i →
      Int.ModEq n (f (Function.update v i (v i + 1)) - f v)
        (f (Function.update (fun _ => 0) i 1) - f (fun _ => 0))) :
    ∃ δ : I → Int,
      (∀ i, δ i = f (Function.update (fun _ => 0) i 1) - f (fun _ => 0)) ∧
      (∀ v : I → Nat, (∀ i, v i ≤ m i) →
        f v = f (fun _ => 0) + ∑ i, (v i : Int) * δ i) ∧
      ∑ i, (m i : Int) * |δ i| ≤ B - A := by
  classical
  let δ : I → Int := fun i => f (Function.update (fun _ => 0) i 1) - f (fun _ => 0)
  have hzero : ∀ i, (0 : Nat) ≤ m i := fun _ => Nat.zero_le _
  have hunit : ∀ i j, Function.update (fun _ : I => 0) i 1 j ≤ m j := by
    intro i j
    by_cases hj : j = i
    · subst j; simpa using Nat.succ_le_of_lt (hm i)
    · simp [hj]
  have hconst : ∀ v : I → Nat, (∀ i, v i ≤ m i) → ∀ i, v i < m i →
      f (Function.update v i (v i + 1)) - f v = δ i := by
    intro v hv i hi
    have hup : ∀ j, Function.update v i (v i + 1) j ≤ m j := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hi
      · simpa [hj] using hv j
    exact int_modular_steps_eq_in_short_arc hwidth (hf v hv) (hf _ hup)
      (hf _ hzero) (hf _ (hunit i)) (hstep v hv i hi)
  have ha := integer_box_affine_of_constant_steps m f δ hconst
  refine ⟨δ, fun _ => rfl, ha, ?_⟩
  apply affine_integer_box_width m δ (f (fun _ => 0)) A B
  intro v hv
  rw [← ha v hv]
  exact hf v hv

def ParameterFamily.IsGridMap {q N : Nat} (p : ParameterFamily q N) (h : Fin 5)
    (ρ : (Fin N → Nat) → Nat) : Prop :=
  ∀ y : Fin N → Nat, (∀ i, y i ≤ gridBound (crtFactor q (p.kappa i)) h) →
    ρ y < p.period ∧ p.GenericResidue (ρ y) ∧ (ρ y) % 5 = (2 + 3 * h.val) % 5 ∧
      ∀ i, p.kappa i * ρ y % p.orientation i.succ = 2 + 3 * h.val + 15 * y i

theorem exists_generic_grid_map {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (h : Fin 5) : ∃ ρ : (Fin N → Nat) → Nat, p.IsGridMap h ρ := by
  classical
  choose ρ hρ using fun y : Fin N → Nat => exists_generic_grid_class hq p h
    (fun i => min (y i) (gridBound (crtFactor q (p.kappa i)) h)) (fun _ => min_le_right _ _)
  refine ⟨ρ, ?_⟩
  intro y hy
  have hmin : ∀ i, min (y i) (gridBound (crtFactor q (p.kappa i)) h) = y i :=
    fun i => min_eq_left (hy i)
  simpa only [hmin] using hρ y

theorem parameter_grid_parallelogram {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    {h : Fin 5} {ρ : (Fin N → Nat) → Nat} (hρ : p.IsGridMap h ρ)
    {v₁ v₂ v₃ v₄ : Fin N → Nat}
    (h₁ : ∀ i, v₁ i ≤ gridBound (crtFactor q (p.kappa i)) h)
    (h₂ : ∀ i, v₂ i ≤ gridBound (crtFactor q (p.kappa i)) h)
    (h₃ : ∀ i, v₃ i ≤ gridBound (crtFactor q (p.kappa i)) h)
    (h₄ : ∀ i, v₄ i ≤ gridBound (crtFactor q (p.kappa i)) h)
    (hadd : ∀ i, v₁ i + v₂ i = v₃ i + v₄ i) :
    Nat.ModEq p.period (ρ v₁ + ρ v₂) (ρ v₃ + ρ v₄) := by
  obtain ⟨_, hg₁, hb₁, hc₁⟩ := hρ v₁ h₁
  obtain ⟨_, hg₂, hb₂, hc₂⟩ := hρ v₂ h₂
  obtain ⟨_, hg₃, hb₃, hc₃⟩ := hρ v₃ h₃
  obtain ⟨_, hg₄, hb₄, hc₄⟩ := hρ v₄ h₄
  apply parameter_coordinates_determine_class hq p
  · change (ρ v₁ + ρ v₂) % 3 = (ρ v₃ + ρ v₄) % 3
    rw [Nat.add_mod (ρ v₁) (ρ v₂), Nat.add_mod (ρ v₃) (ρ v₄),
      hg₁.1, hg₂.1, hg₃.1, hg₄.1]
  · change (ρ v₁ + ρ v₂) % 5 = (ρ v₃ + ρ v₄) % 5
    rw [Nat.add_mod (ρ v₁) (ρ v₂), Nat.add_mod (ρ v₃) (ρ v₄), hb₁, hb₂, hb₃, hb₄]
  · intro i
    simp only [Nat.mul_add]
    rw [Nat.add_mod (p.kappa i * ρ v₁) (p.kappa i * ρ v₂),
      Nat.add_mod (p.kappa i * ρ v₃) (p.kappa i * ρ v₄), hc₁ i, hc₂ i, hc₃ i, hc₄ i]
    congr 1
    have he := hadd i
    omega

theorem parameter_grid_step_congr {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    {h : Fin 5} {ρ : (Fin N → Nat) → Nat} (hρ : p.IsGridMap h ρ)
    {v : Fin N → Nat} (hv : ∀ i, v i ≤ gridBound (crtFactor q (p.kappa i)) h)
    (i : Fin N) (hi : v i < gridBound (crtFactor q (p.kappa i)) h) :
    Nat.ModEq p.period
      (ρ (Function.update v i (v i + 1)) + ρ (fun _ => 0))
      (ρ v + ρ (Function.update (fun _ => 0) i 1)) := by
  classical
  apply parameter_grid_parallelogram hq p hρ
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hi
    · simpa [hj] using hv j
  · exact fun _ => Nat.zero_le _
  · exact hv
  · intro j
    by_cases hj : j = i
    · subst j; simp; omega
    · simp [hj]
  · intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]

theorem int_residue_step_congr {n x y z w P : Int}
    (he : Int.ModEq n (y + z) (x + w)) :
    Int.ModEq n ((P * y) % n - (P * x) % n)
      ((P * w) % n - (P * z) % n) := by
  have hm := (he.mul_left P).sub (Int.ModEq.refl (P * x + P * z))
  have hs : Int.ModEq n (P * y - P * x) (P * w - P * z) := by
    convert hm using 1 <;> ring
  exact ((Int.mod_modEq _ _).sub (Int.mod_modEq _ _)).trans
    (hs.trans ((Int.mod_modEq _ _).sub (Int.mod_modEq _ _)).symm)

theorem parameter_grid_bounds_pos {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (h : Fin 5) (i : Fin N) : 0 < gridBound (crtFactor q (p.kappa i)) h := by
  have hd := crtFactor_ge_kappa (κ := p.kappa i) hq (by have hi := p.large i; omega)
  have hlarge := p.large i
  have hd15 := crtFactor_mod_fifteen q (p.kappa i)
  unfold gridBound
  split_ifs <;> omega

theorem middleThirdCharacter_grid_affine {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    {P b : Int} (hc : p.MiddleThirdCharacter P b) (h : Fin 5)
    {ρ : (Fin N → Nat) → Nat} (hρ : p.IsGridMap h ρ) :
    ∃ δ : Fin N → Int,
      (∀ i, δ i = (P * (ρ (Function.update (fun _ => 0) i 1) : Int)) % p.period -
        (P * (ρ (fun _ => 0) : Int)) % p.period) ∧
      (∀ v : Fin N → Nat, (∀ i, v i ≤ gridBound (crtFactor q (p.kappa i)) h) →
        (P * (ρ v : Int)) % p.period = (P * (ρ (fun _ => 0) : Int)) % p.period +
          ∑ i, (v i : Int) * δ i) ∧
      3 * ∑ i, (gridBound (crtFactor q (p.kappa i)) h : Int) * |δ i| ≤ p.period := by
  classical
  let L : Int := p.period
  let A : Int := L / 3
  let B : Int := 2 * L / 3
  let f : (Fin N → Nat) → Int := fun v => (P * (ρ v : Int)) % L
  have hL : 0 < L := by dsimp [L]; exact_mod_cast parameter_period_pos p
  have hdiv : L % 3 = 0 := by
    exact Int.emod_eq_zero_of_dvd (by dsimp [L]; exact_mod_cast three_dvd_parameter_period p)
  have hA : 3 * A = L := by dsimp [A]; omega
  have hB : 3 * B = 2 * L := by dsimp [B]; omega
  have hf : ∀ v : Fin N → Nat,
      (∀ i, v i ≤ gridBound (crtFactor q (p.kappa i)) h) → A ≤ f v ∧ f v ≤ B := by
    intro v hv
    have hr := hρ v hv
    have he := (hc (ρ v) hr.1 hr.2.1).1
    change L ≤ 3 * f v ∧ 3 * f v ≤ 2 * L at he
    omega
  obtain ⟨δ, hδ, ha, hw⟩ := integer_box_affine_in_short_arc
    (fun i => gridBound (crtFactor q (p.kappa i)) h) (parameter_grid_bounds_pos hq p h)
    f L A B (by omega) hf (by
      intro v hv i hi
      apply int_residue_step_congr
      simpa only [Nat.cast_add] using
        (Int.natCast_modEq_iff.mpr (parameter_grid_step_congr hq p hρ hv i hi)))
  exact ⟨δ, hδ, ha, by change 3 * _ ≤ L; omega⟩

def ParameterFamily.complementFactor {q N : Nat} (p : ParameterFamily q N) (i : Fin N) : Nat :=
  ∏ j ∈ Finset.univ.erase i, crtFactor q (p.kappa j)

theorem parameter_complement_pos {q N : Nat} (p : ParameterFamily q N) (i : Fin N) :
    0 < p.complementFactor i :=
  Finset.prod_pos (fun j _ => crtFactor_pos q (p.kappa j))

theorem parameter_period_complement {q N : Nat} (p : ParameterFamily q N) (i : Fin N) :
    p.period = 15 * p.complementFactor i * crtFactor q (p.kappa i) := by
  unfold ParameterFamily.period ParameterFamily.complementFactor
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  ring

theorem parameter_complement_coprime {q N : Nat} (p : ParameterFamily q N) (i : Fin N) :
    (crtFactor q (p.kappa i)).Coprime (p.complementFactor i) :=
  Nat.Coprime.prod_right (fun _ hj => p.coprime (Finset.mem_erase.mp hj).1.symm)

theorem parameter_step_divisible {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (i : Fin N) {s₀ s₁ : Nat} (h15 : Nat.ModEq 15 s₀ s₁)
    (hoff : ∀ j, j ≠ i →
      p.kappa j * s₀ % p.orientation j.succ = p.kappa j * s₁ % p.orientation j.succ) :
    ((15 * p.complementFactor i : Nat) : Int) ∣ ((s₁ : Int) - (s₀ : Int)) := by
  have hd : ∀ j ∈ Finset.univ.erase i, Nat.ModEq (crtFactor q (p.kappa j)) s₀ s₁ := by
    intro j hj
    have hκ := kappa_coprime_crtFactor (κ := p.kappa j) hq
      (by have h := p.large j; omega) (p.mod_aux j)
    have he : Nat.ModEq (5 * crtFactor q (p.kappa j)) (p.kappa j * s₀) (p.kappa j * s₁) :=
      hoff j (Finset.mem_erase.mp hj).1
    exact Nat.ModEq.cancel_left_of_coprime hκ.symm
      (he.of_dvd (dvd_mul_left (crtFactor q (p.kappa j)) 5))
  have hprod : Nat.ModEq (p.complementFactor i) s₀ s₁ :=
    modEq_finset_product (Finset.univ.erase i) (fun j => crtFactor q (p.kappa j)) p.coprime hd
  have hcop : (15 : Nat).Coprime (p.complementFactor i) :=
    Nat.Coprime.prod_right (fun j _ =>
      (coprime_of_remainder_one (crtFactor_mod_fifteen q (p.kappa j))).symm)
  exact (Int.natCast_modEq_iff.mpr ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨h15, hprod⟩)).dvd

theorem parameter_step_inverse {q N : Nat} (p : ParameterFamily q N) (i : Fin N)
    {η τ : Int} (hη : η = (15 * p.complementFactor i : Nat) * τ)
    (hstep : Int.ModEq (5 * crtFactor q (p.kappa i)) ((p.kappa i : Int) * η) 15) :
    Int.ModEq (crtFactor q (p.kappa i))
      ((p.kappa i : Int) * p.complementFactor i * τ) 1 := by
  let d := crtFactor q (p.kappa i)
  let Q := p.complementFactor i
  have hcancel : Int.ModEq (d : Int) (3 * ((p.kappa i : Int) * Q * τ)) 3 := by
    apply Int.ModEq.mul_left_cancel' (by norm_num : (5 : Int) ≠ 0)
    rw [hη] at hstep
    convert hstep using 1 <;> push_cast
    ring
  have hcop : (d : Int).gcd 3 = 1 := by
    have hd3 : d % 3 = 1 := by have h := crtFactor_mod_fifteen q (p.kappa i); dsimp [d]; omega
    have hc : d.Coprime 3 := coprime_of_remainder_one hd3
    exact_mod_cast hc
  change Int.ModEq (d : Int) (3 * ((p.kappa i : Int) * Q * τ)) (3 * 1) at hcancel
  have h := Int.ModEq.cancel_left_div_gcd
    (show (0 : Int) < d by exact_mod_cast crtFactor_pos q (p.kappa i)) hcancel
  simpa only [hcop, Nat.cast_one, Int.ediv_one] using h

theorem parameter_phase_difference_coefficient {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) (i : Fin N) {s₀ s₁ : Nat} (P : Int)
    (h15 : Nat.ModEq 15 s₀ s₁)
    (hoff : ∀ j, j ≠ i →
      p.kappa j * s₀ % p.orientation j.succ = p.kappa j * s₁ % p.orientation j.succ)
    (hstep : Int.ModEq (5 * crtFactor q (p.kappa i))
      ((p.kappa i : Int) * ((s₁ : Int) - s₀)) 15) :
    ∃ z : Int,
      (P * (s₁ : Int)) % p.period - (P * (s₀ : Int)) % p.period =
        ((15 * p.complementFactor i : Nat) : Int) * z ∧
      Int.ModEq (crtFactor q (p.kappa i)) P
        (z * (p.kappa i : Int) * p.complementFactor i) := by
  let c : Int := (15 * p.complementFactor i : Nat)
  let d : Int := crtFactor q (p.kappa i)
  let δ : Int := (P * (s₁ : Int)) % p.period - (P * (s₀ : Int)) % p.period
  obtain ⟨τ, hτ⟩ := parameter_step_divisible hq p i h15 hoff
  have hinv := parameter_step_inverse p i hτ hstep
  have hL : (p.period : Int) = c * d := by
    dsimp [c, d]
    exact_mod_cast parameter_period_complement p i
  have hc : c ≠ 0 := by
    dsimp [c]
    have h := parameter_complement_pos p i
    positivity
  have he : Int.ModEq (p.period : Int) δ (c * (P * τ)) := by
    have h := (Int.mod_modEq (P * (s₁ : Int)) p.period).sub
      (Int.mod_modEq (P * (s₀ : Int)) p.period)
    convert h using 1
    rw [← mul_sub, hτ]
    dsimp [c]
    ring
  have hdvd : c ∣ δ := by
    apply ((he.of_dvd (by rw [hL]; exact dvd_mul_right c d)).dvd_iff).mpr
    exact dvd_mul_right c (P * τ)
  obtain ⟨z, hz⟩ := hdvd
  have hzmod : Int.ModEq d z (P * τ) := by
    apply Int.ModEq.mul_left_cancel' hc
    rwa [← hL, ← hz]
  have hP : Int.ModEq d P (z * (p.kappa i : Int) * p.complementFactor i) := by
    have h₁ := hzmod.mul_right ((p.kappa i : Int) * p.complementFactor i)
    have h₂ := hinv.mul_left P
    have h₃ : Int.ModEq d (z * (p.kappa i : Int) * p.complementFactor i) P := by
      convert h₁.trans (by convert h₂ using 1; ring) using 1 <;> ring
    exact h₃.symm
  exact ⟨z, hz, hP⟩

theorem parameter_grid_unit_coefficient {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) {h : Fin 5} {ρ : (Fin N → Nat) → Nat}
    (hρ : p.IsGridMap h ρ) (P : Int) (i : Fin N) :
    ∃ z : Int,
      (P * (ρ (Function.update (fun _ => 0) i 1) : Int)) % p.period -
        (P * (ρ (fun _ => 0) : Int)) % p.period =
        ((15 * p.complementFactor i : Nat) : Int) * z ∧
      Int.ModEq (crtFactor q (p.kappa i)) P
        (z * (p.kappa i : Int) * p.complementFactor i) := by
  classical
  have hzero := hρ (fun _ => 0) (fun _ => Nat.zero_le _)
  have hunit := hρ (Function.update (fun _ => 0) i 1) (by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using Nat.succ_le_of_lt (parameter_grid_bounds_pos hq p h i)
    · simp [hj])
  apply parameter_phase_difference_coefficient hq p i P
  · apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (3 : Nat).Coprime 5)).mp
    exact ⟨hzero.2.1.1.trans hunit.2.1.1.symm, hzero.2.2.1.trans hunit.2.2.1.symm⟩
  · intro j hj
    rw [hzero.2.2.2 j, hunit.2.2.2 j]
    simp [hj]
  · have h₀ := (Int.natCast_modEq_iff.mpr
        (Nat.mod_modEq (p.kappa i * ρ (fun _ => 0)) (p.orientation i.succ))).symm
    have h₁ := (Int.natCast_modEq_iff.mpr
        (Nat.mod_modEq (p.kappa i * ρ (Function.update (fun _ => 0) i 1))
          (p.orientation i.succ))).symm
    rw [hzero.2.2.2 i] at h₀
    rw [hunit.2.2.2 i] at h₁
    simp only [Function.update_self] at h₁
    have he := h₁.sub h₀
    change Int.ModEq ((5 * crtFactor q (p.kappa i) : Nat) : Int) _ _ at he
    convert he using 1 <;> push_cast <;> ring

theorem parameter_grid_weight_large {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (i : Fin N) :
    p.period < 6 * (gridBound (crtFactor q (p.kappa i)) 0 * (15 * p.complementFactor i)) := by
  let d := crtFactor q (p.kappa i)
  let c := 15 * p.complementFactor i
  have hd : 2 < d := by
    have he := crtFactor_ge_kappa (κ := p.kappa i) hq (by have hi := p.large i; omega)
    have hi := p.large i
    dsimp [d]
    omega
  have hm : 3 * gridBound d 0 + 1 = d := by
    have hd15 := crtFactor_mod_fifteen q (p.kappa i)
    dsimp [gridBound, d]
    omega
  have he : p.period = c * d := parameter_period_complement p i
  have hc : 0 < c := Nat.mul_pos (by decide) (parameter_complement_pos p i)
  change p.period < 6 * (gridBound d 0 * c)
  nlinarith only [hm, he, hc, hd]

theorem middleThirdCharacter_sparse_coefficients {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) {P b : Int} (hchar : p.MiddleThirdCharacter P b) :
    ∃ z : Fin N → Int,
      (∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1) ∧
      (∀ i j, z i ≠ 0 → z j ≠ 0 → i = j) ∧
      (∀ i, Int.ModEq (crtFactor q (p.kappa i)) P
        (z i * (p.kappa i : Int) * p.complementFactor i)) ∧
      (∀ i, z i = 0 → (crtFactor q (p.kappa i) : Int) ∣ P) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_generic_grid_map hq p 0
  obtain ⟨δ, hδ, _, hwidth⟩ := middleThirdCharacter_grid_affine hq p hchar 0 hρ
  choose z hz hzmod using parameter_grid_unit_coefficient hq p hρ P
  have hd : ∀ i, δ i = ((15 * p.complementFactor i : Nat) : Int) * z i := by
    intro i
    exact (hδ i).trans (hz i)
  let w : Fin N → Nat := fun i =>
    gridBound (crtFactor q (p.kappa i)) 0 * (15 * p.complementFactor i)
  have hsum : (∑ i, (gridBound (crtFactor q (p.kappa i)) 0 : Int) * |δ i|) =
      ((∑ i, w i * (z i).natAbs : Nat) : Int) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [hd i, abs_mul]
    simp only [abs_of_nonneg (Int.natCast_nonneg _)]
    dsimp [w]
    ring
  rw [hsum] at hwidth
  have hnat : 3 * ∑ i, w i * (z i).natAbs ≤ p.period := by exact_mod_cast hwidth
  obtain ⟨habs, hone⟩ := sparse_integer_coefficients_of_weighted_bound p.period w z
    (parameter_grid_weight_large hq p) hnat
  refine ⟨z, fun i => int_eq_zero_or_unit_of_natAbs_le_one (habs i), hone, hzmod, ?_⟩
  intro i hi
  have he := hzmod i
  rw [hi, zero_mul, zero_mul] at he
  exact Int.modEq_zero_iff_dvd.mp he

theorem middleThirdCharacter_coefficient_cases {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) {P b : Int} (hchar : p.MiddleThirdCharacter P b) :
    (∀ i, (crtFactor q (p.kappa i) : Int) ∣ P) ∨
      ∃ i, (∀ j, j ≠ i → (crtFactor q (p.kappa j) : Int) ∣ P) ∧
        (Int.ModEq (crtFactor q (p.kappa i)) P
          ((p.kappa i : Int) * p.complementFactor i) ∨
         Int.ModEq (crtFactor q (p.kappa i)) P
          (-((p.kappa i : Int) * p.complementFactor i))) := by
  classical
  obtain ⟨z, hz, hone, hmod, hdiv⟩ := middleThirdCharacter_sparse_coefficients hq p hchar
  by_cases hall : ∀ i, z i = 0
  · exact Or.inl (fun i => hdiv i (hall i))
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    refine Or.inr ⟨i, ?_, ?_⟩
    · intro j hj
      apply hdiv j
      by_contra hjz
      exact hj (hone j i hjz hi)
    · rcases hz i with hzero | hpos | hneg
      · exact False.elim (hi hzero)
      · left; simpa only [hpos, one_mul] using hmod i
      · right; simpa only [hneg, neg_one_mul, neg_mul, one_mul] using hmod i

theorem first_phase_coefficient_fifteen {d t : Int} (hd : 8 < d)
    (hzero : 5 * d ≤ (10 * d + 2 * t * d + 2) % (15 * d) ∧
      (10 * d + 2 * t * d + 2) % (15 * d) ≤ 5 * d + 20)
    (hone : 5 * d ≤ (10 * d + 5 * t * d + 5) % (15 * d) ∧
      (10 * d + 5 * t * d + 5) % (15 * d) ≤ 5 * d + 20) :
    t % 15 = 5 := by
  let a := (10 * d + 2 * t * d + 2) % (15 * d)
  let c := (10 * d + 5 * t * d + 5) % (15 * d)
  let qa := (10 * d + 2 * t * d + 2) / (15 * d)
  let qc := (10 * d + 5 * t * d + 5) / (15 * d)
  have ha : a + 15 * d * qa = 10 * d + 2 * t * d + 2 :=
    Int.emod_add_mul_ediv _ _
  have hc : c + 15 * d * qc = 10 * d + 5 * t * d + 5 :=
    Int.emod_add_mul_ediv _ _
  change 5 * d ≤ a ∧ a ≤ 5 * d + 20 at hzero
  change 5 * d ≤ c ∧ c ≤ 5 * d + 20 at hone
  let u := qc - qa
  have he : 3 * d * (t - 5 * u) = c - a - 3 := by dsimp [u]; nlinarith only [ha, hc]
  have hz : t - 5 * u = 0 := by
    rcases lt_trichotomy (t - 5 * u) 0 with hneg | hzero | hpos
    · have hle : t - 5 * u ≤ -1 := by omega
      nlinarith
    · exact hzero
    · have hle : 1 ≤ t - 5 * u := by omega
      nlinarith
  have ht : t = 5 * u := by omega
  have he' : 5 * d * (2 + 2 * u - 3 * qa) = a - 2 := by
    rw [ht] at ha
    nlinarith only [ha]
  have hv : 2 + 2 * u - 3 * qa = 1 := by
    rcases lt_trichotomy (2 + 2 * u - 3 * qa) 1 with hneg | heq | hpos
    · have hle : 2 + 2 * u - 3 * qa ≤ 0 := by omega
      nlinarith
    · exact heq
    · have hle : 2 ≤ 2 + 2 * u - 3 * qa := by omega
      nlinarith
  omega

theorem middle_third_progression_first_bound {d A : Int} (hd : 8 < d) {M : Nat}
    (hM : 0 < M) (hf : ∀ y : Nat, y ≤ M →
      5 * d ≤ (A + 15 * (y : Int)) % (15 * d) ∧
      (A + 15 * (y : Int)) % (15 * d) ≤ 10 * d) :
    A % (15 * d) + 15 * (M : Int) ≤ 10 * d := by
  let f : Nat → Int := fun y => (A + 15 * (y : Int)) % (15 * d)
  obtain ⟨δ, hδ, ha, _⟩ := integer_progression_affine_in_short_arc hM
    (n := 15 * d) (A := 5 * d) (B := 10 * d) (d := 15) (by omega) f hf (by
      intro y _
      have he := (Int.mod_modEq (A + 15 * ((y + 1 : Nat) : Int)) (15 * d)).sub
        (Int.mod_modEq (A + 15 * (y : Int)) (15 * d))
      convert he using 1
      push_cast
      ring)
  have hzero := hf 0 (by omega)
  have hone := hf 1 (by omega)
  have heone := ha 1 (by omega)
  have he : δ = 15 := by
    apply int_modEq_eq_in_short_interval (A := -(5 * d)) (B := 5 * d)
      (by omega) ?_ (by omega) hδ
    dsimp [f] at heone
    norm_num at hzero hone heone
    omega
  have heM := ha M le_rfl
  have hlast := hf M le_rfl
  rw [he] at heM
  dsimp [f] at heM
  norm_num at heM
  nlinarith only [heM, hlast.2]

theorem middle_third_grid_first_bound {d : Nat} (hd : 8 < d) (hd15 : d % 15 = 1)
    (h : Fin 5) (A : Int)
    (hf : ∀ y : Nat, y ≤ gridBound d h →
      5 * (d : Int) ≤ (A + 15 * (y : Int)) % (15 * (d : Int)) ∧
      (A + 15 * (y : Int)) % (15 * (d : Int)) ≤ 10 * (d : Int)) :
    5 * (d : Int) ≤ A % (15 * (d : Int)) ∧ A % (15 * (d : Int)) ≤ 5 * (d : Int) + 20 := by
  have hM : 0 < gridBound d h := by unfold gridBound; split_ifs <;> omega
  have hwidth : 5 * (d : Int) - 20 ≤ 15 * (gridBound d h : Int) := by
    unfold gridBound
    split_ifs <;> omega
  have he := middle_third_progression_first_bound (by exact_mod_cast hd) hM hf
  have hzero := hf 0 (Nat.zero_le _)
  norm_num at hzero
  exact ⟨hzero.1, by omega⟩

theorem one_coordinate_frequency_parameter {d : Nat} (hd : 8 < d) (hd15 : d % 15 = 1)
    (t : Int) (hf : ∀ h : Fin 5, ∀ y : Nat, y ≤ gridBound d h →
      5 * (d : Int) ≤ (10 * (d : Int) + t * (2 + 3 * (h.val : Int)) * d +
        (2 + 3 * (h.val : Int)) + 15 * (y : Int)) % (15 * (d : Int)) ∧
      (10 * (d : Int) + t * (2 + 3 * (h.val : Int)) * d +
        (2 + 3 * (h.val : Int)) + 15 * (y : Int)) % (15 * (d : Int)) ≤ 10 * (d : Int)) :
    t % 15 = 5 := by
  have hzero := middle_third_grid_first_bound hd hd15 0
    (10 * (d : Int) + t * 2 * d + 2) (by simpa using hf 0)
  have hone := middle_third_grid_first_bound hd hd15 1
    (10 * (d : Int) + t * 5 * d + 5) (by simpa using hf 1)
  apply first_phase_coefficient_fifteen (d := (d : Int)) (by exact_mod_cast hd)
  · simpa only [mul_comm t 2] using hzero
  · simpa only [mul_comm t 5] using hone

theorem parameter_product_dvd_integer {q N : Nat} (p : ParameterFamily q N)
    (S : Finset (Fin N)) {P : Int}
    (hdiv : ∀ i ∈ S, (crtFactor q (p.kappa i) : Int) ∣ P) :
    ((∏ i ∈ S, crtFactor q (p.kappa i) : Nat) : Int) ∣ P := by
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (p.coprime hij).isCoprime
  · exact hdiv

theorem middleThirdCharacter_inactive_frequency {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) {P b : Int} (hchar : p.MiddleThirdCharacter P b)
    (hdiv : ∀ i, (crtFactor q (p.kappa i) : Int) ∣ P) :
    Int.ModEq p.period P ((5 * ∏ i : Fin N, crtFactor q (p.kappa i) : Nat) : Int) ∨
      Int.ModEq p.period P ((10 * ∏ i : Fin N, crtFactor q (p.kappa i) : Nat) : Int) := by
  let D := ∏ i : Fin N, crtFactor q (p.kappa i)
  have hD : (0 : Int) < D := by
    exact_mod_cast (Finset.prod_pos (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
      crtFactor_pos q (p.kappa i)))
  obtain ⟨T, hP⟩ := parameter_product_dvd_integer p Finset.univ (fun i _ => hdiv i)
  change P = (D : Int) * T at hP
  have hphase : ∀ h : Fin 5, 5 ≤ (T * (2 + 3 * (h.val : Int))) % 15 ∧
      (T * (2 + 3 * (h.val : Int))) % 15 ≤ 10 := by
    intro h
    obtain ⟨ρ, hρ, hgen, hρ5⟩ := generic_residue_in_each_block hq p h
    have hρ15 : Nat.ModEq 15 ρ (2 + 3 * h.val) := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (3 : Nat).Coprime 5)).mp
      refine ⟨?_, hρ5⟩
      change ρ % 3 = (2 + 3 * h.val) % 3
      rw [hgen.1]
      omega
    have he : (P * (ρ : Int)) % p.period = (D : Int) * ((T * (ρ : Int)) % 15) := by
      rw [hP]
      change ((D : Int) * T * (ρ : Int)) % ((15 * D : Nat) : Int) = _
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_comm (15 : Int) (D : Int)]
      exact Int.mul_emod_mul_of_pos _ _ hD
    have hm : (T * (ρ : Int)) % 15 = (T * (2 + 3 * (h.val : Int))) % 15 := by
      have hm := (Int.natCast_modEq_iff.mpr hρ15).mul_left T
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hm.eq
    have hb := (hchar ρ hρ hgen).1
    rw [he, hm] at hb
    change (15 * D : Nat) ≤ 3 * ((D : Int) * _) ∧
      3 * ((D : Int) * _) ≤ 2 * ((15 * D : Nat) : Int) at hb
    push_cast at hb
    constructor <;> nlinarith
  have h₀ := hphase 0
  have h₁ := hphase 1
  have h₂ := hphase 2
  norm_num at h₀ h₁ h₂
  have hT : T % 15 = 5 ∨ T % 15 = 10 := by
    rw [((Int.mod_modEq T 15).mul_right 2).symm.eq] at h₀
    rw [((Int.mod_modEq T 15).mul_right 5).symm.eq] at h₁
    rw [((Int.mod_modEq T 15).mul_right 8).symm.eq] at h₂
    have hlo := Int.emod_nonneg T (by decide : (15 : Int) ≠ 0)
    have hhi := Int.emod_lt_of_pos T (by decide : (0 : Int) < 15)
    interval_cases hr : T % 15 <;> omega
  rcases hT with hT | hT
  · left
    have hm : Int.ModEq 15 T 5 := by simpa [Int.ModEq] using hT
    have he := hm.mul_left' (c := (D : Int))
    rw [hP]
    convert he using 1 <;> dsimp [ParameterFamily.period, D] <;> push_cast <;> ring
  · right
    have hm : Int.ModEq 15 T 10 := by simpa [Int.ModEq] using hT
    have he := hm.mul_left' (c := (D : Int))
    rw [hP]
    convert he using 1 <;> dsimp [ParameterFamily.period, D] <;> push_cast <;> ring

theorem characterDeficit_three_mul_neg_one {n : Nat} (hn : n % 3 = 1) {K : Int}
    (hK : Int.ModEq n (3 * K) (-1)) : characterDeficit n K = 1 := by
  have hn' : (n : Int) = 3 * ((n / 3 : Nat) : Int) + 1 := by omega
  have hcanon : Int.ModEq n (3 * ((n / 3 : Nat) : Int)) (-1) := by
    apply Int.modEq_of_dvd
    refine ⟨-1, ?_⟩
    nlinarith only [hn']
  have hcop : (n : Int).gcd 3 = 1 := by exact_mod_cast coprime_of_remainder_one hn
  have hmod : Int.ModEq n K ((n / 3 : Nat) : Int) := by
    have he := Int.ModEq.cancel_left_div_gcd (show (0 : Int) < n by omega)
      (hK.trans hcanon.symm)
    simpa only [hcop, Nat.cast_one, Int.ediv_one] using he
  rw [characterDeficit_congr hmod]
  convert canonical_deficit_one (n / 3) using 1
  congr 1
  omega

theorem constant_frequency_three_mul {n C K P b : Int} (hC : 0 < C) (hn : n % 3 = 1)
    (hfreq : Int.ModEq (3 * C) P C) (hidentity : K * (3 * C) = P * n + b)
    (hb : 2 * |b| < 3 * C) : Int.ModEq n (3 * K) (-1) := by
  obtain ⟨a, ha⟩ := hfreq.dvd
  have hP : P = C - 3 * C * a := by omega
  let z := 3 * (K + a * n) - n
  have hbz : b = C * z := by
    dsimp [z]
    rw [hP] at hidentity
    nlinarith only [hidentity]
  have hb' : 2 * (C * |z|) < 3 * C := by
    rwa [hbz, abs_mul, abs_of_pos hC] at hb
  have habs : 2 * |z| < 3 := by nlinarith only [hC, hb']
  have hz : z = -1 := by
    have hz3 : z % 3 = 2 := by dsimp [z]; omega
    have hlo := neg_le_abs z
    have hhi := le_abs_self z
    omega
  apply Int.modEq_of_dvd
  refine ⟨3 * a - 1, ?_⟩
  dsimp [z] at hz
  nlinarith only [hz]

theorem constant_frequency_deficit {n : Nat} (hn : n % 3 = 1) {C K P b : Int}
    (hC : 0 < C) (hidentity : K * (3 * C) = P * (n : Int) + b)
    (hb : 2 * |b| < 3 * C)
    (hfreq : Int.ModEq (3 * C) P C ∨ Int.ModEq (3 * C) P (2 * C)) :
    characterDeficit n K = 1 := by
  have hn' : (n : Int) % 3 = 1 := by exact_mod_cast hn
  rcases hfreq with hf | hf
  · exact characterDeficit_three_mul_neg_one hn
      (constant_frequency_three_mul hC hn' hf hidentity hb)
  · have hf' : Int.ModEq (3 * C) (-P) C := by
      have he : Int.ModEq (3 * C) (-(2 * C)) C := by
        apply Int.modEq_of_dvd
        refine ⟨1, ?_⟩
        ring
      exact hf.neg.trans he
    have hid : (-K) * (3 * C) = (-P) * (n : Int) + (-b) := by nlinarith only [hidentity]
    have hb' : 2 * |-b| < 3 * C := by simpa only [abs_neg] using hb
    have he := characterDeficit_three_mul_neg_one hn
      (constant_frequency_three_mul hC hn' hf' hid hb')
    simpa only [characterDeficit_neg] using he

theorem cyclic_data_inactive_character {r : Nat} (p : CyclicIntegerData r) {K P b : Int}
    (hidentity : K * p.family.period = P * p.n + b)
    (hb : 2 * |b| < (p.family.period : Int)) (hchar : p.family.MiddleThirdCharacter P b)
    (hdiv : ∀ i, (crtFactor (3 * p.t + 1) (p.family.kappa i) : Int) ∣ P) :
    ∃ i, 0 < characterDeficit p.n (K * ((p.unitDirection i : ZMod p.n).val : Int)) := by
  let C : Int := (5 * ∏ i, crtFactor (3 * p.t + 1) (p.family.kappa i) : Nat)
  have hC : 0 < C := by
    dsimp [C]
    have hprod : 0 < ∏ i, crtFactor (3 * p.t + 1) (p.family.kappa i) :=
      Finset.prod_pos (fun i _ => crtFactor_pos _ (p.family.kappa i))
    positivity
  have hL : (p.family.period : Int) = 3 * C := by
    dsimp [C, ParameterFamily.period]
    push_cast
    ring
  have hf := middleThirdCharacter_inactive_frequency (by omega : 0 < 3 * p.t + 1)
    p.family hchar hdiv
  have hf' : Int.ModEq (3 * C) P C ∨ Int.ModEq (3 * C) P (2 * C) := by
    rw [hL] at hf
    have he : ((10 * ∏ i, crtFactor (3 * p.t + 1) (p.family.kappa i) : Nat) : Int) = 2 * C := by
      dsimp [C]
      push_cast
      ring
    rw [he] at hf
    exact hf
  have hd := constant_frequency_deficit p.order_three hC (by rwa [← hL]) (by rwa [← hL]) hf'
  refine ⟨0, ?_⟩
  rw [cyclic_data_unitDirection_val]
  have hz : p.family.orientation ⟨(0 : ZMod (3 * p.t + 1)).val, ZMod.val_lt 0⟩ = 1 := by
    simp [ParameterFamily.orientation]
  rw [hz, Nat.cast_one, mul_one, hd]
  decide

theorem active_frequency_parameter_form {q N : Nat} (p : ParameterFamily q N)
    (i : Fin N) {P : Int}
    (hoff : ∀ j, j ≠ i → (crtFactor q (p.kappa j) : Int) ∣ P)
    (hmod : Int.ModEq (crtFactor q (p.kappa i)) P
      ((p.kappa i : Int) * p.complementFactor i)) :
    ∃ t : Int, P = (p.complementFactor i : Int) *
      ((p.kappa i : Int) + (crtFactor q (p.kappa i) : Int) * t) := by
  obtain ⟨v, hv⟩ := parameter_product_dvd_integer p (Finset.univ.erase i)
    (fun j hj => hoff j (Finset.mem_erase.mp hj).1)
  change P = (p.complementFactor i : Int) * v at hv
  have hcancel : Int.ModEq (crtFactor q (p.kappa i)) v (p.kappa i) := by
    apply Int.modEq_of_dvd
    apply (parameter_complement_coprime p i).isCoprime.dvd_of_dvd_mul_left
    have he := hmod.dvd
    rw [hv] at he
    rw [show (p.complementFactor i : Int) * ((p.kappa i : Int) - v) =
      (p.kappa i : Int) * p.complementFactor i - (p.complementFactor i : Int) * v by ring]
    exact he
  obtain ⟨a, ha⟩ := hcancel.dvd
  refine ⟨-a, ?_⟩
  rw [hv]
  congr 1
  nlinarith only [ha]

theorem parameter_coordinate_phase_modEq {q N : Nat} (p : ParameterFamily q N)
    {s : Nat} (hgen : p.GenericResidue s) (i : Fin N) :
    Int.ModEq (15 * crtFactor q (p.kappa i)) ((p.kappa i : Int) * (s : Int))
      (10 * (crtFactor q (p.kappa i) : Int) +
        ((p.kappa i * s % p.orientation i.succ : Nat) : Int)) := by
  let d := crtFactor q (p.kappa i)
  let e := p.kappa i * s % p.orientation i.succ
  have hd3 : d % 3 = 1 := by have he := crtFactor_mod_fifteen q (p.kappa i); dsimp [d]; omega
  have he3 : e % 3 = 2 := hgen.2 i
  have h3 : Nat.ModEq 3 (p.kappa i * s) (10 * d + e) := by
    change (p.kappa i * s) % 3 = (10 * d + e) % 3
    rw [Nat.mul_mod (p.kappa i) s 3, p.mod_three i]
    omega
  have he : Nat.ModEq (5 * d) (p.kappa i * s) e :=
    (Nat.mod_modEq _ _).symm
  have h5d : Nat.ModEq (5 * d) (p.kappa i * s) (10 * d + e) := by
    apply he.trans
    convert (Nat.ModEq.modulus_mul_add (m := 5 * d) (a := 2) (b := e)).symm using 1
    ring
  have hcop : (3 : Nat).Coprime (5 * d) := by
    change Nat.gcd 3 (5 * d) = 1
    rw [Nat.gcd_rec]
    have ha3 : (5 * d) % 3 = 2 := by omega
    rw [ha3]
    decide
  have hall := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h3, h5d⟩
  have hc := Int.natCast_modEq_iff.mpr hall
  push_cast at hc
  convert hc using 1
  dsimp [d, e]
  ring

theorem parameter_active_phase_formula {q N : Nat} (p : ParameterFamily q N)
    (i : Fin N) {P t : Int}
    (hP : P = (p.complementFactor i : Int) *
      ((p.kappa i : Int) + (crtFactor q (p.kappa i) : Int) * t))
    {s y : Nat} {h : Fin 5} (hgen : p.GenericResidue s)
    (hs5 : s % 5 = (2 + 3 * h.val) % 5)
    (hcoord : p.kappa i * s % p.orientation i.succ = 2 + 3 * h.val + 15 * y) :
    (P * (s : Int)) % p.period = (p.complementFactor i : Int) *
      ((10 * (crtFactor q (p.kappa i) : Int) + t * (2 + 3 * (h.val : Int)) *
        crtFactor q (p.kappa i) + (2 + 3 * (h.val : Int)) + 15 * (y : Int)) %
          (15 * (crtFactor q (p.kappa i) : Int))) := by
  let d : Int := crtFactor q (p.kappa i)
  let Q : Int := p.complementFactor i
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast parameter_complement_pos p i
  have hs15 : Nat.ModEq 15 s (2 + 3 * h.val) := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (3 : Nat).Coprime 5)).mp
    refine ⟨?_, hs5⟩
    change s % 3 = (2 + 3 * h.val) % 3
    rw [hgen.1]
    omega
  have ht := ((Int.natCast_modEq_iff.mpr hs15).mul_left' (c := d)).mul_left t
  have hk := parameter_coordinate_phase_modEq p hgen i
  rw [hcoord] at hk
  have ht' : Int.ModEq (15 * d) (t * d * (s : Int))
      (t * (2 + 3 * (h.val : Int)) * d) := by
    convert ht using 1 <;> push_cast <;> ring
  have he : Int.ModEq (15 * d) (((p.kappa i : Int) + d * t) * (s : Int))
      (10 * d + t * (2 + 3 * (h.val : Int)) * d +
        (2 + 3 * (h.val : Int)) + 15 * (y : Int)) := by
    convert hk.add ht' using 1 <;> push_cast <;> ring
  have hL : (p.period : Int) = Q * (15 * d) := by
    rw [parameter_period_complement p i]
    dsimp [Q, d]
    ring
  rw [hP, hL, mul_assoc, Int.mul_emod_mul_of_pos _ _ hQ, he.eq]

theorem middleThirdCharacter_active_frequency {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) {P b : Int} (hchar : p.MiddleThirdCharacter P b)
    (i : Fin N) (hoff : ∀ j, j ≠ i → (crtFactor q (p.kappa j) : Int) ∣ P)
    (hmod : Int.ModEq (crtFactor q (p.kappa i)) P
      ((p.kappa i : Int) * p.complementFactor i)) :
    Int.ModEq p.period P ((p.complementFactor i : Int) *
      (5 * (crtFactor q (p.kappa i) : Int) + (p.kappa i : Int))) := by
  classical
  let d := crtFactor q (p.kappa i)
  let Q := p.complementFactor i
  have hd : 8 < d := by
    have he := orientation_gt_hundred hq p i
    change 100 < 5 * d at he
    omega
  have hQ : (0 : Int) < Q := by dsimp [Q]; exact_mod_cast parameter_complement_pos p i
  obtain ⟨t, ht⟩ := active_frequency_parameter_form p i hoff hmod
  have hphases : ∀ h : Fin 5, ∀ y : Nat, y ≤ gridBound d h →
      5 * (d : Int) ≤ (10 * (d : Int) + t * (2 + 3 * (h.val : Int)) * d +
        (2 + 3 * (h.val : Int)) + 15 * (y : Int)) % (15 * (d : Int)) ∧
      (10 * (d : Int) + t * (2 + 3 * (h.val : Int)) * d +
        (2 + 3 * (h.val : Int)) + 15 * (y : Int)) % (15 * (d : Int)) ≤ 10 * (d : Int) := by
    intro h y hy
    obtain ⟨s, hs, hgen, hs5, hcoord⟩ := exists_generic_grid_class hq p h
      (Function.update (fun _ => 0) i y) (by
        intro j
        by_cases hj : j = i
        · subst j; simpa using hy
        · simp [hj])
    have hc : p.kappa i * s % p.orientation i.succ = 2 + 3 * h.val + 15 * y := by
      simpa only [Function.update_self] using hcoord i
    have he := parameter_active_phase_formula p i ht hgen hs5 hc
    have hb := (hchar s hs hgen).1
    rw [he, parameter_period_complement p i] at hb
    change ((15 * Q * d : Nat) : Int) ≤ 3 * ((Q : Int) * _) ∧
      3 * ((Q : Int) * _) ≤ 2 * ((15 * Q * d : Nat) : Int) at hb
    push_cast at hb
    constructor <;> nlinarith
  have ht15 := one_coordinate_frequency_parameter hd (crtFactor_mod_fifteen q (p.kappa i)) t hphases
  have hm : Int.ModEq 15 t 5 := by simpa [Int.ModEq] using ht15
  have he : Int.ModEq (15 * (d : Int)) ((p.kappa i : Int) + (d : Int) * t)
      (5 * (d : Int) + (p.kappa i : Int)) := by
    have he := (hm.mul_left' (c := (d : Int))).add_left (p.kappa i)
    convert he using 1 <;> ring
  have he' := he.mul_left' (c := (Q : Int))
  rw [ht, parameter_period_complement p i]
  convert he' using 1
  dsimp [Q, d]
  ring

theorem active_grid_extreme_phases {q N : Nat} (hq : 0 < q) (p : ParameterFamily q N)
    (i : Fin N) {P : Int}
    (hfreq : Int.ModEq p.period P ((p.complementFactor i : Int) *
      (5 * (crtFactor q (p.kappa i) : Int) + (p.kappa i : Int)))) :
    ∃ s₀ s₁ : Nat, s₀ < p.period ∧ p.GenericResidue s₀ ∧
      s₁ < p.period ∧ p.GenericResidue s₁ ∧
      (P * (s₀ : Int)) % p.period = (p.complementFactor i : Int) *
        (5 * (crtFactor q (p.kappa i) : Int) + 2) ∧
      (P * (s₁ : Int)) % p.period = (p.complementFactor i : Int) *
        (10 * (crtFactor q (p.kappa i) : Int) - 3) := by
  classical
  let d := crtFactor q (p.kappa i)
  let m := gridBound d 0
  let P₀ : Int := (p.complementFactor i : Int) * (5 * (d : Int) + (p.kappa i : Int))
  have hd : 8 < d := by
    have h := orientation_gt_hundred hq p i
    change 100 < 5 * d at h
    omega
  have hm : 3 * m + 1 = d := by
    have h := crtFactor_mod_fifteen q (p.kappa i)
    dsimp [m, gridBound, d]
    omega
  have hP₀ : P₀ = (p.complementFactor i : Int) * ((p.kappa i : Int) + (d : Int) * 5) := by
    dsimp [P₀]
    ring
  obtain ⟨s₀, hs₀, hg₀, hb₀, hc₀⟩ := exists_generic_grid_class hq p 0
    (fun _ => 0) (fun _ => Nat.zero_le _)
  obtain ⟨s₁, hs₁, hg₁, hb₁, hc₁⟩ := exists_generic_grid_class hq p 0
    (Function.update (fun _ => 0) i m) (by
      intro j
      by_cases hj : j = i
      · subst j; simp [m, d]
      · simp [hj])
  have he₀ : p.kappa i * s₀ % p.orientation i.succ = 2 + 3 * (0 : Fin 5).val + 15 * 0 :=
    hc₀ i
  have he₁ : p.kappa i * s₁ % p.orientation i.succ = 2 + 3 * (0 : Fin 5).val + 15 * m := by
    simpa only [Function.update_self] using hc₁ i
  have hf₀ := parameter_active_phase_formula p i hP₀ hg₀ hb₀ he₀
  have hf₁ := parameter_active_phase_formula p i hP₀ hg₁ hb₁ he₁
  norm_num only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] at hf₀ hf₁
  have hz₀ : (10 * (d : Int) + 10 * d + 2) % (15 * (d : Int)) = 5 * (d : Int) + 2 := by
    have he : Int.ModEq (15 * (d : Int)) (10 * (d : Int) + 10 * d + 2) (5 * (d : Int) + 2) := by
      apply Int.modEq_of_dvd
      refine ⟨-1, ?_⟩
      ring
    exact he.eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
  have hz₁ : (10 * (d : Int) + 10 * d + 2 + 15 * (m : Int)) % (15 * (d : Int)) =
      10 * (d : Int) - 3 := by
    have hm' : 3 * (m : Int) + 1 = d := by exact_mod_cast hm
    have he : Int.ModEq (15 * (d : Int))
        (10 * (d : Int) + 10 * d + 2 + 15 * (m : Int)) (10 * (d : Int) - 3) := by
      apply Int.modEq_of_dvd
      refine ⟨-1, ?_⟩
      nlinarith only [hm']
    exact he.eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
  refine ⟨s₀, s₁, hs₀, hg₀, hs₁, hg₁, ?_, ?_⟩
  · rw [(hfreq.mul_right (s₀ : Int)).eq]
    change (P₀ * (s₀ : Int)) % p.period = _
    rw [hf₀, hz₀]
  · rw [(hfreq.mul_right (s₁ : Int)).eq]
    change (P₀ * (s₁ : Int)) % p.period = _
    rw [hf₁, hz₁]

theorem middleThirdCharacter_active_shift_bounds {q N : Nat} (hq : 0 < q)
    (p : ParameterFamily q N) {P b : Int} (hb : 2 * |b| < (p.period : Int))
    (hchar : p.MiddleThirdCharacter P b) (i : Fin N)
    (hfreq : Int.ModEq p.period P ((p.complementFactor i : Int) *
      (5 * (crtFactor q (p.kappa i) : Int) + (p.kappa i : Int)))) :
    -2 * (p.complementFactor i : Int) ≤ b ∧ b ≤ 3 * (p.complementFactor i : Int) := by
  obtain ⟨s₀, s₁, hs₀, hg₀, hs₁, hg₁, he₀, he₁⟩ := active_grid_extreme_phases hq p i hfreq
  have hzero := hchar s₀ hs₀ hg₀
  have hone := hchar s₁ hs₁ hg₁
  have hL : (0 : Int) < p.period := by exact_mod_cast parameter_period_pos p
  have hz := middle_third_phase_shift hL hb hzero.1 hzero.2
  have ho := middle_third_phase_shift hL hb hone.1 hone.2
  rw [hz, he₀] at hzero
  rw [ho, he₁] at hone
  have he : (p.period : Int) = 15 * (p.complementFactor i : Int) * crtFactor q (p.kappa i) := by
    exact_mod_cast parameter_period_complement p i
  constructor <;> nlinarith only [he, hzero.2.1, hone.2.2]

theorem cyclic_data_active_inverse_congruence {r : Nat} (p : CyclicIntegerData r)
    (i : Fin (3 * p.t)) :
    3 * (5 * crtFactor (3 * p.t + 1) (p.family.kappa i)) ∣
      (5 * crtFactor (3 * p.t + 1) (p.family.kappa i) + p.family.kappa i) * p.n + 1 := by
  let a := 5 * crtFactor (3 * p.t + 1) (p.family.kappa i)
  have ha3 : a % 3 = 2 := orientation_mod_three p.family i
  have hcop : (3 : Nat).Coprime a := by
    change Nat.gcd 3 a = 1
    rw [Nat.gcd_rec, ha3]
    decide
  have hthree : 3 ∣ (a + p.family.kappa i) * p.n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    simp [Nat.add_mod, Nat.mul_mod, ha3, p.family.mod_three i, p.order_three]
  have ha : a ∣ (a + p.family.kappa i) * p.n + 1 := by
    have he := dvd_add (dvd_mul_right a p.n) (p.inverse_congruence i)
    rw [show (a + p.family.kappa i) * p.n + 1 = a * p.n + (p.family.kappa i * p.n + 1) by ring]
    exact he
  exact hcop.mul_dvd_of_dvd_of_dvd hthree ha

theorem cyclic_data_active_shift {r : Nat} (p : CyclicIntegerData r) {K P b : Int}
    (hidentity : K * p.family.period = P * p.n + b)
    (hb : 2 * |b| < (p.family.period : Int)) (hchar : p.family.MiddleThirdCharacter P b)
    (i : Fin (3 * p.t))
    (hfreq : Int.ModEq p.family.period P ((p.family.complementFactor i : Int) *
      (5 * (crtFactor (3 * p.t + 1) (p.family.kappa i) : Int) + (p.family.kappa i : Int)))) :
    b = (p.family.complementFactor i : Int) := by
  let Q : Int := p.family.complementFactor i
  let a : Int := 5 * crtFactor (3 * p.t + 1) (p.family.kappa i)
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast parameter_complement_pos p.family i
  have ha : 5 < a := by
    have he := orientation_gt_hundred (by omega : 0 < 3 * p.t + 1) p.family i
    change 100 < 5 * crtFactor (3 * p.t + 1) (p.family.kappa i) at he
    dsimp [a]
    omega
  have hL : (p.family.period : Int) = Q * (3 * a) := by
    rw [parameter_period_complement p.family i]
    dsimp [Q, a]
    ring
  have hinv : 3 * a ∣ (a + (p.family.kappa i : Int)) * (p.n : Int) + 1 := by
    dsimp [a]
    exact_mod_cast cyclic_data_active_inverse_congruence p i
  have href : Int.ModEq p.family.period
      (Q * (a + (p.family.kappa i : Int)) * (p.n : Int)) (-Q) := by
    apply Int.modEq_of_dvd
    obtain ⟨v, hv⟩ := hinv
    refine ⟨-v, ?_⟩
    rw [hL]
    nlinarith only [congrArg (fun x : Int => Q * x) hv]
  have hPn := (hfreq.mul_right (p.n : Int)).trans href
  have hKL : Int.ModEq p.family.period (K * p.family.period) 0 := by simp [Int.ModEq]
  have hbmod : Int.ModEq p.family.period b Q := by
    have he := hKL.sub hPn
    convert he using 1 <;> omega
  have hbounds := middleThirdCharacter_active_shift_bounds (by omega : 0 < 3 * p.t + 1)
    p.family hb hchar i hfreq
  apply int_modEq_eq_in_short_interval (A := -2 * Q) (B := 3 * Q) ?_ hbounds (by omega) hbmod
  rw [hL]
  nlinarith only [hQ, ha]

theorem cyclic_data_active_character {r : Nat} (p : CyclicIntegerData r) {K P b : Int}
    (hidentity : K * p.family.period = P * p.n + b)
    (hb : 2 * |b| < (p.family.period : Int)) (hchar : p.family.MiddleThirdCharacter P b)
    (i : Fin (3 * p.t))
    (hfreq : Int.ModEq p.family.period P ((p.family.complementFactor i : Int) *
      (5 * (crtFactor (3 * p.t + 1) (p.family.kappa i) : Int) + (p.family.kappa i : Int)))) :
    ∃ j, 0 < characterDeficit p.n (K * ((p.unitDirection j : ZMod p.n).val : Int)) := by
  let Q : Int := p.family.complementFactor i
  let a : Int := 5 * crtFactor (3 * p.t + 1) (p.family.kappa i)
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast parameter_complement_pos p.family i
  have hL : (p.family.period : Int) = Q * (3 * a) := by
    rw [parameter_period_complement p.family i]
    dsimp [Q, a]
    ring
  have hbQ := cyclic_data_active_shift p hidentity hb hchar i hfreq
  have hdiv : Q ∣ P := by
    apply ((hfreq.of_dvd (by rw [hL]; exact dvd_mul_right Q (3 * a))).dvd_iff).mpr
    exact dvd_mul_right Q _
  obtain ⟨v, hv⟩ := hdiv
  have he : 3 * (K * a) = v * (p.n : Int) + 1 := by
    rw [hL, hbQ, hv] at hidentity
    nlinarith only [hQ, hidentity]
  have hneg : Int.ModEq p.n (3 * (-(K * a))) (-1) := by
    apply Int.modEq_of_dvd
    refine ⟨v, ?_⟩
    nlinarith only [he]
  have hd := characterDeficit_three_mul_neg_one p.order_three hneg
  rw [characterDeficit_neg] at hd
  refine ⟨(i.succ.val : ZMod (3 * p.t + 1)), ?_⟩
  rw [cyclic_data_unitDirection_val]
  have hindex : (⟨(i.succ.val : ZMod (3 * p.t + 1)).val, ZMod.val_lt _⟩ : Fin (3 * p.t + 1)) = i.succ := by
    apply Fin.ext
    change (i.succ.val : ZMod (3 * p.t + 1)).val = i.succ.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.succ.isLt]
  rw [hindex]
  change 0 < characterDeficit p.n (K * a)
  rw [hd]
  decide

theorem middleThirdCharacter_neg {q N : Nat} (p : ParameterFamily q N)
    {P b : Int} (hchar : p.MiddleThirdCharacter P b) : p.MiddleThirdCharacter (-P) (-b) := by
  have hneg : ∀ x : Int, ((p.period : Int) ≤ 3 * (x % p.period) ∧
      3 * (x % p.period) ≤ 2 * (p.period : Int)) →
      ((p.period : Int) ≤ 3 * ((-x) % p.period) ∧
        3 * ((-x) % p.period) ≤ 2 * (p.period : Int)) := by
    intro x hx
    have hd : characterDeficit p.period x ≤ 0 :=
      (characterDeficit_le_iff_interval (by omega : (0 : Int) ≤ 0)).mpr (by simpa using hx)
    have hd' : characterDeficit p.period (-x) ≤ 0 := by
      rw [characterDeficit_neg]
      exact hd
    simpa using (characterDeficit_le_iff_interval (by omega : (0 : Int) ≤ 0)).mp hd'
  intro ρ hρ hg
  obtain ⟨hzero, hone⟩ := hchar ρ hρ hg
  simpa only [neg_mul, ← neg_add] using
    And.intro (hneg (P * (ρ : Int)) hzero) (hneg (P * (ρ : Int) + b) hone)

theorem cyclic_data_periodic_rigidity {r : Nat} (p : CyclicIntegerData r) {K P b : Int}
    (hidentity : K * p.family.period = P * p.n + b)
    (hb : 2 * |b| < (p.family.period : Int)) (hchar : p.family.MiddleThirdCharacter P b) :
    ∃ i, 0 < characterDeficit p.n (K * ((p.unitDirection i : ZMod p.n).val : Int)) := by
  have hq : 0 < 3 * p.t + 1 := by omega
  rcases middleThirdCharacter_coefficient_cases hq p.family hchar with hnone | ⟨i, hoff, hf⟩
  · exact cyclic_data_inactive_character p hidentity hb hchar hnone
  · rcases hf with hpos | hneg
    · exact cyclic_data_active_character p hidentity hb hchar i
        (middleThirdCharacter_active_frequency hq p.family hchar i hoff hpos)
    · have hchar' := middleThirdCharacter_neg p.family hchar
      have hoff' : ∀ j, j ≠ i → (crtFactor (3 * p.t + 1) (p.family.kappa j) : Int) ∣ -P :=
        fun j hj => dvd_neg.mpr (hoff j hj)
      have hmod : Int.ModEq (crtFactor (3 * p.t + 1) (p.family.kappa i)) (-P)
          ((p.family.kappa i : Int) * p.family.complementFactor i) := by
        simpa only [neg_neg] using hneg.neg
      have hf' := middleThirdCharacter_active_frequency hq p.family hchar' i hoff' hmod
      have hid : (-K) * p.family.period = (-P) * p.n + (-b) := by nlinarith only [hidentity]
      have hb' : 2 * |-b| < (p.family.period : Int) := by simpa only [abs_neg] using hb
      obtain ⟨j, hj⟩ := cyclic_data_active_character p hid hb' hchar' i hf'
      exact ⟨j, by simpa only [neg_mul, characterDeficit_neg] using hj⟩

/-- The integral character deficit agrees with the natural-number form used in the reduction. -/
theorem characterDeficit_eq_nat {n : Nat} [NeZero n] (K : Int) (s : ZMod n) :
    characterDeficit n (K * (s.val : Int)) =
      ((n - 3 * min ((K : ZMod n) * s).val (n - ((K : ZMod n) * s).val) : Nat) : Int) := by
  have hcast : ((K * (s.val : Int) : Int) : ZMod n) = (K : ZMod n) * s := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hv : (K * (s.val : Int)) % (n : Int) = ((((K : ZMod n) * s).val : Nat) : Int) := by
    rw [← hcast, ZMod.val_intCast]
  have hlt := ZMod.val_lt ((K : ZMod n) * s)
  unfold characterDeficit
  rw [hv]
  generalize ((K : ZMod n) * s).val = v at hlt ⊢
  omega

/-- Cyclic data with the properties established above give all arithmetic parameters of H2. -/
theorem h2_assemble {n t r : Nat} [NeZero n] (hn : n % 3 = 1) (htn : 3 * t + 1 < n)
    (a : ZMod (3 * t + 1) → (ZMod n)ˣ) (J : Finset (ZMod n))
    (hsc : ShortCompatible (3 * t + 1) a)
    (hJ : ∀ s ∈ J, ∀ s' ∈ J, s ≠ -s')
    (hnormal : ∀ i, ∀ s ∈ J, NormalDifference n (((↑(a i)⁻¹ : ZMod n) * s).val))
    (hrep : ∀ i, (a i : ZMod n) ∈ J ∨ -(a i : ZMod n) ∈ J)
    (hwords : ∀ s ∈ J, HasSignedWords J r s)
    (hcharacter : ∀ K : Int, (∑ s ∈ J, characterDeficit n (K * (s.val : Int))) ≤ (r : Int) →
      ∃ i, 0 < characterDeficit n (K * ((a i : ZMod n).val : Int))) :
    ∃ S : Finset (ZMod n),
    (∀ i s, s ∈ S →
      let d := (((a i)⁻¹ : (ZMod n)ˣ) : ZMod n) * s
      d.val = 1 ∨ d.val = n - 1 ∨ d.val % 3 = 2) ∧
    (∀ i j, i ≠ j → ∀ l : ℕ, 1 < l → l ≤ 3 * t + 1 → l % 3 = 1 →
      ((((a i)⁻¹ : (ZMod n)ˣ) : ZMod n) * ((a j : ZMod n) * l)).val % 3 = 2) ∧
    (∀ i, (a i : ZMod n) ∈ S) ∧
    (∀ i j, i ≠ j → (a i : ZMod n) ≠ a j ∧ (a i : ZMod n) ≠ -(a j : ZMod n)) ∧
    (∀ s ∈ S, -s ∈ S ∧ s + s ≠ 0) ∧ J ⊆ S ∧
    (∀ s ∈ S, s ∈ J ∨ -s ∈ J) ∧ (∀ s ∈ J, -s ∉ J) ∧
    (∀ s ∈ J, ∃ w : Fin r → Fin 3 → ZMod n,
      (∀ i, ∑ p, w i p = s) ∧
      (∀ i p, w i p ∈ S ∧ w i p ≠ s ∧ w i p ≠ -s) ∧
      (∀ i j, i ≠ j → ∀ p z, w i p ≠ w j z ∧ w i p ≠ -w j z)) ∧
    (∀ K : ZMod n,
      (∑ s ∈ J, (n - 3 * min (K * s).val (n - (K * s).val))) ≤ r →
        ∃ i, n > 3 * min (K * (a i : ZMod n)).val (n - (K * (a i : ZMod n)).val)) := by
  refine ⟨J ∪ J.image (fun s => -s), ?_⟩
  have memS : ∀ x, x ∈ J ∪ J.image (fun s => -s) ↔ x ∈ J ∨ -x ∈ J := by
    intro x
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inl h
      · right
        rw [neg_neg]
        exact hy
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨-x, h, neg_neg x⟩
  have hn' : 2 < n := by omega
  have hnoinv : ∀ s ∈ J, -s ∉ J := fun s hs hneg => hJ s hs (-s) hneg (neg_neg s).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hnoinv, ?_, ?_⟩
  · intro i s hs
    have hnd : NormalDifference n (((↑(a i)⁻¹ : ZMod n) * s).val) := by
      rcases (memS s).mp hs with h | h
      · exact hnormal i s h
      · have h' := normalDifference_zmod_neg hn (by omega) (hnormal i (-s) h)
        have he : -((↑(a i)⁻¹ : ZMod n) * -s) = (↑(a i)⁻¹ : ZMod n) * s := by ring
        rw [he] at h'
        exact h'
    exact hnd
  · intro i j hij l _ hlq hlm
    obtain ⟨hsmall, hm⟩ := hsc i j hij
    have he : (↑(a i)⁻¹ : ZMod n) * ((a j : ZMod n) * (l : ZMod n)) =
        (l : ZMod n) * ((↑(a i)⁻¹ : ZMod n) * (a j : ZMod n)) := by ring
    rw [he, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (hlq.trans_lt htn),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlq) hsmall)]
    rw [Nat.mul_mod, hlm, hm]
  · exact fun i => (memS _).mpr (hrep i)
  · intro i j hij
    exact ShortCompatible.signedDistinct hn hn' hsc hij
  · intro s hs
    refine ⟨(memS _).mpr ?_, ?_⟩
    · rcases (memS s).mp hs with h | h
      · right
        rw [neg_neg]
        exact h
      · exact Or.inl h
    · intro h2
      have hss : s = -s := eq_neg_of_add_eq_zero_left h2
      rcases (memS s).mp hs with h | h
      · exact hJ s h s h hss
      · exact hJ (-s) h (-s) h (by rw [neg_neg]; exact hss.symm)
  · exact fun x hx => (memS x).mpr (Or.inl hx)
  · exact fun s hs => (memS s).mp hs
  · intro s hs
    obtain ⟨W, h1, h2, h3, h4⟩ := hwords s hs
    have h3' : ∀ i p, s ≠ W i p ∧ s ≠ -W i p := h3
    have h4' : ∀ i j, i ≠ j → ∀ p z, W i p ≠ W j z ∧ W i p ≠ -W j z := h4
    refine ⟨W, fun i => (Fin.sum_univ_three (W i)).trans (h1 i), fun i p => ?_, h4'⟩
    refine ⟨(memS _).mpr (h2 i p), fun h => (h3' i p).1 h.symm, fun h => (h3' i p).2 ?_⟩
    rw [h, neg_neg]
  · intro K hK
    have hcastK : (((K.val : Int)) : ZMod n) = K := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hK' : (∑ s ∈ J, characterDeficit n ((K.val : Int) * (s.val : Int))) ≤ (r : Int) := by
      calc (∑ s ∈ J, characterDeficit n ((K.val : Int) * (s.val : Int)))
          = ((∑ s ∈ J, (n - 3 * min (K * s).val (n - (K * s).val)) : Nat) : Int) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [characterDeficit_eq_nat, hcastK]
        _ ≤ (r : Int) := Nat.cast_le.mpr hK
    obtain ⟨i, hi⟩ := hcharacter _ hK'
    refine ⟨i, ?_⟩
    rw [characterDeficit_eq_nat, hcastK] at hi
    have hpos : 0 < n - 3 * min (K * (a i : ZMod n)).val (n - (K * (a i : ZMod n)).val) := by
      exact_mod_cast hi
    omega

end Erdos944Proof

theorem OMA.solution : OMA.R_Erdos944_erdos_944_R1_H1_R1.H2 := by
  intro r _hr
  obtain ⟨p⟩ := Erdos944Proof.exists_cyclic_integer_data r
  have : NeZero p.n := ⟨Nat.ne_of_gt (Erdos944Proof.cyclic_data_order_pos p)⟩
  have hcharacter : ∀ K : Int,
      (∑ s ∈ Erdos944Proof.canonicalConnections p.unitDirection,
        Erdos944Proof.characterDeficit p.n (K * (s.val : Int))) ≤ (r : Int) →
      ∃ i, 0 < Erdos944Proof.characterDeficit p.n
        (K * ((p.unitDirection i : ZMod p.n).val : Int)) := by
    intro K hK
    obtain ⟨P, b, he, hb, hphases⟩ := Erdos944Proof.cyclic_data_rounded_character p K hK
    exact Erdos944Proof.cyclic_data_periodic_rigidity p he hb hphases
  have htn := Erdos944Proof.cyclic_data_gap_lt_order p
  have hn' : 2 < p.n := by
    have := p.order_three
    omega
  have hsc := Erdos944Proof.cyclic_data_shortCompatible p
  obtain ⟨S, hS⟩ := Erdos944Proof.h2_assemble (r := r) p.order_three htn p.unitDirection
    (Erdos944Proof.canonicalConnections p.unitDirection) hsc
    (Erdos944Proof.canonicalConnections_no_inverse_pairs p.unitDirection)
    (fun i _ hs => Erdos944Proof.canonicalConnections_normal p.unitDirection i hs)
    (Erdos944Proof.ShortCompatible.rep p.order_three hn' hsc)
    (fun s hs => Erdos944Proof.hasSignedWords_of_avoidance _ r s
      (fun F hF => Erdos944Proof.cyclic_data_word_avoidance p hs F hF))
    hcharacter
  exact ⟨p.t, p.n, p.gap_lower, htn, p.order_three, p.gap_divides, p.unitDirection, S,
    Erdos944Proof.canonicalConnections p.unitDirection, hS⟩

import OMAStatements.S_mo_394943
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_394943

namespace OMA.P394943

theorem fo_add_zero (F : FieldObj) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem fo_mul_one (F : FieldObj) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem fo_right_distrib (F : FieldObj) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem fo_add_left_cancel (F : FieldObj) (a b c : F.K) (h : F.add a b = F.add a c) : b = c := by
  have := congrArg (F.add (F.neg a)) h
  rwa [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at this

theorem fo_mul_zero (F : FieldObj) (a : F.K) : F.mul a F.zero = F.zero := by
  apply fo_add_left_cancel F (F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, fo_add_zero]

theorem fo_zero_mul (F : FieldObj) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact fo_mul_zero F a

noncomputable def foInv (F : FieldObj) (a : F.K) : F.K := by
  classical exact if a = F.zero then F.zero else F.inv a

instance instCommRingFO (F : FieldObj) : CommRing F.K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  sub := fieldSub F
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fo_add_zero F
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := @nsmulRec F.K ⟨F.zero⟩ ⟨F.add⟩
  zsmul := @zsmulRec F.K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec F.K ⟨F.zero⟩ ⟨F.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fo_mul_one F
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib := fo_right_distrib F
  zero_mul := fo_zero_mul F
  mul_zero := fo_mul_zero F

noncomputable instance instFieldFO (F : FieldObj) : Field F.K where
  inv := foInv F
  exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
  mul_inv_cancel := fun a ha => by
    show F.mul a (foInv F a) = F.one
    unfold foInv; rw [if_neg (show ¬ a = F.zero from ha)]; exact F.mul_inv_cancel a ha
  inv_zero := by
    show foInv F F.zero = F.zero
    unfold foInv; simp
  nnqsmul := _
  qsmul := _

theorem fo_add (F : FieldObj) (a b : F.K) : F.add a b = a + b := rfl
theorem fo_mul (F : FieldObj) (a b : F.K) : F.mul a b = a * b := rfl
theorem fo_sub (F : FieldObj) (a b : F.K) : fieldSub F a b = a - b := rfl
theorem fo_zero (F : FieldObj) : F.zero = (0 : F.K) := rfl
theorem fo_one (F : FieldObj) : F.one = (1 : F.K) := rfl
theorem fo_natCast (F : FieldObj) : ∀ k : ℕ, fieldNatCast F k = (k : F.K)
  | 0 => by simp [fieldNatCast]; rfl
  | k + 1 => by
    show fieldNatCast F k + 1 = _
    rw [fo_natCast F k]; push_cast; rfl

theorem fo_sum (F : FieldObj) : ∀ (n : ℕ) (f : Fin n → F.K), fieldSum F n f = ∑ i, f i
  | 0, f => by simp [fieldSum]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← fo_sum F n]; rfl

theorem fo_prod (F : FieldObj) : ∀ (n : ℕ) (f : Fin n → F.K), fieldProd F n f = ∏ i, f i
  | 0, f => by simp [fieldProd]; rfl
  | n + 1, f => by
    rw [Fin.prod_univ_castSucc, ← fo_prod F n]; rfl

theorem isPrime_iff (p : ℕ) : IsPrime p ↔ p.Prime := by
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_iff]
    refine ⟨by omega, ?_, h⟩
    rw [Nat.isUnit_iff]; omega
  · intro hp
    exact ⟨hp.two_le, fun a b h => hp.dvd_mul.mp h⟩

def ofField (K : Type) [Field K] : FieldObj where
  K := K
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha

theorem ofField_natCast (K : Type) [Field K] : ∀ k : ℕ, fieldNatCast (ofField K) k = (k : K)
  | 0 => by simp [fieldNatCast]; rfl
  | k + 1 => by
    show fieldNatCast (ofField K) k + 1 = _
    rw [ofField_natCast K k]; push_cast; rfl

theorem part0 : (IsPrime 2 ∧ IsPrime 3 ∧ IsPrime 5) ∧
    (∀ (p : Nat), IsPrime p →
      (∃ F : FieldObj, fieldNatCast F p = F.zero) ∧
      (∃ F : FieldObj, fieldNatCast F p ≠ F.zero)) := by
  refine ⟨⟨(isPrime_iff 2).2 Nat.prime_two, (isPrime_iff 3).2 Nat.prime_three,
    (isPrime_iff 5).2 Nat.prime_five⟩, fun p hp => ?_⟩
  have hp' := (isPrime_iff p).1 hp
  haveI : Fact p.Prime := ⟨hp'⟩
  refine ⟨⟨ofField (ZMod p), ?_⟩, ⟨ofField ℚ, ?_⟩⟩
  · rw [ofField_natCast]; exact ZMod.natCast_self p
  · rw [ofField_natCast]; show (p : ℚ) ≠ 0; exact_mod_cast hp'.ne_zero


theorem split_last {α : Type} {m : ℕ} (w : Fin (m + 2) → α) :
    w = tupleSplit (fun i : Fin (m + 1) => w (Fin.castSucc i)) (Fin.last m)
      (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) := by
  funext i
  unfold tupleSplit
  simp only [Fin.val_last]
  split_ifs with h1 h2 h3
  · rfl
  · congr 1; ext; simp; omega
  · congr 1; ext; simp; omega
  · omega

theorem coords_zero_eq {G : GroupObj} {F : FieldObj} (z : BarZero G F) (v : Fin 0 → G.G) :
    z.coords 0 v = z.coords 0 Fin.elim0 := by
  congr 1; funext i; exact i.elim0

theorem fin1_eq {α : Type} (v : Fin 1 → α) : v = fun _ => v 0 := by
  funext i; congr 1; exact Subsingleton.elim _ _

theorem normalized_one {G : GroupObj} {F : FieldObj} (f : (Fin 1 → G.G) → F.K)
    (hf : IsFiniteRankTensor G F 1 f) : f (fun _ => G.one) = 0 := by
  obtain ⟨r, c, fac, h0, hv⟩ := hf
  rw [hv, fo_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [fo_mul, fo_prod]
  simp [h0, fo_zero]

theorem coords1_one {G : GroupObj} {F : FieldObj} (z : BarZero G F) :
    z.coords 1 (fun _ => G.one) = 0 := normalized_one _ (z.finite_rank 1)

theorem part1 (G : GroupObj) (F : FieldObj) (z1 z2 : BarZero G F)
    (h1 : IsBarZeroCocycle z1) (h2 : IsBarZeroCocycle z2)
    (hβ : ∀ g : G.G, betaMap z1 g = betaMap z2 g) :
    ∀ (m : Nat) (v : Fin m → G.G), z1.coords m v = z2.coords m v := by
  have e0 : z1.coords 0 Fin.elim0 = z2.coords 0 Fin.elim0 := by
    have := hβ G.one
    unfold betaMap at this
    rw [fo_add, fo_add, coords1_one, coords1_one] at this
    simpa using this
  have e1 : ∀ v : Fin 1 → G.G, z1.coords 1 v = z2.coords 1 v := by
    intro v
    have := hβ (v 0)
    unfold betaMap at this
    rw [fo_add, fo_add, e0, ← fin1_eq] at this
    exact add_left_cancel this
  have es : ∀ m (v : Fin (m + 1) → G.G), z1.coords (m + 1) v = z2.coords (m + 1) v := by
    intro m
    induction m with
    | zero => exact e1
    | succ m ih =>
      intro w
      rw [split_last w, h1 (m + 1), h2 (m + 1), ih, ih, ih]
  intro m v
  cases m with
  | zero => rw [coords_zero_eq, e0, ← coords_zero_eq]
  | succ m => exact es m v


section Alg
variable {K : Type} [Field K] {α : Type} [AddCommGroup α]

noncomputable def pr (φ : α → K) (a : AddMonoidAlgebra K α) : K :=
  Finsupp.linearCombination K φ a.coeff

theorem pr_add (φ : α → K) (a b : AddMonoidAlgebra K α) : pr φ (a + b) = pr φ a + pr φ b := by
  unfold pr; rw [AddMonoidAlgebra.coeff_add]; exact map_add _ _ _

theorem pr_sub (φ : α → K) (a b : AddMonoidAlgebra K α) : pr φ (a - b) = pr φ a - pr φ b := by
  unfold pr; rw [AddMonoidAlgebra.coeff_sub]; exact map_sub _ _ _

theorem pr_zero (φ : α → K) : pr φ (0 : AddMonoidAlgebra K α) = 0 := by
  unfold pr; rw [AddMonoidAlgebra.coeff_zero]; exact map_zero _

theorem pr_smul (φ : α → K) (c : K) (a : AddMonoidAlgebra K α) : pr φ (c • a) = c * pr φ a := by
  unfold pr; rw [AddMonoidAlgebra.coeff_smul, map_smul, smul_eq_mul]

theorem pr_single (φ : α → K) (g : α) (c : K) :
    pr φ (AddMonoidAlgebra.single g c) = c * φ g := by
  unfold pr; rw [AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul]

theorem pr_one (φ : α → K) : pr φ (1 : AddMonoidAlgebra K α) = φ 0 := by
  rw [AddMonoidAlgebra.one_def, pr_single, one_mul]

noncomputable def hh (g : α) : AddMonoidAlgebra K α := AddMonoidAlgebra.single g 1 - 1

theorem hh_add (x y : α) : (hh (x + y) : AddMonoidAlgebra K α) - hh x - hh y = hh x * hh y := by
  unfold hh
  have e : (AddMonoidAlgebra.single (x + y) (1 : K) : AddMonoidAlgebra K α) =
      AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  rw [e]; ring

theorem hh_zero : (hh (0 : α) : AddMonoidAlgebra K α) = 0 := by
  unfold hh; rw [← AddMonoidAlgebra.one_def, sub_self]

end Alg

theorem tupleUpdate_eq {β : Type} {m : ℕ} (v : Fin m → β) (j : Fin m) (t : β) :
    tupleUpdate v j t = Function.update v j t := by
  funext i; unfold tupleUpdate; by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem prod_update {R β : Type} [CommMonoid R] (h : β → R) {m : ℕ} (v : Fin m → β) (j : Fin m)
    (t : β) : ∏ i, h (tupleUpdate v j t i) = h t * ∏ i ∈ Finset.univ.erase j, h (v i) := by
  rw [tupleUpdate_eq]
  have := Finset.prod_update_of_mem (Finset.mem_univ j) (fun i => h (v i)) (h t)
  rw [← Finset.sdiff_singleton_eq_erase, ← this]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst hi; simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

theorem split_castSucc {β : Type} {m : ℕ} (v : Fin m → β) (j : Fin m) (x y : β) :
    tupleSplit v j x y (Fin.castSucc j) = x := by
  unfold tupleSplit; simp

theorem split_succAbove {β : Type} {m : ℕ} (v : Fin m → β) (j : Fin m) (x y : β) (k : Fin m) :
    tupleSplit v j x y ((Fin.castSucc j).succAbove k) = tupleUpdate v j y k := by
  unfold tupleUpdate tupleSplit
  by_cases hk : k.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact hk)]
    have : k ≠ j := fun e => by subst e; omega
    rw [dif_pos (by exact hk), if_neg this]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega)]
    have h1 : ¬ (k.succ.val < j.val) := by simp only [Fin.val_succ]; omega
    rw [dif_neg h1]
    by_cases hkj : k = j
    · subst hkj
      rw [if_neg (by simp), if_pos (by simp), if_pos rfl]
    · have : k.val ≠ j.val := fun e => hkj (Fin.ext e)
      rw [if_neg (by simp only [Fin.val_succ]; omega), if_neg (by simp only [Fin.val_succ]; omega),
        if_neg hkj]
      congr 1

theorem prod_split {R β : Type} [CommMonoid R] (h : β → R) {m : ℕ} (v : Fin m → β) (j : Fin m)
    (x y : β) : ∏ i, h (tupleSplit v j x y i) = h x * h y * ∏ i ∈ Finset.univ.erase j, h (v i) := by
  rw [Fin.prod_univ_succAbove _ (Fin.castSucc j), split_castSucc]
  simp only [split_succAbove]
  rw [prod_update, mul_assoc]


theorem determ (G : GroupObj) (F : FieldObj) [AddCommGroup G.G]
    (hmul : ∀ a b : G.G, G.mul a b = a + b) (hone : G.one = 0)
    (z : BarZero G F) (hz : IsBarZeroCocycle z) :
    ∀ (m : ℕ) (v : Fin m → G.G), z.coords m v = pr (betaMap z) (∏ i, hh (v i)) := by
  have c1 : z.coords 1 (fun _ => 0) = 0 := by rw [← hone]; exact coords1_one z
  have b0 : betaMap z 0 = z.coords 0 Fin.elim0 := by
    unfold betaMap; rw [fo_add, c1, add_zero]
  have s1 : ∀ v : Fin 1 → G.G, z.coords 1 v = pr (betaMap z) (∏ i, hh (v i)) := by
    intro v
    rw [Fin.prod_univ_one, hh, pr_sub, pr_single, pr_one, one_mul, b0]
    unfold betaMap; rw [fo_add, ← fin1_eq]; ring
  have es : ∀ m (v : Fin (m + 1) → G.G),
      z.coords (m + 1) v = pr (betaMap z) (∏ i, hh (v i)) := by
    intro m
    induction m with
    | zero => exact s1
    | succ m ih =>
      intro w
      rw [split_last w, hz (m + 1), ih, ih, ih, fo_sub, fo_sub, prod_split, prod_update,
        prod_update, prod_update, hmul, ← pr_sub, ← pr_sub]
      congr 1
      rw [← hh_add]; ring
  intro m v
  cases m with
  | zero => rw [coords_zero_eq, Finset.univ_eq_empty, Finset.prod_empty, pr_one, b0]
  | succ m => exact es m v


theorem vanish (G : GroupObj) (F : FieldObj) [AddCommGroup G.G]
    (hmul : ∀ a b : G.G, G.mul a b = a + b) (hone : G.one = 0)
    (z : BarZero G F) (hz : IsBarZeroCocycle z) :
    ∀ (m : ℕ), z.bound < m → ∀ (v : Fin m → G.G) (a : AddMonoidAlgebra F.K G.G),
      pr (betaMap z) (a * ∏ i, hh (v i)) = 0 := by
  have base : ∀ (m : ℕ), z.bound < m → ∀ (v : Fin m → G.G),
      pr (betaMap z) (∏ i, hh (v i)) = 0 := by
    intro m hm v
    rw [← determ G F hmul hone z hz]; exact z.vanish_above m hm v
  intro m hm v a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, pr_zero]
  | add x y hx hy => rw [add_mul, pr_add, hx, hy, add_zero]
  | single g c =>
    have e : (AddMonoidAlgebra.single g c : AddMonoidAlgebra F.K G.G) = c • (hh g + 1) := by
      rw [hh, sub_add_cancel, AddMonoidAlgebra.smul_single', mul_one]
    have e2 : (hh g * ∏ i, hh (v i) : AddMonoidAlgebra F.K G.G) =
        ∏ i : Fin (m + 1), hh ((Fin.cons g v : Fin (m + 1) → G.G) i) := by
      rw [Fin.prod_univ_succ]; simp
    rw [e, smul_mul_assoc, pr_smul, add_mul, one_mul, pr_add, e2, base m hm, base (m + 1) (by omega),
      add_zero, mul_zero]

theorem single_sub_pow {K α : Type} [Field K] [AddCommGroup α] (p : ℕ) [Fact p.Prime] [CharP K p]
    (w : α) (k : ℕ) :
    (AddMonoidAlgebra.single w (1 : K) - 1 : AddMonoidAlgebra K α) ^ (p ^ k) =
      AddMonoidAlgebra.single ((p ^ k) • w) 1 - 1 := by
  haveI : CharP (AddMonoidAlgebra K α) p :=
    charP_of_injective_algebraMap (algebraMap K (AddMonoidAlgebra K α)).injective p
  rw [sub_pow_char_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]

theorem fin_rank (G : GroupObj) (F : FieldObj) {Q : Type} [Fintype Q] [DecidableEq Q]
    (π : G.G → Q) (m : ℕ) (Fq : (Fin m → Q) → F.K)
    (hF : ∀ (a : Fin m → Q) (i : Fin m), a i = π G.one → Fq a = 0) :
    IsFiniteRankTensor G F m (fun v => Fq (fun i => π (v i))) := by
  classical
  let e := (Fintype.equivFin (Fin m → Q)).symm
  refine ⟨Fintype.card (Fin m → Q), fun i => Fq (e i),
    fun i j g => if π g = e i j ∧ e i j ≠ π G.one then 1 else 0, ?_, ?_⟩
  · intro i j
    dsimp only
    rw [if_neg]
    · rfl
    · rintro ⟨h1, h2⟩; exact h2 h1.symm
  · intro v
    rw [fo_sum]
    simp only [fo_mul, fo_prod]
    rw [e.sum_comp (fun a => Fq a * ∏ j, (if π (v j) = a j ∧ a j ≠ π G.one then (1 : F.K) else 0))]
    rw [Finset.sum_eq_single (fun i => π (v i))]
    · by_cases h : ∃ j, π (v j) = π G.one
      · obtain ⟨j, hj⟩ := h; rw [hF _ j hj, zero_mul]
      · push Not at h
        rw [Finset.prod_eq_one, mul_one]
        intro j _; rw [if_pos ⟨rfl, h j⟩]
    · intro a _ ha
      have : ∃ j, π (v j) ≠ a j := by
        by_contra hc; push Not at hc; exact ha (funext fun j => (hc j).symm)
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (fun h => hj h.1)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h


theorem nsmul_one_val (n : ℕ) [NeZero n] : ∀ k : ℕ, (k • (1 : Fin n)).val = k % n
  | 0 => by simp
  | k + 1 => by
    rw [succ_nsmul, Fin.val_add, nsmul_one_val n k]
    simp [Nat.add_mod]

theorem kill (K : Type) [Field K] (p N : ℕ) [Fact p.Prime] [CharP K p] [NeZero (p ^ (N + 1))] :
    ∀ m, p ^ (N + 1) ≤ m → ∀ a : Fin m → Fin (p ^ (N + 1)),
      (∏ i, hh (a i) : AddMonoidAlgebra K (Fin (p ^ (N + 1)))) = 0 := by
  intro m hm a
  let s : AddMonoidAlgebra K (Fin (p ^ (N + 1))) := AddMonoidAlgebra.single 1 1
  have hx : ∀ x : Fin (p ^ (N + 1)),
      (hh x : AddMonoidAlgebra K (Fin (p ^ (N + 1)))) = (∑ i ∈ Finset.range x.val, s ^ i) * (s - 1) := by
    intro x
    have ex : x.val • (1 : Fin (p ^ (N + 1))) = x := by
      ext; rw [nsmul_one_val, Nat.mod_eq_of_lt x.isLt]
    rw [geom_sum_mul, AddMonoidAlgebra.single_pow, one_pow, hh, ex]
  rw [Finset.prod_congr rfl (fun i _ => hx (a i)), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h0 : (s - 1) ^ m = 0 := by
    have hs : (s - 1) ^ m = (s - 1) ^ (p ^ (N + 1)) * (s - 1) ^ (m - p ^ (N + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
    have ep : (p ^ (N + 1)) • (1 : Fin (p ^ (N + 1))) = 0 := by
      ext; rw [nsmul_one_val, Nat.mod_self]; rfl
    rw [hs, single_sub_pow, ep,
      ← AddMonoidAlgebra.one_def, sub_self, zero_mul]
  rw [h0, mul_zero]

theorem construct (G : GroupObj) (F : FieldObj) (p N : ℕ) [Fact p.Prime] [CharP F.K p]
    [NeZero (p ^ (N + 1))] (π : G.G → Fin (p ^ (N + 1)))
    (hπ : ∀ a b, π (G.mul a b) = π a + π b) (hπ1 : π G.one = 0) (ψ : Fin (p ^ (N + 1)) → F.K) :
    ∃ z : BarZero G F, IsBarZeroCocycle z ∧ ∀ g, betaMap z g = ψ (π g) := by
  classical
  refine ⟨{ bound := p ^ (N + 1)
            coords := fun m v => pr ψ (∏ i, hh (π (v i)))
            finite_rank := fun m => ?_
            vanish_above := fun m hm v => ?_ }, ?_, ?_⟩
  · apply fin_rank G F π m (fun a => pr ψ (∏ i, hh (a i)))
    intro a i hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hπ1, hh_zero]), pr_zero]
  · show pr ψ (∏ i, hh (π (v i))) = 0
    rw [kill F.K p N m (by omega) (fun i => π (v i)), pr_zero]
  · intro m j v x y
    show pr ψ (∏ i, hh (π (tupleSplit v j x y i))) = fieldSub F (fieldSub F
      (pr ψ (∏ i, hh (π (tupleUpdate v j (G.mul x y) i))))
      (pr ψ (∏ i, hh (π (tupleUpdate v j x i))))) (pr ψ (∏ i, hh (π (tupleUpdate v j y i))))
    rw [prod_split (fun g => hh (π g)), prod_update (fun g => hh (π g)),
      prod_update (fun g => hh (π g)), prod_update (fun g => hh (π g)), fo_sub, fo_sub, hπ,
      ← pr_sub, ← pr_sub]
    congr 1
    rw [← hh_add]; ring
  · intro g
    show pr ψ (∏ i : Fin 0, hh (π (Fin.elim0 i))) + pr ψ (∏ i : Fin 1, hh (π g)) = ψ (π g)
    rw [Finset.univ_eq_empty, Finset.prod_empty, Fin.prod_univ_one, pr_one, hh, pr_sub,
      pr_single, pr_one]
    ring


theorem part2 : ∀ (p : Nat) (hp : IsPrime p) (n : Nat) (_hn : 1 ≤ n) (F : FieldObj),
      fieldNatCast F p = F.zero →
      ∀ φ : (zModGroup p n hp.1).G → F.K,
        ∃ z : BarZero (zModGroup p n hp.1) F,
          IsBarZeroCocycle z ∧ ∀ g, betaMap z g = φ g := by
  intro p hp n hn F hchar φ
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hp' := (isPrime_iff p).1 hp
  haveI : Fact p.Prime := ⟨hp'⟩
  haveI : CharP F.K p := (CharP.charP_iff_prime_eq_zero hp').2 (by rw [← fo_natCast]; exact hchar)
  haveI : NeZero (p ^ (N + 1)) := ⟨pow_ne_zero _ hp'.ne_zero⟩
  obtain ⟨z, hz, hβ⟩ := construct (zModGroup p (N + 1) hp.1) F p N
    (fun x => (x : Fin (p ^ (N + 1))))
    (fun a b => Fin.ext (Fin.val_add a b).symm) (Fin.ext (by simp [zModGroup])) φ
  exact ⟨z, hz, hβ⟩

theorem const_of_kill (K : Type) [Field K] (M N : ℕ) [NeZero M] (hM : (M : K) ≠ 0)
    (φ : Fin M → K)
    (h : ∀ a : AddMonoidAlgebra K (Fin M),
      pr φ (a * (AddMonoidAlgebra.single 1 1 - 1) ^ (N + 1)) = 0) :
    ∀ g, φ g = φ 0 := by
  classical
  let s : AddMonoidAlgebra K (Fin M) := AddMonoidAlgebra.single 1 1
  open Polynomial in
  have hcop : IsCoprime ((X - C (1 : K)) ^ (N + 1)) (∑ i ∈ Finset.range M, X ^ i) := by
    apply IsCoprime.pow_left
    rw [(Polynomial.irreducible_X_sub_C (1 : K)).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot]
    simp [Polynomial.eval_finsetSum, hM]
  obtain ⟨u, w, huw⟩ := hcop
  have hsM : (∑ i ∈ Finset.range M, s ^ i) * (s - 1) = 0 := by
    rw [geom_sum_mul, AddMonoidAlgebra.single_pow, one_pow]
    have : M • (1 : Fin M) = 0 := by ext; rw [nsmul_one_val, Nat.mod_self]; rfl
    rw [this, ← AddMonoidAlgebra.one_def, sub_self]
  have key : s - 1 = Polynomial.aeval s u * (s - 1) * (s - 1) ^ (N + 1) := by
    have e := congrArg (Polynomial.aeval s) huw
    simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_sum] at e
    linear_combination (1 - s) * e + Polynomial.aeval s w * hsM
  have step : ∀ y : Fin M, φ (y + 1) = φ y := by
    intro y
    have h' : ∀ a, pr φ (a * (s - 1) ^ (N + 1)) = 0 := h
    have e3 : AddMonoidAlgebra.single y 1 * (s - 1) =
        (AddMonoidAlgebra.single y 1 * Polynomial.aeval s u * (s - 1)) * (s - 1) ^ (N + 1) := by
      conv_lhs => rw [key]
      ring
    have := h' (AddMonoidAlgebra.single y 1 * Polynomial.aeval s u * (s - 1))
    rw [← e3] at this
    rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one, pr_sub, pr_single,
      pr_single] at this
    linear_combination this
  have hk : ∀ k : ℕ, φ (k • 1) = φ 0 := by
    intro k
    induction k with
    | zero => rw [zero_nsmul]
    | succ k ih => rw [succ_nsmul, step, ih]
  intro g
  have : g = g.val • (1 : Fin M) := by ext; rw [nsmul_one_val, Nat.mod_eq_of_lt g.isLt]
  rw [this, hk]


theorem part3 : ∀ (p : Nat) (hp : IsPrime p) (n : Nat) (_hn : 1 ≤ n) (F : FieldObj),
      fieldNatCast F p ≠ F.zero →
      (∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
        ∀ g, betaMap z g = betaMap z (zModGroup p n hp.1).one) ∧
      (∃ φ : (zModGroup p n hp.1).G → F.K,
        ∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
          ¬ (∀ g, betaMap z g = φ g)) := by
  classical
  intro p hp n hn F hchar
  have h2 : 2 ≤ p ^ n := by
    have := Nat.one_lt_pow (show n ≠ 0 by omega) (show 1 < p by have := hp.1; omega)
    omega
  haveI : NeZero (p ^ n) := ⟨by omega⟩
  letI inst : AddCommGroup (zModGroup p n hp.1).G := inferInstanceAs (AddCommGroup (Fin (p ^ n)))
  have hmul : ∀ a b : (zModGroup p n hp.1).G, (zModGroup p n hp.1).mul a b = a + b :=
    fun a b => Fin.ext (Fin.val_add (n := p ^ n) a b).symm
  have hone : (zModGroup p n hp.1).one = (0 : Fin (p ^ n)) := Fin.ext (by simp [zModGroup])
  have hM : ((p ^ n : ℕ) : F.K) ≠ 0 := by
    rw [Nat.cast_pow]; apply pow_ne_zero; rw [← fo_natCast]; exact hchar
  have hc : ∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
      ∀ g, betaMap z g = betaMap z (zModGroup p n hp.1).one := by
    intro z hz g
    have hv := vanish (zModGroup p n hp.1) F hmul hone z hz (z.bound + 1) (by omega)
      (fun _ => (1 : Fin (p ^ n)))
    have := const_of_kill F.K (p ^ n) z.bound hM (betaMap z) (by
      intro a
      have := hv a
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact this) g
    rw [this, hone]
  refine ⟨hc, fun g => if g = (zModGroup p n hp.1).one then 1 else 0, fun z hz hβ => ?_⟩
  have e1 := hc z hz (1 : Fin (p ^ n))
  rw [hβ (1 : Fin (p ^ n)), hβ (zModGroup p n hp.1).one] at e1
  dsimp only at e1
  have hne : ¬ ((1 : Fin (p ^ n)) = (zModGroup p n hp.1).one) := by
    rw [hone]; intro h
    have := congrArg Fin.val h
    rw [← one_nsmul (1 : Fin (p ^ n)), nsmul_one_val, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  simp at e1
  exact hne e1


theorem padic_ext {p : ℕ} (x y : S_mo_394943.PadicInt p) (h : ∀ n, (x.coeff n).val = (y.coeff n).val) : x = y := by
  cases x; cases y; congr; funext n; exact Fin.ext (h n)

def padicACG (p : ℕ) (hp : 2 ≤ p) : AddCommGroup (padicGroup p hp).G where
  add := (padicGroup p hp).mul
  zero := (padicGroup p hp).one
  neg := (padicGroup p hp).inv
  add_assoc := (padicGroup p hp).mul_assoc
  zero_add := (padicGroup p hp).one_mul
  add_zero := (padicGroup p hp).mul_one
  neg_add_cancel := (padicGroup p hp).mul_left_inv
  nsmul := @nsmulRec _ ⟨(padicGroup p hp).one⟩ ⟨(padicGroup p hp).mul⟩
  zsmul := @zsmulRec _ ⟨(padicGroup p hp).one⟩ ⟨(padicGroup p hp).mul⟩ ⟨(padicGroup p hp).inv⟩
    (@nsmulRec _ ⟨(padicGroup p hp).one⟩ ⟨(padicGroup p hp).mul⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add_comm := fun a b => padic_ext _ _ (fun n => by
    show ((a.coeff n).val + (b.coeff n).val) % p ^ (n + 1) =
      ((b.coeff n).val + (a.coeff n).val) % p ^ (n + 1)
    rw [Nat.add_comm])

theorem nsmul_coeff (p : ℕ) (hp : 2 ≤ p) (x : (padicGroup p hp).G) (j : ℕ) :
    letI := padicACG p hp
    ∀ k : ℕ, ((k • x : S_mo_394943.PadicInt p).coeff j).val = (k * (x.coeff j).val) % p ^ (j + 1) := by
  letI := padicACG p hp
  intro k
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [succ_nsmul]
    show (((_ : S_mo_394943.PadicInt p).coeff j).val + (x.coeff j).val) % p ^ (j + 1) = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem chain {p : ℕ} (x : S_mo_394943.PadicInt p) (a : ℕ) :
    ∀ b, (x.coeff (a + b)).val % p ^ (a + 1) = (x.coeff a).val
  | 0 => Nat.mod_eq_of_lt (x.coeff a).isLt
  | b + 1 => by
    have hd : p ^ (a + 1) ∣ p ^ (a + b + 1) := pow_dvd_pow p (by omega)
    rw [← Nat.mod_mod_of_dvd _ hd, show a + (b + 1) = a + b + 1 from rfl, x.compat (a + b),
      chain x a b]

theorem chain' {p : ℕ} (x : S_mo_394943.PadicInt p) (a k : ℕ) (h : a ≤ k) :
    (x.coeff k).val % p ^ (a + 1) = (x.coeff a).val := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  exact chain x a b

def ofNatP (p : ℕ) (hp : 2 ≤ p) (k : ℕ) : S_mo_394943.PadicInt p where
  coeff := fun j => ⟨k % p ^ (j + 1), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  compat := fun j => Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))

def divP (p : ℕ) (hp : 2 ≤ p) (d : S_mo_394943.PadicInt p) (n : ℕ) : S_mo_394943.PadicInt p where
  coeff := fun j => ⟨(d.coeff (j + (n + 1))).val / p ^ (n + 1), by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← pow_add]
    have := (d.coeff (j + (n + 1))).isLt
    exact lt_of_lt_of_eq this (by congr 1; omega)⟩
  compat := fun j => by
    show (d.coeff (j + 1 + (n + 1))).val / p ^ (n + 1) % p ^ (j + 1) =
      (d.coeff (j + (n + 1))).val / p ^ (n + 1)
    rw [← Nat.mod_mul_right_div_self, ← pow_add, show n + 1 + (j + 1) = j + (n + 1) + 1 by omega,
      chain' d _ _ (by omega)]

theorem divP_spec (p : ℕ) (hp : 2 ≤ p) (d : S_mo_394943.PadicInt p) (n : ℕ) (h0 : (d.coeff n).val = 0) :
    letI := padicACG p hp
    (p ^ (n + 1)) • (show (padicGroup p hp).G from divP p hp d n) = d := by
  letI := padicACG p hp
  apply padic_ext
  intro j
  rw [nsmul_coeff]
  show p ^ (n + 1) * ((d.coeff (j + (n + 1))).val / p ^ (n + 1)) % p ^ (j + 1) = _
  have hdvd : p ^ (n + 1) ∣ (d.coeff (j + (n + 1))).val := by
    apply Nat.dvd_of_mod_eq_zero
    rw [chain' d n _ (by omega), h0]
  rw [Nat.mul_div_cancel' hdvd, chain' d j _ (by omega)]


theorem loc_const_of (p : ℕ) (hp : IsPrime p) (F : FieldObj) [Fact p.Prime] [CharP F.K p]
    (z : BarZero (padicGroup p hp.1) F) (hz : IsBarZeroCocycle z) :
    IsLocallyConstant p F (betaMap z) := by
  letI inst := padicACG p hp.1
  have hmul : ∀ a b : (padicGroup p hp.1).G, (padicGroup p hp.1).mul a b = a + b := fun _ _ => rfl
  have hone : (padicGroup p hp.1).one = 0 := rfl
  let N := z.bound
  have key : ∀ x y : (padicGroup p hp.1).G, S_mo_394943.PadicInt.coeff x N = S_mo_394943.PadicInt.coeff y N →
      betaMap z x = betaMap z y := by
    intro x y hxy
    let d : (padicGroup p hp.1).G := y - x
    have h0 : (S_mo_394943.PadicInt.coeff d N).val = 0 := by
      show ((S_mo_394943.PadicInt.coeff y N).val + (p ^ (N + 1) - (S_mo_394943.PadicInt.coeff x N).val) % p ^ (N + 1))
        % p ^ (N + 1) = 0
      rw [← hxy, Nat.add_mod_mod, Nat.add_sub_cancel' (le_of_lt (S_mo_394943.PadicInt.coeff x N).isLt),
        Nat.mod_self]
    have hw' : (p ^ (N + 1)) • (show (padicGroup p hp.1).G from divP p hp.1 d N) = d :=
      divP_spec p hp.1 d N h0
    have hy : y = x + d := by simp [d]
    have hlt : N < p ^ (N + 1) := lt_trans (Nat.lt_pow_self (by have := hp.1; omega))
      (Nat.pow_lt_pow_right (by have := hp.1; omega) (by omega))
    have hv := vanish (padicGroup p hp.1) F hmul hone z hz (p ^ (N + 1)) hlt
      (fun _ => (show (padicGroup p hp.1).G from divP p hp.1 d N)) (AddMonoidAlgebra.single x 1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hh, single_sub_pow, hw', mul_sub,
      mul_one, AddMonoidAlgebra.single_mul_single, mul_one, pr_sub, pr_single, pr_single, ← hy]
      at hv
    linear_combination -hv
  exact ⟨N, fun x y hxy => key x y hxy⟩


theorem part4 : ∀ (p : Nat) (hp : IsPrime p) (F : FieldObj),
      fieldNatCast F p = F.zero →
      (∀ φ : S_mo_394943.PadicInt p → F.K,
        (∃ z : BarZero (padicGroup p hp.1) F,
          IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ x) ↔
        IsLocallyConstant p F φ) ∧
      (∃ φ : S_mo_394943.PadicInt p → F.K,
        ∀ z : BarZero (padicGroup p hp.1) F, IsBarZeroCocycle z →
          ¬ (∀ x, betaMap z x = φ x)) := by
  classical
  intro p hp F hchar
  have hp' := (isPrime_iff p).1 hp
  haveI : Fact p.Prime := ⟨hp'⟩
  haveI : CharP F.K p := (CharP.charP_iff_prime_eq_zero hp').2 (by rw [← fo_natCast]; exact hchar)
  have h2 := hp.1
  have fwd : ∀ φ : S_mo_394943.PadicInt p → F.K, (∃ z : BarZero (padicGroup p hp.1) F,
      IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ x) → IsLocallyConstant p F φ := by
    rintro φ ⟨z, hz, hβ⟩
    obtain ⟨n, hn⟩ := loc_const_of p hp F z hz
    exact ⟨n, fun x y hxy => (hβ x).symm.trans ((hn x y hxy).trans (hβ y))⟩
  refine ⟨fun φ => ⟨fwd φ, ?_⟩, ?_⟩
  · rintro ⟨n, hn⟩
    haveI : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp'.ne_zero⟩
    obtain ⟨z, hz, hβ⟩ := construct (padicGroup p hp.1) F p n
      (fun x => S_mo_394943.PadicInt.coeff x n)
      (fun a b => Fin.ext (Fin.val_add (S_mo_394943.PadicInt.coeff a n) (S_mo_394943.PadicInt.coeff b n)).symm)
      (Fin.ext (by simp [padicGroup])) (fun q => φ (ofNatP p hp.1 q.val))
    refine ⟨z, hz, fun x => ?_⟩
    rw [hβ]
    apply hn
    apply Fin.ext
    show (S_mo_394943.PadicInt.coeff x n).val % p ^ (n + 1) = _
    exact Nat.mod_eq_of_lt (S_mo_394943.PadicInt.coeff x n).isLt
  · refine ⟨fun x => if x = (padicGroup p hp.1).one then 1 else 0, fun z hz hβ => ?_⟩
    obtain ⟨n, hn⟩ := fwd _ ⟨z, hz, hβ⟩
    have hc : S_mo_394943.PadicInt.coeff (ofNatP p hp.1 (p ^ (n + 1))) n =
        S_mo_394943.PadicInt.coeff ((padicGroup p hp.1).one) n := by
      apply Fin.ext
      show p ^ (n + 1) % p ^ (n + 1) = 0
      exact Nat.mod_self _
    have := hn _ _ hc
    have hne : ofNatP p hp.1 (p ^ (n + 1)) ≠ (padicGroup p hp.1).one := by
      intro h
      have := congrArg (fun x : S_mo_394943.PadicInt p => (S_mo_394943.PadicInt.coeff x (n + 1)).val) h
      change p ^ (n + 1) % p ^ (n + 1 + 1) = 0 at this
      rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))] at this
      exact pow_ne_zero _ hp'.ne_zero this
    dsimp only at this
    rw [if_neg hne] at this
    split_ifs at this with hh0
    · exact zero_ne_one this
    · exact hh0 rfl

end OMA.P394943

theorem OMA.solution : type_of% @OMA.S_mo_394943.main :=
  ⟨OMA.P394943.part0.1, OMA.P394943.part0.2, OMA.P394943.part1, OMA.P394943.part2,
    OMA.P394943.part3, OMA.P394943.part4⟩

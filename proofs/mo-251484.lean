import OMAStatements.S_mo_251484
import Mathlib

-- Problem: mo-251484
-- Upstream: https://mathoverflow.net/questions/251484
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P251484
open OMA.S_mo_251484

theorem concrete1 :
    (let U_V4 : Fin 4 → Prop := fun j => 2 ≤ j.val
     let V : Fin 5 := ⟨4, by decide⟩
     IsGInvariant D8 N_V4 intCharRing T_V4 U_V4 ∧
     IsUnipotentDef1 compat_V4 U_V4 V ∧
     IsUnipotentDef2Sum compat_V4 U_V4 V ∧
     ¬ IsUnipotentDef2Strict T_D8 T_V4 U_V4 V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∀ g : Fin 8, ∀ j : Fin 4, 2 ≤ j.val → 2 ≤ (v4ConjIdx g j).val
    decide
  · show ∃ j : Fin 4, 2 ≤ j.val ∧ 0 < v4ResMult 4 j
    decide
  · show (∃ j : Fin 4, 0 < v4ResMult 4 j) ∧ ∀ j : Fin 4, 0 < v4ResMult 4 j → 2 ≤ j.val
    decide
  · show ¬ ∃ j : Fin 4, 2 ≤ j.val ∧ ∀ a : Fin 4, @Eq Int (d8Chi 4 (N_V4.incl a)) (v4Theta j a)
    decide

theorem concrete2 :
    (let U_Z2 : Fin 2 → Prop := fun j => j.val = 1
     let V : Fin 5 := ⟨4, by decide⟩
     (∀ g j, U_Z2 j → T_Z2.conjIdx g j = j) ∧
     IsUnipotentDef1 compat_Z2 U_Z2 V ∧
     ¬ IsUnipotentDef2Strict T_D8 T_Z2 U_Z2 V) := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · show ∃ j : Fin 2, j.val = 1 ∧ 0 < z2ResMult 4 j
    decide
  · show ¬ ∃ j : Fin 2, j.val = 1 ∧ ∀ a : Fin 2, @Eq Int (d8Chi 4 (N_Z2.incl a)) (z2Theta j a)
    decide

theorem concrete3 :
    (let U_V4_inv : Fin 4 → Prop := fun j => j.val < 2
     ∀ i : Fin 5,
       IsUnipotentDef1 compat_V4 U_V4_inv i ↔ IsUnipotentDef2Strict T_D8 T_V4 U_V4_inv i) := by
  show ∀ i : Fin 5, (∃ j : Fin 4, j.val < 2 ∧ 0 < v4ResMult i j) ↔
    ∃ j : Fin 4, j.val < 2 ∧ ∀ a : Fin 4, @Eq Int (d8Chi i (N_V4.incl a)) (v4Theta j a)
  decide

/-! group part -/

def GT (G : FinGroup) := Fin G.n

instance (G : FinGroup) : Group (GT G) :=
  { mul := G.mul, one := G.one, inv := G.inv, mul_assoc := G.mul_assoc,
    one_mul := G.one_mul, mul_one := G.mul_one, inv_mul_cancel := G.mul_left_inv }

theorem g_inv_inv (G : FinGroup) (g : Fin G.n) : G.inv (G.inv g) = g :=
  inv_inv (G := GT G) g

theorem g_conj_inj (G : FinGroup) (g : Fin G.n) :
    Function.Injective (fun x => G.mul (G.mul (G.inv g) x) g) := by
  have h : ∀ (g x y : GT G), g⁻¹ * x * g = g⁻¹ * y * g → x = y := by
    intro g x y h
    exact mul_left_cancel (mul_right_cancel h)
  exact fun x y hxy => h g x y hxy

theorem g_conj_bij (G : FinGroup) (g : Fin G.n) :
    Function.Bijective (fun x => G.mul (G.mul (G.inv g) x) g) :=
  Finite.injective_iff_bijective.mp (g_conj_inj G g)

theorem findAux_spec {k : Nat} (p : Fin k → Bool) (fb : Fin k) :
    ∀ (i : Nat) (hi : i ≤ k), (∃ a : Fin k, a.val < i ∧ p a = true) →
      p (findFinAux p fb i hi) = true
  | 0, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | i + 1, hi, ⟨a, ha, hp⟩ => by
      unfold findFinAux
      by_cases hq : p ⟨i, hi⟩ = true
      · simp [hq]
      · simp only [hq]
        refine findAux_spec p fb i _ ⟨a, ?_, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
        · exact h
        · exact absurd (by rw [← hp]; congr 1; exact Fin.ext h.symm) hq

theorem incl_pre (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (h : N.mem g = true) :
    N.incl (preimageN G N g) = g := by
  obtain ⟨a, ha⟩ := (N.mem_iff g).mp h
  have := findAux_spec (fun a : Fin N.m => decide (N.incl a = g)) ⟨0, N.pos⟩ N.m (Nat.le_refl _)
    ⟨a, a.isLt, by simpa using ha⟩
  exact of_decide_eq_true this

theorem mem_conj (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    N.mem (G.mul (G.mul (G.inv g) (N.incl a)) g) = true := by
  have := N.normal (G.inv g) (N.incl a) ((N.mem_iff _).mpr ⟨a, rfl⟩)
  rwa [g_inv_inv] at this

theorem incl_conj (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    N.incl (conjN G N g a) = G.mul (G.mul (G.inv g) (N.incl a)) g :=
  incl_pre G N _ (mem_conj G N g a)

theorem conjN_bij (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) :
    Function.Bijective (conjN G N g) := by
  refine Finite.injective_iff_bijective.mp fun a b h => ?_
  have h2 := congrArg N.incl h
  rw [incl_conj, incl_conj] at h2
  exact N.incl_inj _ _ (g_conj_inj G g h2)

/-! ring part -/

theorem mz (R : CharRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rwa [← R.add_assoc, R.add_left_neg, R.zero_add] at h2

instance zI (R : CharRing) : Zero R.Carrier := ⟨R.zero⟩
instance oI (R : CharRing) : One R.Carrier := ⟨R.one⟩
instance aI (R : CharRing) : Add R.Carrier := ⟨R.add⟩
instance nI (R : CharRing) : Neg R.Carrier := ⟨R.neg⟩

instance crI (R : CharRing) : CommRing R.Carrier :=
  { add := R.add, zero := R.zero, neg := R.neg, mul := R.mul, one := R.one
    add_assoc := R.add_assoc, zero_add := R.zero_add
    add_zero := fun a => (R.add_comm a R.zero).trans (R.zero_add a)
    add_comm := R.add_comm, neg_add_cancel := R.add_left_neg
    mul_assoc := R.mul_assoc, one_mul := R.one_mul
    mul_one := fun a => (R.mul_comm a R.one).trans (R.one_mul a)
    mul_comm := R.mul_comm, left_distrib := R.left_distrib
    right_distrib := fun a b c => by
      show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
      rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    zero_mul := fun a => (R.mul_comm _ _).trans (mz R a)
    mul_zero := mz R
    nsmul := nsmulRec, zsmul := zsmulRec }

def cj (R : CharRing) : R.Carrier →+* R.Carrier :=
  RingHom.mk' { toFun := R.conj, map_one' := R.conj_one, map_mul' := R.conj_mul } R.conj_add

theorem nc (R : CharRing) (k : Nat) : natCast R k = (k : R.Carrier) := by
  induction k with
  | zero => exact Nat.cast_zero.symm
  | succ k ih => rw [Nat.cast_succ, ← ih]; rfl

theorem fs (R : CharRing) {k : Nat} (f : Fin k → R.Carrier) : finSum R f = ∑ i, f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

theorem canc (R : CharRing) (k : Nat) (a b : R.Carrier) (hk : 0 < k)
    (h : (k : R.Carrier) * a = k * b) : a = b := by
  have hr : ∀ k : Nat, (Nat.rec R.zero (fun _ acc => R.add acc R.one) k : R.Carrier)
      = (k : R.Carrier) := by
    intro k
    rw [← nc]
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun z => R.add z R.one) ih
  apply R.nat_pos_cancel k a b hk
  rw [hr k]
  exact h

theorem cz (R : CharRing) : CharZero R.Carrier := by
  refine charZero_of_inj_zero fun k hk => ?_
  by_contra h
  exact R.one_ne_zero (canc R k 1 0 (Nat.pos_of_ne_zero h) (by rw [hk]; simp))

theorem orth1 (R : CharRing) {r n : Nat} (φ : Fin r → Fin n → R.Carrier) (M : R.Carrier)
    (o : ∀ i j, ∑ a, φ i a * cj R (φ j a) = if i = j then M else 0)
    (c : Fin r → R.Carrier) (k : Fin r) :
    ∑ a, (∑ j, c j * φ j a) * cj R (φ k a) = c k * M := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, o]
  simp

theorem orth2 (R : CharRing) {r n : Nat} (φ : Fin r → Fin n → R.Carrier) (M : R.Carrier)
    (o : ∀ i j, ∑ a, φ i a * cj R (φ j a) = if i = j then M else 0)
    (c : Fin r → Nat) (k : Fin r) :
    ∑ a, φ k a * cj R (∑ j, (c j : R.Carrier) * φ j a) = c k * M := by
  simp_rw [map_sum, map_mul, map_natCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fun (j : Fin r) (a : Fin n) =>
    mul_left_comm (φ k a) (c j : R.Carrier) (cj R (φ j a)), ← Finset.mul_sum, o]
  simp

theorem part1 (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TN : NormalIrrTable G N R) (Idx : Type)
    (act : Fin G.n → Idx → Idx) (fam : Idx → Fin N.m → R.Carrier)
    (h : ∀ g t a, conjFuncN G N R g (fam t) a = fam (act g t) a) :
    IsGInvariant G N R TN (UnipotentFromFamily G N R TN fam) := by
  rintro g j ⟨t, ht⟩
  refine ⟨act g t, fun h0 => ht ?_⟩
  rw [← h0]
  unfold scaledInnerN
  rw [fs, fs, ← (conjN_bij G N g).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← h, ← TN.conj_eq]
  rfl

section
variable {G : FinGroup} {N : NormalSubgroup G} {R : CharRing}
  {TG : IrrTable G R} {TN : NormalIrrTable G N R} (C : ResIndCompat G N R TG TN)

theorem oN (TN : NormalIrrTable G N R) (i j) : ∑ a, TN.theta i a * cj R (TN.theta j a)
    = if i = j then (N.m : R.Carrier) else 0 := by
  have := TN.ortho i j
  unfold scaledInnerN at this
  rw [fs, nc] at this
  exact this

theorem oG (TG : IrrTable G R) (i j) : ∑ a, TG.chi i a * cj R (TG.chi j a)
    = if i = j then (G.n : R.Carrier) else 0 := by
  have := TG.ortho i j
  unfold scaledInner at this
  rw [fs, nc] at this
  exact this

include C in
theorem resE (i a) : TG.chi i (N.incl a) = ∑ j, (C.resMult i j : R.Carrier) * TN.theta j a := by
  have := C.res_decomp i a
  rw [fs] at this
  simp_rw [nc] at this
  exact this

theorem indE (j g) : ∑ x, extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x)
    = (N.m : R.Carrier) * ∑ i, (C.indMult j i : R.Carrier) * TG.chi i g := by
  have := C.ind_decomp j g
  unfold scaledInd at this
  rw [fs, fs] at this
  simp_rw [nc] at this
  exact this

theorem chi_conj (TG : IrrTable G R) (i x g) :
    TG.chi i (G.mul (G.mul (G.inv x) g) x) = TG.chi i g := by
  have := TG.isClass i (G.inv x) g
  rwa [g_inv_inv] at this

theorem ext_incl (θ : Fin N.m → R.Carrier) (a : Fin N.m) :
    extZeroN G N R θ (N.incl a) = θ a := by
  have hm : N.mem (N.incl a) = true := (N.mem_iff _).mpr ⟨a, rfl⟩
  unfold extZeroN
  rw [if_pos hm]
  exact congrArg θ (N.incl_inj _ _ (incl_pre G N _ hm))

theorem inner_res (i k) : ∑ a, TG.chi i (N.incl a) * cj R (TN.theta k a)
    = (C.resMult i k : R.Carrier) * N.m := by
  simp_rw [resE C]
  exact orth1 R TN.theta _ (oN TN) _ k

theorem frob (j i) : C.indMult j i = C.resMult i j := by
  have := cz R
  have h1 : ∑ g, (∑ x, extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x))
      * cj R (TG.chi i g) = N.m * (C.indMult j i * G.n) := by
    simp_rw [indE C, mul_assoc]
    rw [← Finset.mul_sum, orth1 R TG.chi _ (oG TG)]
  have h2 : ∑ g, (∑ x, extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x))
      * cj R (TG.chi i g) = G.n * (C.resMult i j * N.m) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h3 : ∀ x : Fin G.n, ∑ g, extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x)
        * cj R (TG.chi i g) = C.resMult i j * N.m := by
      intro x
      have e := (g_conj_bij G x).sum_comp
        (fun g => extZeroN G N R (TN.theta j) g * cj R (TG.chi i g))
      simp only [chi_conj] at e
      rw [e, ← orth2 R TN.theta _ (oN TN) (C.resMult i) j]
      symm
      apply Fintype.sum_of_injective N.incl (fun a b => N.incl_inj a b)
      · intro g hg
        have : ¬ N.mem g = true := fun h => hg ((N.mem_iff g).mp h)
        unfold extZeroN
        rw [if_neg this]
        exact zero_mul _
      · intro a
        rw [ext_incl, resE C]
    rw [Finset.sum_congr rfl fun x _ => h3 x]
    simp
  have h4 := h1.symm.trans h2
  have h5 : N.m * (C.indMult j i * G.n) = G.n * (C.resMult i j * N.m) := by exact_mod_cast h4
  have : (N.m * G.n) * C.indMult j i = (N.m * G.n) * C.resMult i j := by
    calc _ = N.m * (C.indMult j i * G.n) := by ring
      _ = _ := h5
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos N.pos G.pos) this

theorem natm (N : NormalSubgroup G) (R : CharRing) {a b : Nat}
    (h : (a : R.Carrier) * N.m = b * N.m) : a = b := by
  have := cz R
  exact Nat.eq_of_mul_eq_mul_right N.pos (by exact_mod_cast h)

theorem invar (i g j) : C.resMult i (TN.conjIdx g j) = C.resMult i j := by
  apply natm N R
  rw [← inner_res C, ← inner_res C, ← (conjN_bij G N g).sum_comp
    (fun a => TG.chi i (N.incl a) * cj R (TN.theta j a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [incl_conj, chi_conj, ← TN.conj_eq]
  rfl

theorem orbit (i j₁ j₂) (h1 : 0 < C.resMult i j₁) (h2 : 0 < C.resMult i j₂) :
    ∃ g : Fin G.n, TN.conjIdx g j₁ = j₂ := by
  have := cz R
  by_contra hne
  have hne' : ∀ g, TN.conjIdx g j₁ ≠ j₂ := fun g h => hne ⟨g, h⟩
  have e1 : ∑ a, (∑ x, extZeroN G N R (TN.theta j₁) (G.mul (G.mul (G.inv x) (N.incl a)) x))
      * cj R (TN.theta j₂ a) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    have := oN TN (TN.conjIdx x j₁) j₂
    rw [if_neg (hne' x)] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← incl_conj, ext_incl, ← TN.conj_eq]
    rfl
  have e2 : ∑ a, (∑ x, extZeroN G N R (TN.theta j₁) (G.mul (G.mul (G.inv x) (N.incl a)) x))
      * cj R (TN.theta j₂ a)
      = N.m * ∑ k, (C.indMult j₁ k : R.Carrier) * (C.resMult k j₂ * N.m) := by
    simp_rw [indE C, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, inner_res C]
  have e3 := e2.symm.trans e1
  have e4 : N.m * ∑ k, C.indMult j₁ k * (C.resMult k j₂ * N.m) = 0 := by exact_mod_cast e3
  have e5 := (Nat.mul_eq_zero.mp e4).resolve_left N.pos.ne'
  have e6 := Finset.sum_eq_zero_iff.mp e5 i (Finset.mem_univ _)
  rw [frob C] at e6
  exact absurd e6 (Nat.mul_pos h1 (Nat.mul_pos h2 N.pos)).ne'

theorem part3 (U : Fin TN.r → Prop) (hU : IsGInvariant G N R TN U) (i : Fin TG.r) :
    IsUnipotentDef1 C U i ↔ IsUnipotentDef2Sum C U i := by
  constructor
  · rintro ⟨j, hj, hp⟩
    refine ⟨⟨j, hp⟩, fun k hk => ?_⟩
    obtain ⟨g, rfl⟩ := orbit C i j k hp hk
    exact hU g j hj
  · rintro ⟨⟨j, hp⟩, h⟩
    exact ⟨j, h j hp, hp⟩

theorem part4 (U : Fin TN.r → Prop) (i : Fin TG.r) :
    IsUnipotentDef2Strict TG TN U i ↔
        ∃ j : Fin TN.r, U j ∧ C.resMult i j = 1 ∧
          ∀ g : Fin G.n, TN.conjIdx g j = j := by
  constructor
  · rintro ⟨j, hj, h⟩
    have key : ∀ k, C.resMult i k = if j = k then 1 else 0 := by
      intro k
      apply natm N R
      rw [← inner_res C]
      have h' : ∀ a, TG.chi i (N.incl a) = TN.theta j a := h
      simp_rw [h']
      rw [oN]
      split <;> simp
    refine ⟨j, hj, by simp [key], fun g => ?_⟩
    have := invar C i g j
    rw [key, key] at this
    by_contra hne
    rw [if_neg (Ne.symm hne)] at this
    simp at this
  · rintro ⟨j, hj, h1, hg⟩
    refine ⟨j, hj, fun a => ?_⟩
    show TG.chi i (N.incl a) = _
    rw [resE C, Finset.sum_eq_single j]
    · rw [h1]; simp
    · intro k _ hk
      have : C.resMult i k = 0 := by
        by_contra h0
        obtain ⟨g, e⟩ := orbit C i j k (by omega) (by omega)
        exact hk (e.symm.trans (hg g))
      rw [this]; simp
    · simp
end

end OMA.P251484

theorem OMA.solution : type_of% @OMA.S_mo_251484.main := by
  refine ⟨OMA.P251484.part1, ?_, ?_, ?_, OMA.P251484.concrete1, OMA.P251484.concrete2,
    OMA.P251484.concrete3⟩
  · intro G N R TG TN C
    exact ⟨OMA.P251484.frob C, OMA.P251484.invar C, OMA.P251484.orbit C⟩
  · intro G N R TG TN C U hU i
    exact OMA.P251484.part3 C U hU i
  · intro G N R TG TN C U i
    exact OMA.P251484.part4 C U i

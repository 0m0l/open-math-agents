import OMAStatements.S_mo_14805
import Mathlib
-- Credit: @pankajarm

namespace OMA.X262W2

open OMA.S_mo_14805

theorem K_add_zero (K : CharZeroField) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

instance instZeroK (K : CharZeroField) : Zero K.carrier := ⟨K.zero⟩
instance instAddK (K : CharZeroField) : Add K.carrier := ⟨K.add⟩
instance instNegK (K : CharZeroField) : Neg K.carrier := ⟨K.neg⟩

instance instAddCommGroupK (K : CharZeroField) : AddCommGroup K.carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K_add_zero K
  add_comm := K.add_comm
  neg_add_cancel := fun a => by
    show K.add (K.neg a) a = K.zero
    rw [K.add_comm]; exact K.add_neg a
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem K_mul_zero (K : CharZeroField) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h
  have h2 : K.mul a K.zero + K.mul a K.zero = K.mul a K.zero + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

open Classical in
noncomputable instance instFieldK (K : CharZeroField) : Field K.carrier where
  __ := instAddCommGroupK K
  mul := K.mul
  one := K.one
  inv := fun a => if a = K.zero then K.zero else K.inv a
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by
    show K.mul a K.one = a
    rw [K.mul_comm]; exact K.one_mul a
  zero_mul := fun a => by
    show K.mul K.zero a = K.zero
    rw [K.mul_comm]; exact K_mul_zero K a
  mul_zero := K_mul_zero K
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c, K.mul_comm c]
  mul_comm := K.mul_comm
  exists_pair_ne := ⟨K.one, K.zero, K.one_ne_zero⟩
  mul_inv_cancel := fun a ha => by
    show K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    rw [if_neg (show ¬ a = K.zero from ha)]; exact K.mul_inv a ha
  inv_zero := by
    show (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero
    rw [if_pos rfl]
  natCast := natCastAux K.zero K.one K.add
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := kIntCast K
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance instCharZeroK (K : CharZeroField) : CharZero K.carrier :=
  charZero_of_inj_zero (fun n hn => by
    by_contra h
    exact K.char_zero n h hn)

theorem kIntCast_eq (K : CharZeroField) (n : Int) : kIntCast K n = (n : K.carrier) := rfl

theorem kSum_eq (K : CharZeroField) (n : Nat) (f : Nat → K.carrier) :
    kSum K n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

variable {K : CharZeroField}

theorem KV_add_zero (V : KVec K) (a : V.carrier) : V.add a V.zero = a := by
  rw [V.add_comm]; exact V.zero_add a

instance instZeroV (V : KVec K) : Zero V.carrier := ⟨V.zero⟩
instance instAddV (V : KVec K) : Add V.carrier := ⟨V.add⟩
instance instNegV (V : KVec K) : Neg V.carrier := ⟨V.neg⟩

instance instAddCommGroupV (V : KVec K) : AddCommGroup V.carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := KV_add_zero V
  add_comm := V.add_comm
  neg_add_cancel := fun a => by
    show V.add (V.neg a) a = V.zero
    rw [V.add_comm]; exact V.add_neg a
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem KV_smul_zero (V : KVec K) (a : K.carrier) : V.smul a V.zero = V.zero := by
  have h := V.smul_add a V.zero V.zero
  rw [V.zero_add] at h
  have h2 : V.smul a V.zero + V.smul a V.zero = V.smul a V.zero + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem KV_zero_smul (V : KVec K) (u : V.carrier) : V.smul K.zero u = V.zero := by
  have h := V.add_smul K.zero K.zero u
  rw [K.zero_add] at h
  have h2 : V.smul K.zero u + V.smul K.zero u = V.smul K.zero u + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

instance instModuleV (V : KVec K) : Module K.carrier V.carrier where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_zero := KV_smul_zero V
  smul_add := V.smul_add
  add_smul := V.add_smul
  zero_smul := KV_zero_smul V

theorem vecSum_eq (V : KVec K) (n : Nat) (f : Nat → V.carrier) :
    vecSum V n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem vecListSum_eq (V : KVec K) (l : List V.carrier) : vecListSum V l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.sum_cons, ← ih]; rfl

def toLin (V : KVec K) (E : KLinEndo V) : V.carrier →ₗ[K.carrier] V.carrier where
  toFun := E.toFun
  map_add' := E.map_add
  map_smul' := E.map_smul

theorem intSmul_eq (V : KVec K) (d : Int) (v : V.carrier) : intSmul V d v = (d : K.carrier) • v := rfl

noncomputable def mkVec (X : Type) [AddCommGroup X] [Module K.carrier X] : KVec K where
  carrier := X
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := fun u => one_smul K.carrier u

noncomputable def mkEndo (X : Type) [AddCommGroup X] [Module K.carrier X] (f : X →ₗ[K.carrier] X) :
    KLinEndo (mkVec (K := K) X) := ⟨f, f.map_add, f.map_smul⟩

noncomputable def gmMod (V : KVec K) (E : KLinEndo V) : FormalGmMod K where
  vec := V
  act f m := V.smul (f 0) m
  act_add_left f g m := add_smul (f 0) (g 0) m
  act_add_right f m₁ m₂ := smul_add (f 0) m₁ m₂
  act_smul_left a f m := mul_smul a (f 0) m
  act_smul_right f a m := by
    show (f 0) • (a • m) = a • ((f 0) • m)
    rw [smul_comm]
  act_mul f g m := by
    show ((0 : K.carrier) + f 0 * g (0 - 0)) • m = f 0 • (g 0 • m)
    rw [zero_add, mul_smul]
  euler := E
  leibniz f m := by
    show E.toFun (f 0 • m) = ((0 : K.carrier) * f 0) • m + f 0 • E.toFun m
    rw [zero_mul, zero_smul, zero_add]
    exact E.map_smul _ _

theorem prodEig (V : KVec K) (E : V.carrier →ₗ[K.carrier] V.carrier) (S : List K.carrier)
    (x : V.carrier) (d : K.carrier) (hx : E x = d • x) :
    (S.map fun μ => E - μ • (1 : V.carrier →ₗ[K.carrier] V.carrier)).prod x
      = (S.map fun μ => d - μ).prod • x := by
  induction S with
  | nil => simp
  | cons μ S ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hx, mul_smul]
    rw [← sub_smul, smul_comm]

theorem listKill (V : KVec K) (F : V.carrier →ₗ[K.carrier] V.carrier) (l : List (Int × V.carrier))
    (h : ∀ p ∈ l, F p.2 = 0) : F (l.map Prod.snd).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, map_add]
    rw [h a (by simp), ih (fun p hp => h p (by simp [hp])), add_zero]

theorem part1d (V : KVec K) (E : KLinEndo V) (v : V.carrier) :
    IsAlgWeightSum V E v → E.toFun (E.toFun v) = V.zero → E.toFun v = V.zero := by
  rintro ⟨terms, hterms, rfl⟩ h2
  rw [vecListSum_eq] at h2 ⊢
  set L := toLin V E with hL
  have hE : ∀ x, E.toFun x = L x := fun _ => rfl
  rw [hE, hE] at h2
  rw [hE]
  set S : List K.carrier := List.map (fun d : Int => (d : K.carrier))
    (List.filter (fun d : Int => d ≠ 0) (List.map Prod.fst terms)) with hS
  set P := (S.map fun μ => L - μ • (1 : V.carrier →ₗ[K.carrier] V.carrier)).prod
  have h1 : P (L (terms.map Prod.snd).sum) =
      (S.map fun μ => (0 : K.carrier) - μ).prod • L (terms.map Prod.snd).sum := by
    apply prodEig
    rw [h2, zero_smul]; rfl
  have h3 : P (L (terms.map Prod.snd).sum) = 0 := by
    have := listKill V (P ∘ₗ L) terms ?_
    · exact this
    intro p hp
    have hp' : L p.2 = (p.1 : K.carrier) • p.2 := hterms p hp
    simp only [LinearMap.comp_apply, hp', map_smul]
    rw [prodEig V L S p.2 _ hp']
    by_cases hd : p.1 = 0
    · simp [hd]
    · have : (S.map fun μ => (p.1 : K.carrier) - μ).prod = 0 := by
        apply List.prod_eq_zero
        simp only [List.mem_map]
        refine ⟨p.1, ?_, sub_self _⟩
        exact List.mem_map.mpr ⟨p.1, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩,
          by simp [hd]⟩, rfl⟩
      rw [this, zero_smul, smul_zero]
  rw [h3] at h1
  have hne : (S.map fun μ => (0 : K.carrier) - μ).prod ≠ 0 := by
    intro hz
    rw [List.prod_eq_zero_iff] at hz
    obtain ⟨μ, hμ, h0⟩ := List.mem_map.mp hz
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hμ
    have hd := (List.mem_filter.mp hd').2
    have : (d : K.carrier) = 0 := by linear_combination -h0
    simp at hd
    exact hd (by exact_mod_cast this)
  exact ((smul_eq_zero.mp h1.symm).resolve_left hne)

theorem part1b (K : CharZeroField) : ∃ M : FormalGmMod K,
      M.vec.carrier = FPS K ∧
      (∀ (d : Int) (v : M.vec.carrier), IsWeightVec M d v → v = M.vec.zero) := by
  let V : KVec K := mkVec (FPS K)
  let E : KLinEndo V := mkEndo (FPS K) ((2⁻¹ : K.carrier) • LinearMap.id)
  refine ⟨gmMod V E, rfl, fun d v hv => ?_⟩
  change (2⁻¹ : K.carrier) • (v : FPS K) = (d : K.carrier) • (v : FPS K) at hv
  change (v : FPS K) = 0
  have h2 : (2⁻¹ : K.carrier) - (d : K.carrier) ≠ 0 := by
    intro h
    have h' : (2 : K.carrier) * (d : K.carrier) = 1 := by
      have h20 : (2 : K.carrier) ≠ 0 := two_ne_zero
      field_simp at h
      linear_combination -h
    have : (2 * d : Int) = 1 := by exact_mod_cast h'
    omega
  have : ((2⁻¹ : K.carrier) - (d : K.carrier)) • (v : FPS K) = 0 := by rw [sub_smul, hv, sub_self]
  exact (smul_eq_zero.mp this).resolve_left h2

theorem part1c (K : CharZeroField) : ∃ (M : FormalGmMod K) (v : M.vec.carrier),
      M.euler.toFun (M.euler.toFun v) = M.vec.zero ∧
      M.euler.toFun v ≠ M.vec.zero := by
  let V : KVec K := mkVec (K.carrier × K.carrier)
  let E : KLinEndo V := mkEndo (K.carrier × K.carrier)
    (LinearMap.prod (LinearMap.snd K.carrier K.carrier K.carrier) 0)
  refine ⟨gmMod V E, ((0 : K.carrier), (1 : K.carrier)), rfl, ?_⟩
  intro h
  have := congrArg Prod.fst h
  exact one_ne_zero this

theorem part1 : Part1Obstructions := by
  refine ⟨⟨⟨ℚ, 0, 1, (· + ·), Neg.neg, (· * ·), Inv.inv, add_assoc, zero_add, add_comm,
    add_neg_cancel, mul_assoc, one_mul, mul_comm, mul_add, one_ne_zero,
    fun a ha => mul_inv_cancel₀ ha, ?_⟩⟩, part1b, part1c, fun K V E v => part1d V E v⟩
  intro n hn
  have : natCastAux (0 : ℚ) 1 (· + ·) n = (n : ℚ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [natCastAux]
      · simp [natCastAux, ih h0]
  rw [this]; exact_mod_cast hn

theorem part2aLin (V : KVec K) (L : V.carrier →ₗ[K.carrier] V.carrier) (n : Nat) :
    ∀ terms : List (Int × V.carrier), terms.length ≤ n →
    PairwiseDistinct (terms.map Prod.fst) →
    (∀ p, p ∈ terms → L p.2 = (p.1 : K.carrier) • p.2) →
    (terms.map Prod.snd).sum = 0 →
    ∀ p, p ∈ terms → p.2 = 0 := by
  induction n with
  | zero =>
    intro terms hl _ _ _ p hp
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at hp
    simp at hp
  | succ n ih =>
    intro terms hl hpd heig hsum
    match terms, hl, hpd, heig, hsum with
    | [], _, _, _, _ => intro p hp; simp at hp
    | q :: rest, hl, hpd, heig, hsum =>
    simp only [List.map_cons, PairwiseDistinct] at hpd
    obtain ⟨hd, hpd⟩ := hpd
    simp only [List.map_cons, List.sum_cons] at hsum
    have hq := heig q (by simp)
    let rest' := rest.map (fun p => (p.1, ((p.1 : K.carrier) - q.1) • p.2))
    have hmap : rest'.map Prod.fst = rest.map Prod.fst := by
      simp [rest', List.map_map, Function.comp_def]
    have heig' : ∀ p ∈ rest', L p.2 = (p.1 : K.carrier) • p.2 := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      simp only [map_smul]
      rw [heig r (by simp [hr]), smul_comm]
    have hsum' : (rest'.map Prod.snd).sum = 0 := by
      have h1 : (L - (q.1 : K.carrier) • (1 : V.carrier →ₗ[K.carrier] V.carrier))
          (rest.map Prod.snd).sum = (rest'.map Prod.snd).sum := by
        rw [map_list_sum]
        simp only [rest', List.map_map]
        congr 1
        apply List.map_congr_left
        intro r hr
        simp only [Function.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply]
        rw [heig r (by simp [hr]), sub_smul]
      rw [← h1]
      have : (rest.map Prod.snd).sum = -q.2 := eq_neg_of_add_eq_zero_right hsum
      rw [this]
      simp [hq]
    have hall : ∀ p ∈ rest, p.2 = 0 := by
      intro p hp
      have hl' : rest'.length ≤ n := by
        simp only [rest', List.length_map]
        simp at hl; omega
      have h0 := ih rest' hl' (by rw [hmap]; exact hpd) heig' hsum'
        (p.1, ((p.1 : K.carrier) - q.1) • p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hne : (p.1 : K.carrier) - q.1 ≠ 0 := by
        intro h
        have : (p.1 : K.carrier) = q.1 := by linear_combination h
        have : p.1 = q.1 := by exact_mod_cast this
        exact hd p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) this.symm
      exact (smul_eq_zero.mp h0).resolve_left hne
    have hrest0 : (rest.map Prod.snd).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hall p hp
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hrest0, add_zero] at hsum; exact hsum
    · exact hall p hp

theorem part2a (V : KVec K) (E : KLinEndo V) (terms : List (Int × V.carrier)) :
    PairwiseDistinct (terms.map Prod.fst) →
    (∀ p, p ∈ terms → E.toFun p.2 = intSmul V p.1 p.2) →
    vecListSum V (terms.map Prod.snd) = V.zero →
    ∀ p, p ∈ terms → p.2 = V.zero := by
  rw [vecListSum_eq]
  exact part2aLin V (toLin V E) terms.length terms le_rfl

variable {A : NGradedAlg K}

theorem castSmul (M : GmModule A) {t t' : Nat} (h : t = t') (c : K.carrier) (x : (M.deg t).carrier) :
    Eq.ndrec (motive := fun t => (M.deg t).carrier) (c • x) h
      = c • Eq.ndrec (motive := fun t => (M.deg t).carrier) x h := by
  subst h; rfl

theorem castZero (M : GmModule A) {t t' : Nat} (h : t = t') :
    Eq.ndrec (motive := fun t => (M.deg t).carrier) (0 : (M.deg t).carrier) h = 0 := by
  subst h; rfl

theorem castAdd (M : GmModule A) {t t' : Nat} (h : t = t') (x y : (M.deg t).carrier) :
    Eq.ndrec (motive := fun t => (M.deg t).carrier) (x + y) h
      = Eq.ndrec (motive := fun t => (M.deg t).carrier) x h
        + Eq.ndrec (motive := fun t => (M.deg t).carrier) y h := by
  subst h; rfl

theorem actSmulL (M : GmModule A) {n d : Nat} (c : K.carrier) (a : (A.deg n).carrier)
    (m : (M.deg d).carrier) : M.act (c • a) m = c • M.act a m := M.act_smul_left c a m

theorem actSmulR (M : GmModule A) {n d : Nat} (c : K.carrier) (a : (A.deg n).carrier)
    (m : (M.deg d).carrier) : M.act a (c • m) = c • M.act a m := M.act_smul_right c a m

theorem actZeroL (M : GmModule A) {n d : Nat} (m : (M.deg d).carrier) :
    M.act (0 : (A.deg n).carrier) m = 0 := by
  have := actSmulL M (0 : K.carrier) (0 : (A.deg n).carrier) m
  rw [zero_smul, zero_smul] at this; exact this

theorem actZeroR (M : GmModule A) {n d : Nat} (a : (A.deg n).carrier) :
    M.act a (0 : (M.deg d).carrier) = 0 := by
  have := actSmulR M (0 : K.carrier) a (0 : (M.deg d).carrier)
  rw [zero_smul, zero_smul] at this; exact this

theorem hatAct_eq (M : GmModule A) (a : HatAlg A) (m : HatMod M) (k : Nat) :
    hatAct M a m k = ∑ p ∈ Finset.range (k + 1),
      (if h : p ≤ k then
        Eq.ndrec (motive := fun t => (M.deg t).carrier)
          (M.act (a p) (m (k - p))) (Nat.sub_add_cancel h)
      else (0 : (M.deg k).carrier)) := by
  rw [hatAct, vecSum_eq]; rfl

theorem hatEuler_eq (M : GmModule A) (m : HatMod M) (k : Nat) :
    hatEuler M m k = (k : K.carrier) • m k := by
  show ((k : Int) : K.carrier) • m k = _
  rw [Int.cast_natCast]

theorem algEuler_eq (a : HatAlg A) (k : Nat) :
    algEuler A a k = (k : K.carrier) • a k := by
  show ((k : Int) : K.carrier) • a k = _
  rw [Int.cast_natCast]

theorem part2b (M : GmModule A) (a : HatAlg A) (m : HatMod M) :
    hatEuler M (hatAct M a m) =
      hatAdd M (hatAct M (algEuler A a) m) (hatAct M a (hatEuler M m)) := by
  funext k
  show _ = hatAct M (algEuler A a) m k + hatAct M a (hatEuler M m) k
  rw [hatEuler_eq, hatAct_eq, hatAct_eq, hatAct_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [dif_pos hpk, dif_pos hpk, dif_pos hpk, algEuler_eq, hatEuler_eq, actSmulL, actSmulR,
    castSmul, castSmul, ← add_smul]
  congr 1
  rw [Nat.cast_sub hpk]; ring

theorem part2c (M : GmModule A) (d : Nat) (m : HatMod M) :
    hatEuler M m = hatSmul M (kIntCast K (d : Int)) m ↔
      ∀ k : Nat, k ≠ d → m k = (M.deg k).zero := by
  constructor
  · intro h k hk
    have h1 := congrFun h k
    rw [hatEuler_eq] at h1
    change (k : K.carrier) • m k = ((d : Int) : K.carrier) • m k at h1
    rw [Int.cast_natCast] at h1
    have h2 : ((k : K.carrier) - d) • m k = 0 := by rw [sub_smul, h1, sub_self]
    have hne : (k : K.carrier) - d ≠ 0 := by
      intro h3
      have : (k : K.carrier) = d := by linear_combination h3
      exact hk (by exact_mod_cast this)
    exact (smul_eq_zero.mp h2).resolve_left hne
  · intro h
    funext k
    rw [hatEuler_eq]
    change _ = ((d : Int) : K.carrier) • m k
    rw [Int.cast_natCast]
    by_cases hk : k = d
    · subst hk; rfl
    · have : m k = 0 := h k hk
      rw [this, smul_zero, smul_zero]

def gLin {M N : GmModule A} (f : GmHom M N) (d : Nat) :
    (M.deg d).carrier →ₗ[K.carrier] (N.deg d).carrier where
  toFun := f.toFun d
  map_add' := f.map_add d
  map_smul' := f.map_smul d

theorem castHom {M N : GmModule A} (f : GmHom M N) {t t' : Nat} (h : t = t') (x : (M.deg t).carrier) :
    f.toFun t' (Eq.ndrec (motive := fun t => (M.deg t).carrier) x h)
      = Eq.ndrec (motive := fun t => (N.deg t).carrier) (f.toFun t x) h := by
  subst h; rfl

theorem part2d (M N : GmModule A) (f : GmHom M N) :
    ∃ Φ : FormalHom M N, ∀ m d, Φ.toFun m d = jStarMap f m d := by
  refine ⟨⟨jStarMap f, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro m₁ m₂; funext d; exact f.map_add d _ _
  · intro c m; funext d; exact f.map_smul d _ _
  · intro a m; funext k
    show f.toFun k (hatAct M a m k) = hatAct N a (jStarMap f m) k
    rw [hatAct_eq, hatAct_eq]
    have := map_sum (gLin f k) (fun p => (if h : p ≤ k then
        Eq.ndrec (motive := fun t => (M.deg t).carrier)
          (M.act (a p) (m (k - p))) (Nat.sub_add_cancel h)
      else (0 : (M.deg k).carrier))) (Finset.range (k + 1))
    refine this.trans ?_
    apply Finset.sum_congr rfl
    intro p hp
    have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [dif_pos hpk, dif_pos hpk]
    show f.toFun k _ = _
    rw [castHom, f.map_act]
    rfl
  · intro m; funext d
    show f.toFun d (intSmul (M.deg d) (d : Int) (m d)) = intSmul (N.deg d) (d : Int) (f.toFun d (m d))
    exact f.map_smul d _ _
  · intro k m₁ m₂ h
    show f.toFun k (m₁ k) = f.toFun k (m₂ k)
    rw [h k le_rfl]

theorem part2e (M N : GmModule A) (f g : GmHom M N) :
    (∀ m d, jStarMap f m d = jStarMap g m d) →
    ∀ d v, f.toFun d v = g.toFun d v := by
  intro h d v
  have := h (Pi.single d v) d
  simp only [jStarMap, Pi.single_eq_same] at this
  exact this

def phiLin {M N : GmModule A} (Φ : FormalHom M N) : HatMod M →ₗ[K.carrier] HatMod N where
  toFun := Φ.toFun
  map_add' := Φ.map_add
  map_smul' := Φ.map_smul

theorem phiEuler {M N : GmModule A} (Φ : FormalHom M N) (m : HatMod M) (k : Nat) :
    Φ.toFun (fun j : Nat => (j : K.carrier) • m j) k = (k : K.carrier) • Φ.toFun m k := by
  have h := congrFun (Φ.map_euler m) k
  rw [hatEuler_eq] at h
  rw [← h]
  congr 1

theorem phiVanish {M N : GmModule A} (Φ : FormalHom M N) (n : HatMod M) (k : Nat)
    (hn : n k = 0) : Φ.toFun n k = 0 := by
  classical
  let n'' : HatMod M := fun j => if j = k then 0 else (((j : K.carrier) - k)⁻¹) • n j
  have hrep : n = (fun j : Nat => (j : K.carrier) • n'' j) - (k : K.carrier) • n'' := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, n'']
    by_cases hj : j = k
    · subst hj; simp [hn]
    · rw [if_neg hj, ← sub_smul, smul_smul, mul_inv_cancel₀, one_smul]
      intro h
      have : (j : K.carrier) = k := by linear_combination h
      exact hj (by exact_mod_cast this)
  have : Φ.toFun n = phiLin Φ n := rfl
  rw [this, hrep, map_sub, map_smul]
  show Φ.toFun (fun j : Nat => (j : K.carrier) • n'' j) k - (k : K.carrier) • Φ.toFun n'' k = 0
  rw [phiEuler, sub_self]

theorem phiLocal {M N : GmModule A} (Φ : FormalHom M N) (m m' : HatMod M) (k : Nat)
    (h : m k = m' k) : Φ.toFun m k = Φ.toFun m' k := by
  have h1 := phiVanish Φ (m - m') k (by simp [h])
  have : Φ.toFun (m - m') = phiLin Φ (m - m') := rfl
  rw [this, map_sub] at h1
  exact sub_eq_zero.mp h1

theorem hatActSingle (N : GmModule A) {n d : Nat} (a : (A.deg n).carrier) (y : HatMod N) :
    hatAct N (Pi.single n a) y (d + n) = N.act a (y d) := by
  rw [hatAct_eq, Finset.sum_eq_single n]
  · rw [dif_pos (Nat.le_add_left n d)]
    have key : ∀ (j : Nat) (hj : j = d) (h : j + n = d + n),
        Eq.ndrec (motive := fun t => (N.deg t).carrier)
          (N.act (Pi.single (M := fun p => (A.deg p).carrier) n a n) (y j)) h = N.act a (y d) := by
      intro j hj h; subst hj; simp
    exact key _ (Nat.add_sub_cancel d n) _
  · intro p _ hpn
    split_ifs with h
    · rw [Pi.single_eq_of_ne hpn, actZeroL, castZero]
    · rfl
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

theorem part2f (M N : GmModule A) (Φ : FormalHom M N) :
    ∃ f : GmHom M N, ∀ m d, Φ.toFun m d = jStarMap f m d := by
  let g : ∀ d : Nat, (M.deg d).carrier → (N.deg d).carrier :=
    fun d x => Φ.toFun (Pi.single d x) d
  have hg : ∀ m d, Φ.toFun m d = g d (m d) := fun m d =>
    phiLocal Φ m _ d (by simp)
  refine ⟨⟨g, ?_, ?_, ?_⟩, hg⟩
  · intro d u v
    have := hg (Pi.single d u + Pi.single d v) d
    rw [show (Pi.single d u + Pi.single d v : HatMod M) d = u + v by simp] at this
    show g d (u + v) = g d u + g d v
    rw [← this]
    show phiLin Φ _ d = _
    rw [map_add]
    rfl
  · intro d c u
    have := hg (c • Pi.single d u) d
    rw [show (c • Pi.single d u : HatMod M) d = c • u by simp] at this
    show g d (c • u) = c • g d u
    rw [← this]
    show phiLin Φ _ d = _
    rw [map_smul]
    rfl
  · intro n d a x
    have h1 := hg (hatAct M (Pi.single n a) (Pi.single d x)) (d + n)
    rw [hatActSingle] at h1
    simp only [Pi.single_eq_same] at h1
    rw [← h1, Φ.map_act, hatActSingle]

theorem part2 : Part2ContractingEquivalence :=
  ⟨fun _ V E terms => part2a V E terms, fun _ _ M a m => part2b M a m,
   fun _ _ M d m => part2c M d m, fun _ _ M N f => part2d M N f,
   fun _ _ M N f g => part2e M N f g, fun _ _ M N Φ => part2f M N Φ⟩

theorem part3a (M : GmModule A) (r : Nat) (m : HatMod M) :
    InIdealPowerMod M r m → ∀ d : Nat, d < r → m d = (M.deg d).zero := by
  intro h
  induction h with
  | base m => intro d hd; omega
  | zero r => intro d _; rfl
  | add h1 h2 ih1 ih2 =>
    intro d hd
    show (M.deg d).add _ _ = _
    rw [ih1 d hd, ih2 d hd]
    exact (M.deg d).zero_add _
  | @step r a m ha0 hm ih =>
    intro d hd
    show hatAct M a m d = 0
    rw [hatAct_eq]
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hpd
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · have : a 0 = 0 := ha0
        rw [this, actZeroL]
      · have : m (d - p) = 0 := ih (d - p) (by omega)
        rw [this, actZeroR]; exact castZero M _
    · rfl

def mono (K : CharZeroField) (p q : Nat) (c : K.carrier) : BiFPS K :=
  fun i j => if i = p ∧ j = q then c else 0

theorem biMul_eq (f g : BiFPS K) (i j : Nat) :
    biMul K f g i j = ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      f a b * g (i - a) (j - b) := by
  rw [biMul, kSum_eq]
  apply Finset.sum_congr rfl
  intro a _
  rw [kSum_eq]; rfl

theorem reflectSum (n : Nat) (F : Nat → Nat → K.carrier) :
    ∑ a ∈ Finset.range (n + 1), F a (n - a) = ∑ a ∈ Finset.range (n + 1), F (n - a) a := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro a ha
  have : a < n + 1 := Finset.mem_range.mp ha
  congr 1 <;> omega

theorem biMul_comm (f g : BiFPS K) (i j : Nat) : biMul K f g i j = biMul K g f i j := by
  rw [biMul_eq, biMul_eq]
  rw [reflectSum i (fun a a' => ∑ b ∈ Finset.range (j + 1), f a b * g a' (j - b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [reflectSum j (fun b b' => f (i - a) b * g a b')]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem monoMul (p q : Nat) (c : K.carrier) (g : BiFPS K) (i j : Nat) :
    biMul K (mono K p q c) g i j = if p ≤ i ∧ q ≤ j then c * g (i - p) (j - q) else 0 := by
  rw [biMul_eq]
  simp only [mono, ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem biMul_add_left (f₁ f₂ g : BiFPS K) (i j : Nat) :
    biMul K (biAdd K f₁ f₂) g i j = biMul K f₁ g i j + biMul K f₂ g i j := by
  rw [biMul_eq, biMul_eq, biMul_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  show (f₁ a b + f₂ a b) * _ = _
  ring

theorem part3b (f g : BiFPS K) :
    hypEuler K (biMul K f g) = biAdd K (biMul K (hypEuler K f) g) (biMul K f (hypEuler K g)) := by
  funext i j
  show ((((i : Int) - (j : Int)) : Int) : K.carrier) * biMul K f g i j =
    biMul K (hypEuler K f) g i j + biMul K f (hypEuler K g) i j
  rw [biMul_eq, biMul_eq, biMul_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  show _ = ((((a : Int) - (b : Int)) : Int) : K.carrier) * f a b * g (i - a) (j - b) +
    f a b * ((((((i - a : Nat) : Int) - ((j - b : Nat) : Int)) : Int) : K.carrier) * g (i - a) (j - b))
  push_cast [Nat.cast_sub ha', Nat.cast_sub hb']
  ring

theorem part3c (m : Nat) :
    ∃ u : BiFPS K,
      IsBiPoly K u ∧
      u m m ≠ K.zero ∧
      (∀ i j, hypEuler K u i j = K.zero) ∧
      (∀ i j, i + j < 2 * m → u i j = K.zero) := by
  refine ⟨mono K m m 1, ⟨m + 1, ?_⟩, ?_, ?_, ?_⟩
  · intro i j h
    show (if i = m ∧ j = m then (1 : K.carrier) else 0) = 0
    rw [if_neg (by omega)]
  · show (if m = m ∧ m = m then (1 : K.carrier) else 0) ≠ 0
    rw [if_pos ⟨rfl, rfl⟩]; exact one_ne_zero
  · intro i j
    show ((((i : Int) - (j : Int)) : Int) : K.carrier) * (if i = m ∧ j = m then (1 : K.carrier) else 0) = 0
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp
  · intro i j h
    show (if i = m ∧ j = m then (1 : K.carrier) else 0) = 0
    rw [if_neg (by omega)]

theorem part3d (K : CharZeroField) :
    ∃ (s invS : BiFPS K),
      (∀ i j, hypEuler K s i j = K.zero) ∧
      (∀ i j, hypEuler K invS i j = K.zero) ∧
      (∀ i j, biMul K invS s i j = biOne K i j) ∧
      (∀ i j, biMul K s invS i j = biOne K i j) ∧
      ¬ IsBiPoly K s := by
  let s : BiFPS K := fun i j => if i = j then 1 else 0
  have key : ∀ i j, biMul K (biAdd K (mono K 0 0 1) (mono K 1 1 (-1))) s i j = biOne K i j := by
    intro i j
    rw [biMul_add_left, monoMul, monoMul]
    show _ = if i = 0 ∧ j = 0 then (1 : K.carrier) else 0
    simp only [s]
    rcases i with _ | i <;> rcases j with _ | j <;> simp
    split_ifs <;> simp_all
  refine ⟨s, biAdd K (mono K 0 0 1) (mono K 1 1 (-1)), ?_, ?_, key, ?_, ?_⟩
  · intro i j
    show ((((i : Int) - (j : Int)) : Int) : K.carrier) * (if i = j then (1 : K.carrier) else 0) = 0
    split_ifs with h
    · subst h; simp
    · simp
  · intro i j
    show ((((i : Int) - (j : Int)) : Int) : K.carrier) *
      ((if i = 0 ∧ j = 0 then (1 : K.carrier) else 0) + (if i = 1 ∧ j = 1 then (-1 : K.carrier) else 0)) = 0
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega)]; simp
  · intro i j
    rw [biMul_comm]; exact key i j
  · rintro ⟨N, hN⟩
    have := hN N N (Or.inl le_rfl)
    simp only [s, if_pos rfl] at this
    exact one_ne_zero this

theorem part3 : Part3DiscretenessAndHyperbolicFailure :=
  ⟨fun _ _ M r m => part3a M r m, fun _ f g => part3b f g, fun _ m => part3c m, part3d⟩

end OMA.X262W2

theorem OMA.solution : type_of% @OMA.S_mo_14805.main :=
  ⟨OMA.X262W2.part1, OMA.X262W2.part2, OMA.X262W2.part3⟩

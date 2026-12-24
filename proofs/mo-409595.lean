import OMAStatements.S_mo_409595

namespace OMA.P_mo_409595

open OMA.S_mo_409595

/-!
## Section 1: Field / Char-0 Toolkit, Linear Algebra, and Classical U(sl_2) Theory
-/

private local instance {k : Type} [Field k] : Std.Associative (α := k) (· + ·) := ⟨add_assoc⟩
private local instance {k : Type} [Field k] : Std.Commutative (α := k) (· + ·) := ⟨add_comm⟩
private local instance {k : Type} [Field k] : Std.Associative (α := k) (· * ·) := ⟨mul_assoc⟩
private local instance {k : Type} [Field k] : Std.Commutative (α := k) (· * ·) := ⟨mul_comm⟩

section FieldToolkit

variable {k : Type} [Field k]

private lemma neg_neg' (a : k) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

private lemma neg_add' (a b : k) : -(a + b) = -a + -b := by
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by
          have h : (a + b) + (-a + -b) = 0 := by
            calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
              _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
              _ = 0 := add_zero 0
          rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

private lemma sub_eq_zero' {a b : k} (h : a - b = 0) : a = b := by
  calc a = (a - b) + b := (sub_add_cancel a b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private lemma inv_mul_cancel₀' {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel₀ ha

private lemma mul_eq_zero' {a b : k} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = 1 * b := (one_mul b).symm
      _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀' ha]
      _ = a⁻¹ * (a * b) := mul_assoc _ _ _
      _ = a⁻¹ * 0 := by rw [h]
      _ = 0 := mul_zero _

private lemma mul_ne_zero' {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero' h with h1 | h2
  · exact ha h1
  · exact hb h2

private lemma neg_ne_zero' {a : k} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  exact ha ((neg_neg' a).symm.trans ((congrArg Neg.neg h).trans neg_zero))

private lemma two_ne_zero (hchar : IsCharZeroField k) : (1 + 1 : k) ≠ 0 := by
  have h := hchar 1
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma natCast_succ (n : Nat) : ((n + 1 : Nat) : k) = (n : k) + 1 := by
  simp only [Nat.cast_add, Nat.cast_one]

private lemma natCast_add' (m n : Nat) : ((m + n : Nat) : k) = (m : k) + (n : k) :=
  Nat.cast_add m n

private lemma sub_zero' (a : k) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma natCast_mul' (m n : Nat) : ((m * n : Nat) : k) = (m : k) * (n : k) := by
  induction n with
  | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add', ih, natCast_succ, mul_add, mul_one]

private lemma natCast_sub' {m n : Nat} (h : n ≤ m) :
    ((m - n : Nat) : k) = (m : k) - (n : k) := by
  have hm : (m - n) + n = m := Nat.sub_add_cancel h
  have hc : (((m - n : Nat) : k) + (n : k)) = (m : k) := by
    rw [← natCast_add', hm]
  calc ((m - n : Nat) : k) = (((m - n : Nat) : k) + (n : k)) - (n : k) := by
        rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    _ = (m : k) - (n : k) := by rw [hc]

private lemma natCast_ne_zero (hchar : IsCharZeroField k) {n : Nat} (hn : 0 < n) :
    ((n : Nat) : k) ≠ 0 := by
  cases n with
  | zero => omega
  | succ m => exact hchar m

private lemma natCast_inj (hchar : IsCharZeroField k) {m n : Nat}
    (h : ((m : Nat) : k) = ((n : Nat) : k)) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exfalso
    have hd : ((n - m : Nat) : k) = 0 := by
      rw [natCast_sub' (Nat.le_of_lt hlt), h, sub_self]
    exact natCast_ne_zero hchar (by omega : 0 < n - m) hd
  · exact heq
  · exfalso
    have hd : ((m - n : Nat) : k) = 0 := by
      rw [natCast_sub' (Nat.le_of_lt hgt), h, sub_self]
    exact natCast_ne_zero hchar (by omega : 0 < m - n) hd

private lemma altSign_sq (a : Nat) : (altSign (k := k) a) * (altSign (k := k) a) = 1 := by
  dsimp only [altSign]
  by_cases h : a % 2 = 0
  · rw [if_pos h, one_mul]
  · rw [if_neg h, neg_mul_neg, one_mul]

private lemma altSign_succ (a : Nat) : (altSign (k := k) (a + 1)) = -(altSign (k := k) a) := by
  dsimp only [altSign]
  by_cases h : a % 2 = 0
  · have h1 : (a + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (a + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, neg_neg']

private lemma one_ne_zero' : (1 : k) ≠ 0 := by
  intro h
  rcases exists_pair_ne k with ⟨x, y, hxy⟩
  apply hxy
  calc x = 1 * x := (one_mul x).symm
    _ = 0 * x := by rw [h]
    _ = 0 := zero_mul x
    _ = 0 * y := (zero_mul y).symm
    _ = 1 * y := by rw [h]
    _ = y := one_mul y

private lemma altSign_ne_zero (a : Nat) : (altSign (k := k) a) ≠ 0 := by
  intro h
  have h1 : (altSign (k := k) a) * (altSign (k := k) a) = 0 := by rw [h, zero_mul]
  rw [altSign_sq] at h1
  exact one_ne_zero' h1

private lemma altSign_eq_iff (hchar : IsCharZeroField k) (a b : Nat) :
    (altSign (k := k) a = altSign b) ↔ a % 2 = b % 2 := by
  constructor
  · intro h
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · omega
    · exfalso; dsimp only [altSign] at h; rw [if_pos ha, if_neg hb] at h
      have h2 : (1 + 1 : k) = 0 := by
        calc (1 + 1 : k) = 1 + -1 := congrArg ((1 : k) + ·) h
          _ = 0 := add_neg_cancel 1
      exact two_ne_zero hchar h2
    · exfalso; dsimp only [altSign] at h; rw [if_neg ha, if_pos hb] at h
      have h2 : (1 + 1 : k) = 0 := by
        calc (1 + 1 : k) = 1 + -1 := congrArg ((1 : k) + ·) h.symm
          _ = 0 := add_neg_cancel 1
      exact two_ne_zero hchar h2
    · omega
  · intro h
    dsimp only [altSign]
    by_cases ha : a % 2 = 0
    · have hb : b % 2 = 0 := by omega
      rw [if_pos ha, if_pos hb]
    · have hb : b % 2 ≠ 0 := by omega
      rw [if_neg ha, if_neg hb]

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private lemma natFact_pos : ∀ n, 0 < natFact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

private lemma natFact_cast_ne_zero (hchar : IsCharZeroField k) (n : Nat) :
    ((natFact n : Nat) : k) ≠ 0 :=
  natCast_ne_zero hchar (natFact_pos n)

private lemma ζ_ne_zero {ζ : k} (hζ : ζ * ζ = -1) : ζ ≠ 0 := by
  intro h; rw [h, zero_mul] at hζ
  have h1 : (1 : k) = 0 := by
    calc (1 : k) = -(-1 : k) := (neg_neg' 1).symm
      _ = -(0 : k) := by rw [← hζ]
      _ = 0 := neg_zero
  exact one_ne_zero' h1

private lemma ζ_ne_neg (hchar : IsCharZeroField k) {ζ : k} (hζ : ζ * ζ = -1) :
    ζ ≠ -ζ := by
  intro h
  have h2 : (1 + 1 : k) * ζ = 0 := by
    rw [add_mul, one_mul]
    calc ζ + ζ = ζ + -ζ := congrArg (ζ + ·) h
      _ = 0 := add_neg_cancel _
  rcases mul_eq_zero' h2 with h20 | hζ0
  · exact two_ne_zero hchar h20
  · exact ζ_ne_zero hζ hζ0

end FieldToolkit

section VecToolkit

variable {k : Type} [Field k]

private def vBasis {n : Nat} (i : Fin n) : Fin n → k :=
  fun j => if j = i then 1 else 0

private def finSum : ∀ {n : Nat}, (Fin n → k) → k
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩

private def vFinSum {m : Nat} : ∀ {n : Nat}, (Fin n → Fin m → k) → Fin m → k
  | 0, _ => fun _ => 0
  | n + 1, f => vAdd (vFinSum (fun i : Fin n => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩)

private lemma vAdd_assoc {n : Nat} (u v w : Fin n → k) :
    vAdd (vAdd u v) w = vAdd u (vAdd v w) := by
  funext i; exact add_assoc (u i) (v i) (w i)

private lemma vAdd_zero {n : Nat} (v : Fin n → k) : vAdd v (fun _ => 0) = v := by
  funext i; exact add_zero (v i)

private lemma zero_vAdd {n : Nat} (v : Fin n → k) : vAdd (fun _ => 0) v = v := by
  funext i; exact zero_add (v i)

private lemma vSmul_zero {n : Nat} (c : k) : vSmul c (fun _ : Fin n => (0 : k)) = fun _ => 0 := by
  funext i; exact mul_zero c

private lemma zero_vSmul {n : Nat} (v : Fin n → k) : vSmul (0 : k) v = fun _ => 0 := by
  funext i; exact zero_mul (v i)

private lemma one_vSmul {n : Nat} (v : Fin n → k) : vSmul (1 : k) v = v := by
  funext i; exact one_mul (v i)

private lemma vSmul_smul {n : Nat} (a b : k) (v : Fin n → k) :
    vSmul a (vSmul b v) = vSmul (a * b) v := by
  funext i; exact (mul_assoc a b (v i)).symm

private lemma vSmul_add {n : Nat} (c : k) (u v : Fin n → k) :
    vSmul c (vAdd u v) = vAdd (vSmul c u) (vSmul c v) := by
  funext i; exact mul_add c (u i) (v i)

private lemma vAdd_smul {n : Nat} (a b : k) (v : Fin n → k) :
    vSmul (a + b) v = vAdd (vSmul a v) (vSmul b v) := by
  funext i; exact add_mul a b (v i)

private lemma vSub_eq_vAdd_neg {n : Nat} (u v : Fin n → k) :
    vSub u v = vAdd u (vSmul (-1) v) := by
  funext i; dsimp only [vSub, vAdd, vSmul]; rw [sub_eq_add_neg, neg_mul, one_mul]

private lemma vSub_self {n : Nat} (v : Fin n → k) : vSub v v = fun _ => 0 := by
  funext i; exact sub_self (v i)

private lemma vSub_eq_zero {n : Nat} {u v : Fin n → k} (h : vSub u v = fun _ => 0) : u = v := by
  funext i; exact sub_eq_zero' (congrFun h i)

private lemma lin_zero {m n : Nat} {f : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f) :
    f (fun _ => 0) = fun _ => 0 := by
  have h := hf.2 0 (fun _ => 0)
  rw [zero_vSmul, zero_vSmul] at h
  exact h

private lemma lin_sub {m n : Nat} {f : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f)
    (u v : Fin m → k) : f (vSub u v) = vSub (f u) (f v) := by
  rw [vSub_eq_vAdd_neg, hf.1, hf.2, ← vSub_eq_vAdd_neg]

private lemma lin_vFinSum {m n r : Nat} {f : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f) :
    ∀ (g : Fin r → Fin m → k), f (vFinSum g) = vFinSum (fun i => f (g i)) := by
  induction r with
  | zero => intro _; exact lin_zero hf
  | succ r ih =>
    intro g
    dsimp only [vFinSum]
    rw [hf.1, ih]

private lemma vFinSum_apply {m r : Nat} (g : Fin r → Fin m → k) (p : Fin m) :
    vFinSum g p = finSum (fun i => g i p) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [vFinSum, finSum, vAdd]
    rw [ih]

private lemma finSum_single {n : Nat} (j : Fin n) (c : k) :
    finSum (fun i : Fin n => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    dsimp only [finSum]
    by_cases hj : j.val < n
    · have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_neg hne, add_zero]
      have hconv : (fun i : Fin n => if (⟨i.val, by omega⟩ : Fin (n + 1)) = j then c else 0) =
          (fun i : Fin n => if i = ⟨j.val, hj⟩ then c else 0) := by
        funext i
        by_cases h : i.val = j.val
        · rw [if_pos (Fin.ext h), if_pos (Fin.ext h)]
        · rw [if_neg (fun he => h (congrArg Fin.val he)),
              if_neg (fun he => h (congrArg Fin.val he))]
      rw [hconv]
      exact ih ⟨j.val, hj⟩
    · have hjeq : (⟨n, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
      rw [if_pos hjeq]
      have hzero : ∀ (m : Nat) (f : Fin m → k), (∀ i, f i = 0) → finSum f = 0 := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro f hf
          dsimp only [finSum]
          rw [ihm _ (fun i => hf _), hf _, add_zero]
      rw [hzero n _ (fun i => by
        rw [if_neg (fun he => by have := congrArg Fin.val he; dsimp only at this; omega)])]
      exact zero_add c

private lemma vec_eq_vFinSum_basis {n : Nat} (v : Fin n → k) :
    v = vFinSum (fun i : Fin n => vSmul (v i) (vBasis i)) := by
  funext p
  rw [vFinSum_apply]
  have hrew : (fun i : Fin n => vSmul (v i) (vBasis i) p) =
      (fun i : Fin n => if i = p then v p else 0) := by
    funext i
    dsimp only [vSmul, vBasis]
    by_cases h : i = p
    · subst h; rw [if_pos rfl, if_pos rfl, mul_one]
    · have h' : p ≠ i := fun he => h he.symm
      rw [if_neg h', if_neg h, mul_zero]
  rw [hrew, finSum_single]

private lemma lin_ext_basis {m n : Nat} {f g : (Fin m → k) → (Fin n → k)}
    (hf : IsKLinear f) (hg : IsKLinear g)
    (hb : ∀ i : Fin m, f (vBasis i) = g (vBasis i)) : ∀ v, f v = g v := by
  intro v
  rw [vec_eq_vFinSum_basis v, lin_vFinSum hf, lin_vFinSum hg]
  congr 1; funext i
  rw [hf.2, hg.2, hb i]

private lemma lin_vBasis_comb {m n : Nat} (g : Fin m → Fin n → k) :
    IsKLinear (fun v : Fin m → k => vFinSum (fun i => vSmul (v i) (g i))) := by
  constructor
  · intro u v
    have hadd : ∀ {r : Nat} (a b : Fin r → Fin n → k),
        vFinSum (fun i => vAdd (a i) (b i)) = vAdd (vFinSum a) (vFinSum b) := by
      intro r
      induction r with
      | zero => intro _ _; funext _; dsimp only [vFinSum, vAdd]; exact (add_zero 0).symm
      | succ r ihr =>
        intro a b
        dsimp only [vFinSum]
        rw [ihr]
        funext p; dsimp only [vAdd]; ac_rfl
    dsimp only; rw [← hadd (r := m)]
    have harg : (fun i : Fin m => vSmul (vAdd u v i) (g i)) = (fun i : Fin m => vAdd (vSmul (u i) (g i)) (vSmul (v i) (g i))) :=
      funext fun i => vAdd_smul (u i) (v i) (g i)
    rw [harg]
  · intro c v
    have hsm : ∀ {r : Nat} (a : Fin r → Fin n → k),
        vFinSum (fun i => vSmul c (a i)) = vSmul c (vFinSum a) := by
      intro r
      induction r with
      | zero => intro _; exact (vSmul_zero c).symm
      | succ r ihr =>
        intro a
        dsimp only [vFinSum]
        rw [ihr, vSmul_add]
    dsimp only; rw [← hsm (r := m)]
    have harg : (fun i : Fin m => vSmul (vSmul c v i) (g i)) = (fun i : Fin m => vSmul c (vSmul (v i) (g i))) :=
      funext fun i => (vSmul_smul c (v i) (g i)).symm
    rw [harg]

private lemma lin_vBasis_comb_basis {m n : Nat} (g : Fin m → Fin n → k) (j : Fin m) :
    vFinSum (fun i : Fin m => vSmul (vBasis j i) (g i)) = g j := by
  funext p
  rw [vFinSum_apply]
  have hrew : (fun i : Fin m => vSmul (vBasis j i) (g i) p) =
      (fun i : Fin m => if i = j then g j p else 0) := by
    funext i
    dsimp only [vSmul, vBasis]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [hrew, finSum_single]

private lemma comp_lin {l m n : Nat} {f : (Fin l → k) → (Fin m → k)}
    {g : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f) (hg : IsKLinear g) :
    IsKLinear (fun v => g (f v)) :=
  ⟨fun u v => by dsimp only; rw [hf.1, hg.1], fun c v => by dsimp only; rw [hf.2, hg.2]⟩

private lemma add_lin {m n : Nat} {f g : (Fin m → k) → (Fin n → k)}
    (hf : IsKLinear f) (hg : IsKLinear g) :
    IsKLinear (fun v => vAdd (f v) (g v)) :=
  ⟨fun u v => by dsimp only; rw [hf.1, hg.1]; funext p; dsimp only [vAdd]; ac_rfl,
   fun c v => by dsimp only; rw [hf.2, hg.2]; exact (vSmul_add c (f v) (g v)).symm⟩

private lemma smul_lin {m n : Nat} (a : k) {f : (Fin m → k) → (Fin n → k)}
    (hf : IsKLinear f) : IsKLinear (fun v => vSmul a (f v)) :=
  ⟨fun u v => by dsimp only; rw [hf.1, vSmul_add],
   fun c v => by dsimp only; rw [hf.2, vSmul_smul, vSmul_smul, mul_comm a c]⟩

private lemma id_lin {n : Nat} : IsKLinear (fun v : Fin n → k => v) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end VecToolkit

/-!
## Classical U(sl_2) Irreducible Representation V(a) and Semisimplicity of Extensions
-/

section ClassicalSl2

variable {k : Type} [Field k]

private lemma sl2IrrepE_lin (a : Nat) : IsKLinear (sl2IrrepE k a) := by
  constructor
  · intro u v; funext i; dsimp only [sl2IrrepE, vAdd]
    by_cases h : i.val + 1 < a + 1
    · simp only [dif_pos h, mul_add]
    · simp only [dif_neg h, add_zero]
  · intro c v; funext i; dsimp only [sl2IrrepE, vSmul]
    by_cases h : i.val + 1 < a + 1
    · simp only [dif_pos h]; ac_rfl
    · simp only [dif_neg h, mul_zero]

private lemma sl2IrrepF_lin (a : Nat) : IsKLinear (sl2IrrepF k a) := by
  constructor
  · intro u v; funext i; dsimp only [sl2IrrepF, vAdd]
    by_cases h : 0 < i.val
    · simp only [dif_pos h, mul_add]
    · simp only [dif_neg h, add_zero]
  · intro c v; funext i; dsimp only [sl2IrrepF, vSmul]
    by_cases h : 0 < i.val
    · simp only [dif_pos h]; ac_rfl
    · simp only [dif_neg h, mul_zero]

private lemma sl2IrrepH_lin (a : Nat) : IsKLinear (sl2IrrepH k a) := by
  constructor
  · intro u v; funext i; dsimp only [sl2IrrepH, vAdd]; exact mul_add _ _ _
  · intro c v; funext i; dsimp only [sl2IrrepH, vSmul]; ac_rfl

private lemma sl2Irrep_rel_EF (a : Nat) (v : Fin (a + 1) → k) :
    vSub (sl2IrrepE k a (sl2IrrepF k a v)) (sl2IrrepF k a (sl2IrrepE k a v)) =
      sl2IrrepH k a v := by
  funext i
  dsimp only [vSub, sl2IrrepE, sl2IrrepF, sl2IrrepH]
  by_cases h1 : i.val + 1 < a + 1 <;> by_cases h2 : 0 < i.val
  · rw [dif_pos h1, dif_pos (by omega : 0 < i.val + 1),
        dif_pos h2, dif_pos (by omega : i.val - 1 + 1 < a + 1)]
    have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 1)) = i := Fin.ext (by dsimp only; omega)
    have heq2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (a + 1)) = i := Fin.ext (by dsimp only; omega)
    rw [heq1, heq2, ← mul_assoc, ← mul_assoc, ← sub_mul]
    congr 1
    rw [natCast_sub' (by omega : i.val ≤ a), natCast_succ,
        natCast_sub' (by omega : i.val - 1 ≤ a), natCast_sub' (by omega : 1 ≤ i.val)]
    simp only [Nat.cast_one]
    have hcalc : ((a : k) - (i.val : k)) * ((i.val : k) + 1) -
        (i.val : k) * ((a : k) - ((i.val : k) - 1)) =
        (a : k) - (1 + 1) * (i.val : k) := by
      simp only [sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_neg,
                 mul_one, one_mul, neg_add', neg_neg']
      have hc : (a : k) * (i.val : k) + -((i.val : k) * (i.val : k)) + ((a : k) + -(i.val : k)) +
          (-((i.val : k) * (a : k)) + ((i.val : k) * (i.val : k) + -(i.val : k))) =
          (a : k) + (-(i.val : k) + -(i.val : k)) +
          (((a : k) * (i.val : k) + -((i.val : k) * (a : k))) +
           (-((i.val : k) * (i.val : k)) + (i.val : k) * (i.val : k))) := by ac_rfl
      rw [hc, mul_comm (i.val : k) (a : k), add_neg_cancel, neg_add_cancel, add_zero, add_zero]
    exact hcalc
  · rw [dif_pos h1, dif_pos (by omega : 0 < i.val + 1), dif_neg h2, sub_zero']
    have hi0 : i.val = 0 := by omega
    have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 1)) = i := Fin.ext (by dsimp only; omega)
    rw [heq1, hi0, Nat.sub_zero, Nat.zero_add, Nat.cast_one, Nat.cast_zero,
        mul_zero, sub_zero', one_mul]
  · rw [dif_neg h1, dif_pos h2, dif_pos (by omega : i.val - 1 + 1 < a + 1)]
    have hia : i.val = a := by omega
    have heq2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (a + 1)) = i := Fin.ext (by dsimp only; omega)
    rw [heq2, hia, zero_sub, ← mul_assoc]
    have hsub : a - (a - 1) = 1 := by omega
    rw [hsub, Nat.cast_one, mul_one, ← neg_mul]
    congr 1
    rw [add_mul, one_mul, sub_eq_add_neg, neg_add']
    calc -((a : k)) = ((a : k) + -((a : k))) + -((a : k)) := by rw [add_neg_cancel, zero_add]
      _ = (a : k) + (-((a : k)) + -((a : k))) := add_assoc _ _ _
  · rw [dif_neg h1, dif_neg h2, sub_self]
    have ha0 : a = 0 := by omega
    have hi0 : i.val = 0 := by omega
    have ha0' : (a : k) = 0 := by rw [ha0, Nat.cast_zero]
    rw [ha0', hi0, Nat.cast_zero, mul_zero, sub_zero', zero_mul]

private lemma sl2Irrep_rel_HE (a : Nat) (v : Fin (a + 1) → k) :
    vSub (sl2IrrepH k a (sl2IrrepE k a v)) (sl2IrrepE k a (sl2IrrepH k a v)) =
      vSmul (1 + 1) (sl2IrrepE k a v) := by
  funext i
  dsimp only [vSub, vSmul, sl2IrrepH, sl2IrrepE]
  by_cases h : i.val + 1 < a + 1
  · simp only [dif_pos h]
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← mul_assoc]
    congr 1
    rw [mul_comm (((a : k) - (1 + 1) * (i.val : k))) ((a - i.val : Nat) : k),
        ← mul_sub, mul_comm ((a - i.val : Nat) : k)]
    congr 1
    simp only [natCast_succ, mul_add, mul_one, sub_eq_add_neg, neg_add', neg_neg']
    calc (a : k) + -((1 + 1) * (i.val : k)) +
          (-((a : k)) + ((1 + 1) * (i.val : k) + (1 + 1)))
        = ((a : k) + -((a : k))) +
          ((-((1 + 1) * (i.val : k)) + (1 + 1) * (i.val : k)) + (1 + 1)) := by ac_rfl
      _ = 1 + 1 := by rw [add_neg_cancel, neg_add_cancel, zero_add, zero_add]
  · simp only [dif_neg h, mul_zero, sub_self]

private lemma sl2Irrep_rel_HF (a : Nat) (v : Fin (a + 1) → k) :
    vSub (sl2IrrepH k a (sl2IrrepF k a v)) (sl2IrrepF k a (sl2IrrepH k a v)) =
      vSmul (-(1 + 1)) (sl2IrrepF k a v) := by
  funext i
  dsimp only [vSub, vSmul, sl2IrrepH, sl2IrrepF]
  by_cases h : 0 < i.val
  · simp only [dif_pos h]
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← mul_assoc]
    congr 1
    rw [mul_comm (((a : k) - (1 + 1) * (i.val : k))) (i.val : k),
        ← mul_sub, mul_comm (i.val : k)]
    congr 1
    rw [natCast_sub' (by omega : 1 ≤ i.val), Nat.cast_one, mul_sub, mul_one]
    simp only [sub_eq_add_neg, neg_add', neg_neg']
    calc (a : k) + -((1 + 1) * (i.val : k)) +
          (-((a : k)) + ((1 + 1) * (i.val : k) + (-1 + -1)))
        = ((a : k) + -((a : k))) +
          ((-((1 + 1) * (i.val : k)) + (1 + 1) * (i.val : k)) + (-1 + -1)) := by ac_rfl
      _ = -1 + -1 := by rw [add_neg_cancel, neg_add_cancel, zero_add, zero_add]
  · simp only [dif_neg h, mul_zero, sub_self]

private def sl2IrrepMod (a : Nat) : Sl2Mod k (a + 1) where
  opE := sl2IrrepE k a
  opF := sl2IrrepF k a
  opH := sl2IrrepH k a
  linE := sl2IrrepE_lin a
  linF := sl2IrrepF_lin a
  linH := sl2IrrepH_lin a
  rel_EF := sl2Irrep_rel_EF a
  rel_HE := sl2Irrep_rel_HE a
  rel_HF := sl2Irrep_rel_HF a

private lemma sl2IrrepE_basis (a : Nat) (r : Fin (a + 1)) :
    sl2IrrepE k a (vBasis r) =
      if h : 0 < r.val then vSmul ((a - r.val + 1 : Nat) : k) (vBasis ⟨r.val - 1, by omega⟩)
      else fun _ => 0 := by
  funext i
  by_cases hr : 0 < r.val
  · rw [dif_pos hr]; dsimp only [sl2IrrepE, vBasis, vSmul]
    by_cases hi : i.val + 1 < a + 1
    · rw [dif_pos hi]
      by_cases heq : i.val + 1 = r.val
      · have h1 : (⟨i.val + 1, hi⟩ : Fin (a + 1)) = r := Fin.ext heq
        have h2 : i = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h3 : a - i.val = a - r.val + 1 := by omega
        rw [if_pos h1, if_pos h2, mul_one, mul_one, h3]
      · have h1 : (⟨i.val + 1, hi⟩ : Fin (a + 1)) ≠ r := fun h => heq (congrArg Fin.val h)
        have h2 : i ≠ ⟨r.val - 1, by omega⟩ := fun h => heq (by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [if_neg h1, if_neg h2, mul_zero, mul_zero]
    · rw [dif_neg hi]
      have h2 : i ≠ ⟨r.val - 1, by omega⟩ := fun h => hi (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [if_neg h2, mul_zero]
  · rw [dif_neg hr]; dsimp only [sl2IrrepE, vBasis]
    by_cases hi : i.val + 1 < a + 1
    · rw [dif_pos hi]
      have h1 : (⟨i.val + 1, hi⟩ : Fin (a + 1)) ≠ r := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_neg h1, mul_zero]
    · rw [dif_neg hi]

private lemma sl2IrrepF_basis (a : Nat) (r : Fin (a + 1)) :
    sl2IrrepF k a (vBasis r) =
      if h : r.val + 1 < a + 1 then vSmul ((r.val + 1 : Nat) : k) (vBasis ⟨r.val + 1, h⟩)
      else fun _ => 0 := by
  funext i
  by_cases hr : r.val + 1 < a + 1
  · rw [dif_pos hr]; dsimp only [sl2IrrepF, vBasis, vSmul]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]
      by_cases heq : i.val = r.val + 1
      · have h1 : (⟨i.val - 1, by omega⟩ : Fin (a + 1)) = r := Fin.ext (by dsimp only; omega)
        have h2 : i = ⟨r.val + 1, hr⟩ := Fin.ext heq
        rw [if_pos h1, if_pos h2, mul_one, mul_one, heq]
      · have h1 : (⟨i.val - 1, by omega⟩ : Fin (a + 1)) ≠ r := fun h => heq (by have := congrArg Fin.val h; dsimp only at this; omega)
        have h2 : i ≠ ⟨r.val + 1, hr⟩ := fun h => heq (congrArg Fin.val h)
        rw [if_neg h1, if_neg h2, mul_zero, mul_zero]
    · rw [dif_neg hi]
      have h2 : i ≠ ⟨r.val + 1, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_neg h2, mul_zero]
  · rw [dif_neg hr]; dsimp only [sl2IrrepF, vBasis]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]
      have h1 : (⟨i.val - 1, by omega⟩ : Fin (a + 1)) ≠ r := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_neg h1, mul_zero]
    · rw [dif_neg hi]

private lemma sl2IrrepH_basis (a : Nat) (r : Fin (a + 1)) :
    sl2IrrepH k a (vBasis r) =
      vSmul (((a : Nat) : k) - (1 + 1) * ((r.val : Nat) : k)) (vBasis r) := by
  funext i
  dsimp only [sl2IrrepH, vBasis, vSmul]
  by_cases h : i = r
  · subst h; rw [if_pos rfl]
  · rw [if_neg h, mul_zero, mul_zero]

/-- Iterated application of a function. -/
private def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterOp f n x)

private lemma iterOp_lin {n : Nat} {f : (Fin n → k) → (Fin n → k)} (hf : IsKLinear f) :
    ∀ j, IsKLinear (iterOp f j)
  | 0 => id_lin
  | j + 1 =>
    ⟨fun u v => by dsimp only [iterOp]; rw [(iterOp_lin hf j).1, hf.1],
     fun c v => by dsimp only [iterOp]; rw [(iterOp_lin hf j).2, hf.2]⟩

private lemma sl2IrrepF_iter_basis0 (a : Nat) :
    ∀ j (hj : j < a + 1),
      iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩) =
        vSmul ((natFact j : Nat) : k) (vBasis ⟨j, hj⟩) := by
  intro j
  induction j with
  | zero =>
    intro _; dsimp only [iterOp, natFact]; rw [Nat.cast_one, one_vSmul]
  | succ j ih =>
    intro hj
    dsimp only [iterOp, natFact]
    rw [ih (by omega), (sl2IrrepF_lin a).2, sl2IrrepF_basis, dif_pos hj, vSmul_smul,
        natCast_mul', mul_comm]

private lemma sl2IrrepF_iter_zero (a : Nat) :
    iterOp (sl2IrrepF k a) (a + 1) (vBasis ⟨0, by omega⟩) = fun _ => 0 := by
  dsimp only [iterOp]
  rw [sl2IrrepF_iter_basis0 a a (by omega), (sl2IrrepF_lin a).2, sl2IrrepF_basis,
      dif_neg (by (try dsimp only); omega), vSmul_zero]

/-- In V(a), any vector killed by e is a scalar multiple of vBasis 0. -/
private lemma sl2Irrep_kerE (hchar : IsCharZeroField k) (a : Nat) (v : Fin (a + 1) → k)
    (he : sl2IrrepE k a v = fun _ => 0) : v = vSmul (v ⟨0, by omega⟩) (vBasis ⟨0, by omega⟩) := by
  funext i
  dsimp only [vSmul, vBasis]
  by_cases hi : i.val = 0
  · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [h0, if_pos rfl, mul_one]
  · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
    rw [if_neg hne, mul_zero]
    have he' := congrFun he ⟨i.val - 1, by omega⟩
    dsimp only [sl2IrrepE] at he'
    rw [dif_pos (by omega : i.val - 1 + 1 < a + 1)] at he'
    have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (a + 1)) = i := Fin.ext (by dsimp only; omega)
    rw [hidx] at he'
    rcases mul_eq_zero' he' with hc | hv
    · exact absurd hc (natCast_ne_zero hchar (by omega : 0 < a - (i.val - 1)))
    · exact hv

/-- Schur's Lemma for classical U(sl_2) irreps V(a) and V(b). -/
private lemma sl2Irrep_hom_zero_of_ne (hchar : IsCharZeroField k) {a b : Nat} (hne : a ≠ b)
    (g : Sl2Hom (sl2IrrepMod (k := k) a) (sl2IrrepMod (k := k) b)) :
    ∀ v, g.toFun v = fun _ => 0 := by
  have he0 : sl2IrrepE k b (g.toFun (vBasis ⟨0, by omega⟩)) = fun _ => 0 := by
    change (sl2IrrepMod (k := k) b).opE (g.toFun (vBasis ⟨0, by omega⟩)) = fun _ => 0
    rw [← g.commE]
    change g.toFun (sl2IrrepE k a (vBasis ⟨0, by omega⟩)) = fun _ => 0
    rw [sl2IrrepE_basis, dif_neg (by (try dsimp only); omega), lin_zero g.lin]
  have hw0 := sl2Irrep_kerE hchar b _ he0
  have hh0 := g.commH (vBasis ⟨0, by omega⟩)
  change g.toFun (sl2IrrepH k a (vBasis ⟨0, by omega⟩)) =
         sl2IrrepH k b (g.toFun (vBasis ⟨0, by omega⟩)) at hh0
  rw [sl2IrrepH_basis, g.lin.2, hw0, (sl2IrrepH_lin b).2, sl2IrrepH_basis,
      vSmul_smul, vSmul_smul] at hh0
  have hc0 : g.toFun (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ = 0 := by
    have h0 := congrFun hh0 ⟨0, by omega⟩
    dsimp only [vSmul, vBasis] at h0
    rw [if_pos rfl, mul_one, mul_one, Nat.cast_zero, mul_zero, sub_zero', sub_zero'] at h0
    have hsub : ((a : k) - (b : k)) * g.toFun (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ = 0 := by
      rw [sub_mul, h0, mul_comm, sub_self]
    rcases mul_eq_zero' hsub with hab | hc
    · exact absurd (natCast_inj hchar (sub_eq_zero' hab)) hne
    · exact hc
  have hg0 : g.toFun (vBasis ⟨0, by omega⟩) = fun _ => 0 := by
    rw [hw0, hc0, zero_vSmul]
  have hbasis : ∀ r : Fin (a + 1), g.toFun (vBasis r) = fun _ => 0 := by
    intro r
    have hit := sl2IrrepF_iter_basis0 (k := k) a r.val r.isLt
    have hcomm : ∀ j u, g.toFun (iterOp (sl2IrrepF k a) j u) =
        iterOp (sl2IrrepF k b) j (g.toFun u) := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih => intro u; dsimp only [iterOp]; change g.toFun ((sl2IrrepMod a).opF _) = _; rw [g.commF, ih]; rfl
    have h1 := congrArg g.toFun hit
    rw [hcomm, hg0, lin_zero (iterOp_lin (sl2IrrepF_lin b) r.val), g.lin.2] at h1
    have h2 := congrArg (vSmul (((natFact r.val : Nat) : k)⁻¹)) h1.symm
    rw [vSmul_smul, inv_mul_cancel₀' (natFact_cast_ne_zero hchar r.val),
        one_vSmul, vSmul_zero] at h2
    exact h2
  intro v
  exact lin_ext_basis g.lin (g := fun _ => fun _ => 0) ⟨fun _ _ => (vAdd_zero _).symm, fun _ _ => (vSmul_zero _).symm⟩ hbasis v

/-- Irreducibility of classical V(a): any nonzero subspace closed under e, f, h is all of V(a). -/
private lemma sl2Irrep_submod_all (hchar : IsCharZeroField k) (a : Nat)
    (W : (Fin (a + 1) → k) → Prop)
    (h0 : W (fun _ => 0))
    (hadd : ∀ u v, W u → W v → W (vAdd u v))
    (hsmul : ∀ c v, W v → W (vSmul c v))
    (hE : ∀ v, W v → W (sl2IrrepE k a v))
    (hF : ∀ v, W v → W (sl2IrrepF k a v))
    (v : Fin (a + 1) → k) (hvW : W v) (hvne : v ≠ fun _ => 0) :
    ∀ u, W u := by
  -- Find the largest index r with v r ≠ 0; apply E^r to reach a nonzero multiple of vBasis 0
  have hex : ∃ i : Fin (a + 1), v i ≠ 0 :=
    Classical.byContradiction fun h => hvne (funext fun i =>
      Classical.byContradiction fun hi => h ⟨i, hi⟩)
  have hmax_all : ∃ r : Fin (a + 1), v r ≠ 0 ∧ ∀ j : Fin (a + 1), r.val < j.val → v j = 0 := by
    -- Actually prove directly by backward induction from a
    have haux : ∀ m (hm : m ≤ a + 1), (∀ j : Fin (a + 1), m ≤ j.val → v j = 0) →
        (∃ i : Fin (a + 1), v i ≠ 0) →
        ∃ r : Fin (a + 1), v r ≠ 0 ∧ ∀ j : Fin (a + 1), r.val < j.val → v j = 0 := by
      intro m
      induction m with
      | zero => intro _ hzero ⟨i, hvi⟩; exact absurd (hzero i (Nat.zero_le _)) hvi
      | succ m ih =>
        intro hm hzero hex'
        by_cases htop : v ⟨m, by omega⟩ = 0
        · exact ih (by omega) (fun j hj => by
            by_cases hjeq : j.val = m
            · have : j = ⟨m, by omega⟩ := Fin.ext hjeq; rw [this]; exact htop
            · exact hzero j (by omega)) hex'
        · exact ⟨⟨m, by omega⟩, htop, fun j hj => hzero j (by dsimp only at hj; omega)⟩
    exact haux (a + 1) (Nat.le_refl _) (fun j hj => by omega) hex
  rcases hmax_all with ⟨r, hvr, hrtop⟩
  -- Apply iterOp E r.val to v: it equals c • vBasis 0 with c ≠ 0
  have hE_iter : ∀ j (hj : j ≤ r.val) (u : Fin (a + 1) → k),
      (∀ i : Fin (a + 1), r.val < i.val → u i = 0) →
      (∀ i : Fin (a + 1), r.val - j < i.val → iterOp (sl2IrrepE k a) j u i = 0) ∧
      ∃ c : k, c ≠ 0 ∧ iterOp (sl2IrrepE k a) j u ⟨r.val - j, by omega⟩ = c * u r := by
    intro j
    induction j with
    | zero =>
      intro _ u hu
      refine ⟨fun i hi => hu i (by omega), 1, one_ne_zero', ?_⟩
      dsimp only [iterOp]; rw [one_mul]; exact congrArg u (Fin.ext (by dsimp only; omega))
    | succ j ih =>
      intro hj u hu
      rcases ih (by omega) u hu with ⟨hvan, c, hc, hval⟩
      refine ⟨?_, ((a - (r.val - (j + 1)) : Nat) : k) * c,
              mul_ne_zero' (natCast_ne_zero hchar (by omega)) hc, ?_⟩
      · intro i hi
        dsimp only [iterOp, sl2IrrepE]
        by_cases hi1 : i.val + 1 < a + 1
        · rw [dif_pos hi1, hvan ⟨i.val + 1, hi1⟩ (by dsimp only; omega), mul_zero]
        · rw [dif_neg hi1]
      · dsimp only [iterOp, sl2IrrepE]
        rw [dif_pos (by omega : r.val - (j + 1) + 1 < a + 1)]
        have heq : (⟨r.val - (j + 1) + 1, by omega⟩ : Fin (a + 1)) = ⟨r.val - j, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, hval, mul_assoc]
  have hW_iterE : ∀ j u, W u → W (iterOp (sl2IrrepE k a) j u) := by
    intro j; induction j with
    | zero => intro _ hu; exact hu
    | succ j ih => intro u hu; exact hE _ (ih u hu)
  have hW_iterF : ∀ j u, W u → W (iterOp (sl2IrrepF k a) j u) := by
    intro j; induction j with
    | zero => intro _ hu; exact hu
    | succ j ih => intro u hu; exact hF _ (ih u hu)
  rcases hE_iter r.val (Nat.le_refl _) v hrtop with ⟨hvan, c, hc, hval⟩
  have htop_eq : iterOp (sl2IrrepE k a) r.val v = vSmul (c * v r) (vBasis ⟨0, by omega⟩) := by
    funext i
    dsimp only [vSmul, vBasis]
    by_cases hi : i.val = 0
    · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [h0, if_pos rfl, mul_one]
      have hidx : (⟨r.val - r.val, by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [← hidx]; exact hval
    · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
      rw [if_neg hne, mul_zero]
      exact hvan i (by omega)
  have hW0 : W (vBasis ⟨0, by omega⟩) := by
    have h1 : W (vSmul ((c * v r)⁻¹) (iterOp (sl2IrrepE k a) r.val v)) :=
      hsmul _ _ (hW_iterE r.val v hvW)
    rw [htop_eq, vSmul_smul, inv_mul_cancel₀' (mul_ne_zero' hc hvr), one_vSmul] at h1
    exact h1
  have hWbasis : ∀ j : Fin (a + 1), W (vBasis j) := by
    intro j
    have h1 := hW_iterF j.val (vBasis ⟨0, by omega⟩) hW0
    rw [sl2IrrepF_iter_basis0 a j.val j.isLt] at h1
    have h2 := hsmul (((natFact j.val : Nat) : k)⁻¹) _ h1
    rw [vSmul_smul, inv_mul_cancel₀' (natFact_cast_ne_zero hchar j.val), one_vSmul] at h2
    exact h2
  intro u
  rw [vec_eq_vFinSum_basis u]
  have hWsum : ∀ {r : Nat} (g : Fin r → Fin (a + 1) → k), (∀ i, W (g i)) → W (vFinSum g) := by
    intro r; induction r with
    | zero => intro _ _; exact h0
    | succ r ihr =>
      intro g hg; dsimp only [vFinSum]
      exact hadd _ _ (ihr _ (fun i => hg _)) (hg _)
  exact hWsum _ (fun i => hsmul (u i) _ (hWbasis i))

/-- Classical sl_2 Casimir operator C_M = 4 F E + H² + 2 H. -/
private def sl2Casimir {n : Nat} (M : Sl2Mod k n) (v : Fin n → k) : Fin n → k :=
  vAdd (vSmul ((1 + 1) * (1 + 1)) (M.opF (M.opE v)))
       (vAdd (M.opH (M.opH v)) (vSmul (1 + 1) (M.opH v)))

private lemma sl2Casimir_lin {n : Nat} (M : Sl2Mod k n) : IsKLinear (sl2Casimir M) :=
  add_lin (smul_lin _ (comp_lin M.linE M.linF))
          (add_lin (comp_lin M.linH M.linH) (smul_lin _ M.linH))

private lemma sl2Casimir_comm_hom {m n : Nat} {M : Sl2Mod k m} {N : Sl2Mod k n}
    (f : Sl2Hom M N) (v : Fin m → k) :
    f.toFun (sl2Casimir M v) = sl2Casimir N (f.toFun v) := by
  dsimp only [sl2Casimir]
  rw [f.lin.1, f.lin.1, f.lin.2, f.lin.2, f.commF, f.commE, f.commH, f.commH]

private lemma sl2Casimir_commE {n : Nat} (M : Sl2Mod k n) (v : Fin n → k) :
    sl2Casimir M (M.opE v) = M.opE (sl2Casimir M v) := by
  have hEF : ∀ u, M.opE (M.opF u) = vAdd (M.opF (M.opE u)) (M.opH u) := by
    intro u; have h := M.rel_EF u
    funext p; have hp := congrFun h p; dsimp only [vSub, vAdd] at hp ⊢
    calc M.opE (M.opF u) p = (M.opE (M.opF u) p - M.opF (M.opE u) p) + M.opF (M.opE u) p :=
          (sub_add_cancel _ _).symm
      _ = M.opF (M.opE u) p + M.opH u p := by rw [hp, add_comm]
  have hHE : ∀ u, M.opH (M.opE u) = vAdd (M.opE (M.opH u)) (vSmul (1 + 1) (M.opE u)) := by
    intro u; have h := M.rel_HE u
    funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
    calc M.opH (M.opE u) p = (M.opH (M.opE u) p - M.opE (M.opH u) p) + M.opE (M.opH u) p :=
          (sub_add_cancel _ _).symm
      _ = M.opE (M.opH u) p + (1 + 1) * M.opE u p := by rw [hp, add_comm]
  dsimp only [sl2Casimir]
  rw [M.linE.1, M.linE.1, M.linE.2, M.linE.2, hEF (M.opE v), vSmul_add,
      hHE v, M.linH.1, M.linH.2, hHE (M.opH v), hHE v,
      vSmul_add, vSmul_add, vSmul_smul, vSmul_smul]
  funext p; dsimp only [vAdd, vSmul]
  have h4 : (1 + 1 : k) * (1 + 1) = (1 + 1) + (1 + 1) := by rw [mul_add, mul_one]
  generalize M.opF (M.opE (M.opE v)) p = a
  generalize M.opE (M.opH (M.opH v)) p = b
  generalize M.opE (M.opH v) p = c
  generalize M.opE v p = d
  generalize (1 + 1 : k) = t at h4 ⊢
  simp only [h4, add_mul]; ac_rfl

private lemma sl2Casimir_commF {n : Nat} (M : Sl2Mod k n) (v : Fin n → k) :
    sl2Casimir M (M.opF v) = M.opF (sl2Casimir M v) := by
  have hFE : ∀ u, M.opF (M.opE u) = vSub (M.opE (M.opF u)) (M.opH u) := by
    intro u; have h := M.rel_EF u
    funext p; have hp := congrFun h p; dsimp only [vSub] at hp ⊢
    calc M.opF (M.opE u) p = M.opE (M.opF u) p - (M.opE (M.opF u) p - M.opF (M.opE u) p) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc, add_neg_cancel, zero_add]
      _ = M.opE (M.opF u) p - M.opH u p := by rw [hp]
  have hHF : ∀ u, M.opH (M.opF u) = vAdd (M.opF (M.opH u)) (vSmul (-(1 + 1)) (M.opF u)) := by
    intro u; have h := M.rel_HF u
    funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
    calc M.opH (M.opF u) p = (M.opH (M.opF u) p - M.opF (M.opH u) p) + M.opF (M.opH u) p :=
          (sub_add_cancel _ _).symm
      _ = M.opF (M.opH u) p + -(1 + 1) * M.opF u p := by rw [hp, add_comm]
  dsimp only [sl2Casimir]
  rw [M.linF.1, M.linF.1, M.linF.2, M.linF.2,
      hFE v, lin_sub M.linF, vSub_eq_vAdd_neg, vSmul_add, vSmul_smul,
      hHF v, M.linH.1, M.linH.2, hHF (M.opH v), hHF v,
      vSmul_add, vSmul_add, vSmul_smul, vSmul_smul]
  funext p; dsimp only [vAdd, vSmul]
  have h4 : (1 + 1 : k) * (1 + 1) = (1 + 1) + (1 + 1) := by rw [mul_add, mul_one]
  generalize M.opF (M.opE (M.opF v)) p = a
  generalize M.opF (M.opH (M.opH v)) p = b
  generalize M.opF (M.opH v) p = c
  generalize M.opF v p = d
  generalize (1 + 1 : k) = t at h4 ⊢
  simp only [neg_mul, mul_neg, neg_neg', mul_one]
  have hneg : -(t * t * c) = -(t * c) + -(t * c) := by rw [h4, add_mul, neg_add']
  have hc : t * t * a + (b + -(t * c) + (-(t * c) + t * t * d) + (t * c + -(t * t * d))) =
      t * t * a + -(t * t * c) + (b + t * c) + (t * t * d + -(t * t * d)) := by
    rw [hneg]; ac_rfl
  rw [hc, add_neg_cancel, add_zero]

private lemma sl2Casimir_commH {n : Nat} (M : Sl2Mod k n) (v : Fin n → k) :
    sl2Casimir M (M.opH v) = M.opH (sl2Casimir M v) := by
  have hHE : ∀ u, M.opH (M.opE u) = vAdd (M.opE (M.opH u)) (vSmul (1 + 1) (M.opE u)) := by
    intro u; have h := M.rel_HE u
    funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
    calc M.opH (M.opE u) p = (M.opH (M.opE u) p - M.opE (M.opH u) p) + M.opE (M.opH u) p :=
          (sub_add_cancel _ _).symm
      _ = M.opE (M.opH u) p + (1 + 1) * M.opE u p := by rw [hp, add_comm]
  have hHF : ∀ u, M.opH (M.opF u) = vAdd (M.opF (M.opH u)) (vSmul (-(1 + 1)) (M.opF u)) := by
    intro u; have h := M.rel_HF u
    funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
    calc M.opH (M.opF u) p = (M.opH (M.opF u) p - M.opF (M.opH u) p) + M.opF (M.opH u) p :=
          (sub_add_cancel _ _).symm
      _ = M.opF (M.opH u) p + -(1 + 1) * M.opF u p := by rw [hp, add_comm]
  have hHFE : M.opH (M.opF (M.opE v)) = M.opF (M.opE (M.opH v)) := by
    rw [hHF (M.opE v), hHE v, M.linF.1, M.linF.2, vAdd_assoc]
    funext p; dsimp only [vAdd, vSmul]
    rw [neg_mul, add_neg_cancel, add_zero]
  dsimp only [sl2Casimir]
  rw [M.linH.1, M.linH.1, M.linH.2, M.linH.2, hHFE]

private lemma sl2Casimir_irrep (a : Nat) (v : Fin (a + 1) → k) :
    sl2Casimir (sl2IrrepMod (k := k) a) v =
      vSmul (((a : Nat) : k) * (((a : Nat) : k) + (1 + 1))) v := by
  funext i
  dsimp only [sl2Casimir, sl2IrrepMod, sl2IrrepF, sl2IrrepE, sl2IrrepH, vAdd, vSmul]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi, dif_pos (by omega : i.val - 1 + 1 < a + 1)]
    have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (a + 1)) = i := Fin.ext (by dsimp only; omega)
    rw [heq, natCast_sub' (by omega : i.val - 1 ≤ a), natCast_sub' (by omega : 1 ≤ i.val),
        Nat.cast_one]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
    congr 1
    generalize (a : k) = A
    generalize (i.val : k) = I
    have ht : (1 + 1 : k) * (1 + 1) = (1 + 1) + (1 + 1) := by rw [mul_add, mul_one]
    generalize (1 + 1 : k) = t at ht ⊢
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, neg_add', neg_neg',
               mul_one, ← mul_assoc]
    have h1 : t * t * I * A + (-(t * I * A) + -(A * t * I)) = 0 := by
      have hAt : A * t * I = t * I * A := by ac_rfl
      have hts : t * t * I * A = t * I * A + t * I * A := by rw [ht, add_mul, add_mul]
      rw [hAt, hts, ← neg_add', add_neg_cancel]
    have h2 : -(t * t * I * I) + t * I * t * I = 0 := by
      have : t * I * t * I = t * t * I * I := by ac_rfl
      rw [this, neg_add_cancel]
    have h3 : t * t * I + -(t * t * I) = 0 := add_neg_cancel _
    have hAt' : t * A = A * t := mul_comm t A
    calc t * t * I * A + (-(t * t * I * I) + t * t * I) +
          (A * A + -(t * I * A) + (-(A * t * I) + t * I * t * I) + (t * A + -(t * t * I)))
        = A * A + A * t +
          ((t * t * I * A + (-(t * I * A) + -(A * t * I))) +
           (-(t * t * I * I) + t * I * t * I) +
           (t * t * I + -(t * t * I))) := by rw [hAt']; ac_rfl
      _ = A * A + A * t := by rw [h1, h2, h3, add_zero, add_zero, add_zero]
  · rw [dif_neg hi, mul_zero, zero_add]
    have hi0 : i.val = 0 := by omega
    rw [hi0, Nat.cast_zero, mul_zero, sub_zero', ← mul_assoc, ← mul_assoc, ← add_mul]
    congr 1; rw [mul_add, mul_comm (1 + 1 : k) (a : k)]

private lemma casimir_eig_ne (hchar : IsCharZeroField k) {a b : Nat} (hne : a ≠ b) :
    ((a : Nat) : k) * (((a : Nat) : k) + (1 + 1)) ≠
    ((b : Nat) : k) * (((b : Nat) : k) + (1 + 1)) := by
  intro h
  have hdiff : (((a : k) - (b : k)) * (((a : k) + (b : k)) + (1 + 1))) = 0 := by
    have h1 : (a : k) * ((a : k) + (1 + 1)) - (b : k) * ((b : k) + (1 + 1)) = 0 := by
      rw [h, sub_self]
    rw [← h1]
    generalize (a : k) = A
    generalize (b : k) = B
    generalize (1 + 1 : k) = t
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, neg_add']
    calc A * A + -(B * A) + (A * B + -(B * B)) + (A * t + -(B * t))
        = A * A + A * t + (-(B * B) + -(B * t)) + (A * B + -(B * A)) := by ac_rfl
      _ = A * A + A * t + (-(B * B) + -(B * t)) := by rw [mul_comm B A, add_neg_cancel, add_zero]
  rcases mul_eq_zero' hdiff with hab | hsum
  · exact hne (natCast_inj hchar (sub_eq_zero' hab))
  · have hpos : (((a + b + 2 : Nat) : k)) = 0 := by
      rw [natCast_add', natCast_add', natCast_succ, natCast_succ, Nat.cast_zero, zero_add]
      exact hsum
    exact natCast_ne_zero hchar (by omega : 0 < a + b + 2) hpos

/-- Any short exact sequence 0 → V(b) → M → V(a) → 0 of classical U(sl_2)-modules splits. -/
private lemma sl2_ses_splits (hchar : IsCharZeroField k) {a b m : Nat}
    (M : Sl2Mod k m)
    (ι : Sl2Hom (sl2IrrepMod (k := k) b) M)
    (π : Sl2Hom M (sl2IrrepMod (k := k) a))
    (hι_inj : ∀ x y, ι.toFun x = ι.toFun y → x = y)
    (hπ_surj : ∀ y, ∃ x, π.toFun x = y)
    (hexact : ∀ u, π.toFun u = (fun _ => 0) ↔ ∃ y, ι.toFun y = u) :
    ∃ s : Sl2Hom (sl2IrrepMod (k := k) a) M, ∀ v, π.toFun (s.toFun v) = v := by
  by_cases hab : a ≠ b
  · -- Case a ≠ b: split via Casimir projection P = (c_a - c_b)⁻¹ (C_M - c_b I)
    let ca : k := ((a : Nat) : k) * (((a : Nat) : k) + (1 + 1))
    let cb : k := ((b : Nat) : k) * (((b : Nat) : k) + (1 + 1))
    have hcab : ca - cb ≠ 0 := fun h => casimir_eig_ne hchar hab (sub_eq_zero' h)
    let P : (Fin m → k) → (Fin m → k) :=
      fun u => vSmul ((ca - cb)⁻¹) (vSub (sl2Casimir M u) (vSmul cb u))
    have hPlin : IsKLinear P := by
      dsimp only [P]
      have hsub : IsKLinear (fun u => vSub (sl2Casimir M u) (vSmul cb u)) := by
        have h1 : (fun u => vSub (sl2Casimir M u) (vSmul cb u)) =
            (fun u => vAdd (sl2Casimir M u) (vSmul (-1) (vSmul cb u))) := by
          funext u; exact vSub_eq_vAdd_neg _ _
        rw [h1]
        exact add_lin (sl2Casimir_lin M) (smul_lin _ (smul_lin _ id_lin))
      exact smul_lin _ hsub
    have hP_commE : ∀ u, P (M.opE u) = M.opE (P u) := by
      intro u; dsimp only [P]
      rw [M.linE.2, lin_sub M.linE, M.linE.2, sl2Casimir_commE]
    have hP_commF : ∀ u, P (M.opF u) = M.opF (P u) := by
      intro u; dsimp only [P]
      rw [M.linF.2, lin_sub M.linF, M.linF.2, sl2Casimir_commF]
    have hP_commH : ∀ u, P (M.opH u) = M.opH (P u) := by
      intro u; dsimp only [P]
      rw [M.linH.2, lin_sub M.linH, M.linH.2, sl2Casimir_commH]
    have hP_ker : ∀ y, P (ι.toFun y) = fun _ => 0 := by
      intro y; dsimp only [P]
      rw [← sl2Casimir_comm_hom ι, sl2Casimir_irrep, ι.lin.2, vSub_self, vSmul_zero]
    have hP_pi : ∀ u, π.toFun (P u) = π.toFun u := by
      intro u; dsimp only [P]
      rw [π.lin.2, lin_sub π.lin, sl2Casimir_comm_hom π, sl2Casimir_irrep, π.lin.2]
      funext i; dsimp only [vSmul, vSub]
      rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀' hcab, one_mul]
    -- Choose a k-linear section σ of π
    let liftB : Fin (a + 1) → Fin m → k := fun r => Classical.choose (hπ_surj (vBasis r))
    have hliftB : ∀ r, π.toFun (liftB r) = vBasis r := fun r =>
      Classical.choose_spec (hπ_surj (vBasis r))
    let σ : (Fin (a + 1) → k) → (Fin m → k) :=
      fun v => vFinSum (fun r => vSmul (v r) (liftB r))
    have hσlin : IsKLinear σ := lin_vBasis_comb liftB
    have hπσ : ∀ v, π.toFun (σ v) = v := by
      intro v; dsimp only [σ]
      rw [lin_vFinSum π.lin]
      have h1 : (fun r => π.toFun (vSmul (v r) (liftB r))) =
          (fun r => vSmul (v r) (vBasis r)) := by
        funext r; rw [π.lin.2, hliftB r]
      rw [h1, ← vec_eq_vFinSum_basis]
    have hP_eq_of_pi : ∀ u1 u2, π.toFun u1 = π.toFun u2 → P u1 = P u2 := by
      intro u1 u2 hpi
      have hsub : π.toFun (vSub u1 u2) = fun _ => 0 := by
        rw [lin_sub π.lin, hpi, vSub_self]
      rcases (hexact _).mp hsub with ⟨y, hy⟩
      have hP0 : P (vSub u1 u2) = fun _ => 0 := by rw [← hy, hP_ker]
      rw [lin_sub hPlin] at hP0
      exact vSub_eq_zero hP0
    refine ⟨⟨fun v => P (σ v), comp_lin hσlin hPlin, ?_, ?_, ?_⟩, ?_⟩
    · intro v; rw [← hP_commE]; apply hP_eq_of_pi
      rw [hπσ, π.commE, hπσ]
    · intro v; rw [← hP_commF]; apply hP_eq_of_pi
      rw [hπσ, π.commF, hπσ]
    · intro v; rw [← hP_commH]; apply hP_eq_of_pi
      rw [hπσ, π.commH, hπσ]
    · intro v; rw [hP_pi, hπσ]
  · -- Case a = b: highest-weight lift + 4-line Jordan-block elimination
    have heq : a = b := Classical.byContradiction hab
    subst heq
    rcases hπ_surj (vBasis ⟨0, by omega⟩) with ⟨w0, hw0⟩
    have hHw0_pi : π.toFun (vSub (M.opH w0) (vSmul ((a : Nat) : k) w0)) = fun _ => 0 := by
      rw [lin_sub π.lin, π.commH, π.lin.2, hw0]
      change vSub (sl2IrrepH k a (vBasis ⟨0, by omega⟩)) (vSmul ((a : Nat) : k) (vBasis ⟨0, by omega⟩)) = _
      rw [sl2IrrepH_basis, Nat.cast_zero, mul_zero, sub_zero', vSub_self]
    rcases (hexact _).mp hHw0_pi with ⟨u, hu⟩
    -- Cancel all r ≥ 1 components of u
    let u' : Fin (a + 1) → k := fun r =>
      if r.val = 0 then 0 else (-((1 + 1 : k) * (r.val : k)))⁻¹ * u r
    let w : Fin m → k := vSub w0 (ι.toFun u')
    let c : k := u ⟨0, by omega⟩
    have hπw : π.toFun w = vBasis ⟨0, by omega⟩ := by
      dsimp only [w]
      have hπι : π.toFun (ι.toFun u') = fun _ => 0 := (hexact _).mpr ⟨u', rfl⟩
      rw [lin_sub π.lin, hw0, hπι]; funext i; exact sub_zero' _
    have hHw : M.opH w = vAdd (vSmul ((a : Nat) : k) w) (vSmul c (ι.toFun (vBasis ⟨0, by omega⟩))) := by
      have hdiff : vSub (M.opH w) (vSmul ((a : Nat) : k) w) =
          vSmul c (ι.toFun (vBasis ⟨0, by omega⟩)) := by
        dsimp only [w]
        rw [lin_sub M.linH, lin_sub (smul_lin _ id_lin), ← ι.commH, ← ι.lin.2]
        have hstep : vSub (vSub (M.opH w0) (ι.toFun ((sl2IrrepMod a).opH u')))
                          (vSub (vSmul ((a : Nat) : k) w0) (ι.toFun (vSmul ((a : Nat) : k) u'))) =
            vSub (vSub (M.opH w0) (vSmul ((a : Nat) : k) w0))
                 (vSub (ι.toFun ((sl2IrrepMod a).opH u')) (ι.toFun (vSmul ((a : Nat) : k) u'))) := by
          funext p; dsimp only [vSub]; simp only [sub_eq_add_neg, neg_add', neg_neg']
          generalize M.opH w0 p = x1; generalize ι.toFun ((sl2IrrepMod a).opH u') p = x2
          generalize vSmul ((a : Nat) : k) w0 p = x3; generalize ι.toFun (vSmul ((a : Nat) : k) u') p = x4
          calc x1 + -x2 + (-x3 + x4) = x1 + (x4 + (-x3 + -x2)) := by ac_rfl
            _ = x1 + (x4 + (-x2 + -x3)) := by rw [add_comm (-x3) (-x2)]
            _ = x1 + -x3 + (-x2 + x4) := by ac_rfl
        rw [hstep, ← hu, ← lin_sub ι.lin, ← lin_sub ι.lin, ← ι.lin.2]
        congr 1; funext r
        dsimp only [vSub, sl2IrrepMod, sl2IrrepH, vSmul, vBasis, u']
        by_cases hr : r.val = 0
        · have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr
          rw [hr0, if_pos rfl, if_pos rfl, mul_zero, mul_zero, sub_self, sub_zero', mul_one]
        · have hrne : r ≠ ⟨0, by omega⟩ := fun h => hr (congrArg Fin.val h)
          rw [if_neg hr, if_neg hrne, mul_zero]
          have hdenom : -((1 + 1 : k) * (r.val : k)) ≠ 0 :=
            neg_ne_zero' (mul_ne_zero' (two_ne_zero hchar) (natCast_ne_zero hchar (by omega)))
          have hcoef : (((a : k) - (1 + 1) * (r.val : k)) * ((-((1 + 1) * (r.val : k)))⁻¹ * u r) -
                        (a : k) * ((-((1 + 1) * (r.val : k)))⁻¹ * u r)) = u r := by
            rw [← sub_mul]
            have h1 : (a : k) - (1 + 1) * (r.val : k) - (a : k) = -((1 + 1) * (r.val : k)) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (a : k), add_assoc, add_neg_cancel, add_zero]
            rw [h1, ← mul_assoc, mul_inv_cancel₀ hdenom, one_mul]
          rw [hcoef, sub_self]
      funext p; have hp := congrFun hdiff p; dsimp only [vSub, vAdd] at hp ⊢
      calc M.opH w p = (M.opH w p - vSmul ((a : Nat) : k) w p) + vSmul ((a : Nat) : k) w p :=
            (sub_add_cancel _ _).symm
        _ = vSmul ((a : Nat) : k) w p + vSmul c (ι.toFun (vBasis ⟨0, by omega⟩)) p := by
            rw [hp, add_comm]
    -- Show M.opE w = 0
    have hEw : M.opE w = fun _ => 0 := by
      have hEpi : π.toFun (M.opE w) = fun _ => 0 := by
        rw [π.commE, hπw]
        change sl2IrrepE k a (vBasis ⟨0, by omega⟩) = _
        rw [sl2IrrepE_basis, dif_neg (by (try dsimp only); omega)]
      rcases (hexact _).mp hEpi with ⟨z, hz⟩
      have hHE : M.opH (M.opE w) = vAdd (M.opE (M.opH w)) (vSmul (1 + 1) (M.opE w)) := by
        have h := M.rel_HE w; funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
        calc M.opH (M.opE w) p = (M.opH (M.opE w) p - M.opE (M.opH w) p) + M.opE (M.opH w) p :=
              (sub_add_cancel _ _).symm
          _ = M.opE (M.opH w) p + (1 + 1) * M.opE w p := by rw [hp, add_comm]
      rw [hHw, M.linE.1, M.linE.2, M.linE.2, ← ι.commE] at hHE
      have hE0 : (sl2IrrepMod (k := k) a).opE (vBasis ⟨0, by omega⟩) = fun _ => 0 := by
        change sl2IrrepE k a (vBasis ⟨0, by omega⟩) = _; rw [sl2IrrepE_basis, dif_neg (by (try dsimp only); omega)]
      rw [hE0, lin_zero ι.lin, vSmul_zero, vAdd_zero, ← hz, ← ι.commH, ← ι.lin.2, ← ι.lin.2,
          ← ι.lin.1] at hHE
      have hHz := hι_inj _ _ hHE
      have hz0 : z = fun _ => 0 := by
        funext r
        have hr := congrFun hHz r
        dsimp only [sl2IrrepMod, sl2IrrepH, vAdd, vSmul] at hr
        have hsub : (-((1 + 1 : k) * ((r.val + 1 : Nat) : k))) * z r = 0 := by
          rw [natCast_succ, mul_add, mul_one, neg_add', add_mul]
          have h1 : (((a : k) - (1 + 1) * (r.val : k)) * z r) -
                    ((a : k) * z r + (1 + 1) * z r) = 0 := by rw [hr, sub_self]
          rw [← h1]
          generalize (a : k) = A
          generalize (r.val : k) = R
          generalize (z r) = Z
          generalize (1 + 1 : k) = t
          simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add', mul_assoc]
          calc -(t * (R * Z)) + -(t * Z)
              = (A * Z + -(A * Z)) + (-(t * (R * Z)) + -(t * Z)) := by rw [add_neg_cancel, zero_add]
            _ = A * Z + -(t * (R * Z)) + (-(A * Z) + -(t * Z)) := by ac_rfl
        rcases mul_eq_zero' hsub with hcoef | hzr
        · exact absurd hcoef (neg_ne_zero' (mul_ne_zero' (two_ne_zero hchar) (hchar r.val)))
        · exact hzr
      rw [← hz, hz0, lin_zero ι.lin]
    -- Inductive formulas for H(F^j w) and E(F^j w)
    have hHF_comm : ∀ x, M.opH (M.opF x) = vAdd (M.opF (M.opH x)) (vSmul (-(1 + 1)) (M.opF x)) := by
      intro x; have h := M.rel_HF x; funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
      calc M.opH (M.opF x) p = (M.opH (M.opF x) p - M.opF (M.opH x) p) + M.opF (M.opH x) p :=
            (sub_add_cancel _ _).symm
        _ = M.opF (M.opH x) p + -(1 + 1) * M.opF x p := by rw [hp, add_comm]
    have hEF_comm : ∀ x, M.opE (M.opF x) = vAdd (M.opF (M.opE x)) (M.opH x) := by
      intro x; have h := M.rel_EF x; funext p; have hp := congrFun h p; dsimp only [vSub, vAdd] at hp ⊢
      calc M.opE (M.opF x) p = (M.opE (M.opF x) p - M.opF (M.opE x) p) + M.opF (M.opE x) p :=
            (sub_add_cancel _ _).symm
        _ = M.opF (M.opE x) p + M.opH x p := by rw [hp, add_comm]
    have hιF_iter : ∀ j u, ι.toFun (iterOp (sl2IrrepF k a) j u) = iterOp M.opF j (ι.toFun u) := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih => intro u; dsimp only [iterOp]; change ι.toFun ((sl2IrrepMod a).opF _) = _; rw [ι.commF, ih]
    have hH_iter : ∀ j,
        M.opH (iterOp M.opF j w) =
          vAdd (vSmul (((a : Nat) : k) - (1 + 1) * ((j : Nat) : k)) (iterOp M.opF j w))
               (vSmul c (ι.toFun (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩)))) := by
      intro j
      induction j with
      | zero =>
        dsimp only [iterOp]; rw [Nat.cast_zero, mul_zero, sub_zero']; exact hHw
      | succ j ih =>
        dsimp only [iterOp]
        rw [hHF_comm, ih, M.linF.1, M.linF.2, M.linF.2]
        have hFι : M.opF (ι.toFun (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩))) = ι.toFun (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩)) := by
          rw [hιF_iter, hιF_iter]; rfl
        rw [hFι]
        funext p; dsimp only [vAdd, vSmul]
        rw [natCast_succ, mul_add, mul_one]
        simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add']
        ac_rfl
    have hE_iter : ∀ j,
        M.opE (iterOp M.opF (j + 1) w) =
          vAdd (vSmul (((j + 1 : Nat) : k) * (((a : Nat) : k) - (j : Nat))) (iterOp M.opF j w))
               (vSmul (((j + 1 : Nat) : k) * c) (ι.toFun (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩)))) := by
      intro j
      induction j with
      | zero =>
        dsimp only [iterOp]
        rw [hEF_comm, hEw, lin_zero M.linF, zero_vAdd, hHw, Nat.cast_zero, sub_zero',
            Nat.cast_one, one_mul, one_mul]
      | succ j ih =>
        change M.opE (M.opF (iterOp M.opF (j + 1) w)) = _
        rw [hEF_comm, ih, M.linF.1, M.linF.2, M.linF.2, hH_iter (j + 1)]
        have hFι : M.opF (ι.toFun (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩))) = ι.toFun (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩)) := by
          rw [hιF_iter, hιF_iter]; rfl
        rw [hFι]
        funext p; dsimp only [vAdd, vSmul]
        have hcoef1 : ((j + 1 : Nat) : k) * ((a : k) - (j : k)) +
            ((a : k) - (1 + 1) * ((j + 1 : Nat) : k)) =
            ((j + 1 + 1 : Nat) : k) * ((a : k) - ((j + 1 : Nat) : k)) := by
          rw [natCast_succ (j + 1), natCast_succ j]
          generalize (a : k) = A
          generalize (j : k) = J
          simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg, neg_add',
                     one_mul, mul_one]
          ac_rfl
        have hcoef2 : ((j + 1 : Nat) : k) * c + c = ((j + 1 + 1 : Nat) : k) * c := by
          rw [natCast_succ (j + 1), add_mul, one_mul]
        calc ((j + 1 : Nat) : k) * ((a : k) - (j : k)) * iterOp M.opF (j + 1) w p +
              ((j + 1 : Nat) : k) * c * ι.toFun (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩)) p +
              (((a : k) - (1 + 1) * ((j + 1 : Nat) : k)) * iterOp M.opF (j + 1) w p +
                c * ι.toFun (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩)) p)
            = (((j + 1 : Nat) : k) * ((a : k) - (j : k)) + ((a : k) - (1 + 1) * ((j + 1 : Nat) : k))) *
                iterOp M.opF (j + 1) w p +
              (((j + 1 : Nat) : k) * c + c) *
                ι.toFun (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩)) p := by
                simp only [add_mul]; ac_rfl
          _ = _ := by rw [hcoef1, hcoef2]
    -- Show M.opF^(a+1) w = 0
    have hπF_iter : ∀ j u, π.toFun (iterOp M.opF j u) = iterOp (sl2IrrepF k a) j (π.toFun u) := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih => intro u; dsimp only [iterOp]; rw [π.commF, ih]; rfl
    have hFa1 : iterOp M.opF (a + 1) w = fun _ => 0 := by
      have hpi0 : π.toFun (iterOp M.opF (a + 1) w) = fun _ => 0 := by
        rw [hπF_iter, hπw, sl2IrrepF_iter_zero]
      rcases (hexact _).mp hpi0 with ⟨y, hy⟩
      have hHy := hH_iter (a + 1)
      rw [sl2IrrepF_iter_zero, lin_zero ι.lin, vSmul_zero, vAdd_zero, ← hy, ← ι.commH, ← ι.lin.2] at hHy
      have hHy' := hι_inj _ _ hHy
      have hy0 : y = fun _ => 0 := by
        funext r
        have hr := congrFun hHy' r
        dsimp only [sl2IrrepMod, sl2IrrepH, vSmul] at hr
        have hsub : ((1 + 1 : k) * ((a + 1 - r.val : Nat) : k)) * y r = 0 := by
          have h1 : (((a : k) - (1 + 1) * (r.val : k)) -
                     ((a : k) - (1 + 1) * ((a + 1 : Nat) : k))) * y r = 0 := by
            rw [sub_mul, hr, sub_self]
          rw [← h1]; congr 1
          rw [natCast_sub' (by omega : r.val ≤ a + 1), mul_sub]
          simp only [sub_eq_add_neg, neg_add', neg_neg']
          calc (1 + 1 : k) * ((a + 1 : Nat) : k) + -((1 + 1) * (r.val : k))
              = ((a : k) + -((a : k))) + ((1 + 1) * ((a + 1 : Nat) : k) + -((1 + 1) * (r.val : k))) := by
                rw [add_neg_cancel, zero_add]
            _ = (a : k) + -((1 + 1) * (r.val : k)) + (-((a : k)) + (1 + 1) * ((a + 1 : Nat) : k)) := by
                ac_rfl
        rcases mul_eq_zero' hsub with hcoef | hyr
        · exact absurd hcoef (mul_ne_zero' (two_ne_zero hchar) (natCast_ne_zero hchar (by omega)))
        · exact hyr
      rw [← hy, hy0, lin_zero ι.lin]
    -- Deduce c = 0 from E(F^(a+1) w) = 0
    have hc0 : c = 0 := by
      have hE0 := hE_iter a
      rw [hFa1, lin_zero M.linE, sub_self, mul_zero, zero_vSmul, zero_vAdd,
          sl2IrrepF_iter_basis0 a a (by omega), ι.lin.2, vSmul_smul, ← ι.lin.2] at hE0
      have h0 : ι.toFun (fun _ => 0) = ι.toFun (vSmul (((a + 1 : Nat) : k) * c * ((natFact a : Nat) : k)) (vBasis ⟨a, by omega⟩)) := by
        rw [lin_zero ι.lin]; exact hE0
      have h1 := hι_inj _ _ h0
      have h2 := congrFun h1 ⟨a, by omega⟩
      dsimp only [vSmul, vBasis] at h2
      rw [if_pos rfl, mul_one] at h2
      rcases mul_eq_zero' h2.symm with hac | hfact
      · rcases mul_eq_zero' hac with ha1 | hc
        · exact absurd ha1 (hchar a)
        · exact hc
      · exact absurd hfact (natFact_cast_ne_zero hchar a)
    -- Construct splitting s(v) = ∑_{r=0}^a (v r / r!) • F^r w
    let basisImg : Fin (a + 1) → Fin m → k :=
      fun r => vSmul (((natFact r.val : Nat) : k)⁻¹) (iterOp M.opF r.val w)
    let sFun : (Fin (a + 1) → k) → (Fin m → k) :=
      fun v => vFinSum (fun r => vSmul (v r) (basisImg r))
    have hsLin : IsKLinear sFun := lin_vBasis_comb basisImg
    have hsBasis : ∀ r : Fin (a + 1), sFun (vBasis r) = basisImg r :=
      lin_vBasis_comb_basis basisImg
    refine ⟨⟨sFun, hsLin, ?_, ?_, ?_⟩, ?_⟩
    · -- commE
      apply lin_ext_basis (comp_lin (sl2IrrepE_lin a) hsLin) (comp_lin hsLin M.linE)
      intro r
      rw [sl2IrrepE_basis, hsBasis r]; dsimp only [basisImg]
      by_cases hr : 0 < r.val
      · rw [dif_pos hr, hsLin.2, hsBasis ⟨r.val - 1, by omega⟩, M.linE.2]
        dsimp only [basisImg]
        have hr_eq : r.val = (r.val - 1) + 1 := by omega
        have hEr := hE_iter (r.val - 1)
        rw [hc0, mul_zero, zero_vSmul, vAdd_zero] at hEr
        rw [← hr_eq] at hEr
        rw [hEr, vSmul_smul, vSmul_smul]
        congr 1
        have hfactN : natFact r.val = r.val * natFact (r.val - 1) := by
          cases hrv : r.val with
          | zero => omega
          | succ m => dsimp only [natFact]; rw [Nat.succ_sub_one]
        have hfact : ((natFact r.val : Nat) : k) = ((r.val : Nat) : k) * ((natFact (r.val - 1) : Nat) : k) := by
          rw [hfactN, natCast_mul']
        have hsub : ((a - r.val + 1 : Nat) : k) = ((a : Nat) : k) - ((r.val - 1 : Nat) : k) := by
          have : a - r.val + 1 = a - (r.val - 1) := by omega
          rw [this, natCast_sub' (by omega)]
        rw [← hsub]
        have hne1 : ((natFact (r.val - 1) : Nat) : k) ≠ 0 := natFact_cast_ne_zero hchar _
        have hne2 : ((r.val : Nat) : k) ≠ 0 := natCast_ne_zero hchar hr
        have hinv : (((natFact r.val : Nat) : k))⁻¹ =
            ((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹ := by
          have h1 : (((natFact r.val : Nat) : k)) *
              (((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹) = 1 := by
            rw [hfact]
            calc ((r.val : k) * (natFact (r.val - 1) : k)) *
                  ((r.val : k)⁻¹ * (natFact (r.val - 1) : k)⁻¹)
                = ((r.val : k) * (r.val : k)⁻¹) *
                  ((natFact (r.val - 1) : k) * (natFact (r.val - 1) : k)⁻¹) := by ac_rfl
              _ = 1 * 1 := by rw [mul_inv_cancel₀ hne2, mul_inv_cancel₀ hne1]
              _ = 1 := one_mul 1
          calc (((natFact r.val : Nat) : k))⁻¹
              = (((natFact r.val : Nat) : k))⁻¹ * 1 := (mul_one _).symm
            _ = (((natFact r.val : Nat) : k))⁻¹ *
                  (((natFact r.val : Nat) : k) * (((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹)) := by
                rw [h1]
            _ = _ := by rw [← mul_assoc, inv_mul_cancel₀' (natFact_cast_ne_zero hchar r.val), one_mul]
        rw [hinv]
        calc ((a - r.val + 1 : Nat) : k) * ((natFact (r.val - 1) : Nat) : k)⁻¹
            = 1 * (((a - r.val + 1 : Nat) : k) * ((natFact (r.val - 1) : Nat) : k)⁻¹) := (one_mul _).symm
          _ = (((r.val : Nat) : k)⁻¹ * ((r.val : Nat) : k)) *
                (((a - r.val + 1 : Nat) : k) * ((natFact (r.val - 1) : Nat) : k)⁻¹) := by
              rw [inv_mul_cancel₀' hne2]
          _ = (((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹) *
                (((r.val : Nat) : k) * ((a - r.val + 1 : Nat) : k)) := by ac_rfl
      · rw [dif_neg hr, lin_zero hsLin]
        have hr0 : r.val = 0 := by omega
        rw [hr0]; dsimp only [iterOp]; rw [M.linE.2, hEw, vSmul_zero]
    · -- commF
      apply lin_ext_basis (comp_lin (sl2IrrepF_lin a) hsLin) (comp_lin hsLin M.linF)
      intro r
      rw [sl2IrrepF_basis, hsBasis r]; dsimp only [basisImg]
      by_cases hr : r.val + 1 < a + 1
      · rw [dif_pos hr, hsLin.2, hsBasis ⟨r.val + 1, hr⟩, M.linF.2]
        dsimp only [basisImg, iterOp]
        rw [vSmul_smul]; congr 1
        dsimp only [natFact]; rw [natCast_mul']
        have hne1 : ((r.val + 1 : Nat) : k) ≠ 0 := hchar r.val
        have hne2 : ((natFact r.val : Nat) : k) ≠ 0 := natFact_cast_ne_zero hchar r.val
        have hinv : (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k))⁻¹ =
            ((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹ := by
          have h1 : (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k)) *
              (((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹) = 1 := by
            calc (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k)) *
                  (((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹)
                = (((r.val + 1 : Nat) : k) * ((r.val + 1 : Nat) : k)⁻¹) *
                  (((natFact r.val : Nat) : k) * ((natFact r.val : Nat) : k)⁻¹) := by ac_rfl
              _ = 1 * 1 := by rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2]
              _ = 1 := one_mul 1
          calc (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k))⁻¹
              = _ * 1 := (mul_one _).symm
            _ = _ * ((((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k)) *
                  (((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹)) := by rw [h1]
            _ = _ := by rw [← mul_assoc, inv_mul_cancel₀' (mul_ne_zero' hne1 hne2), one_mul]
        rw [hinv, ← mul_assoc, mul_inv_cancel₀ hne1, one_mul]
      · rw [dif_neg hr, lin_zero hsLin]
        have hra : r.val = a := by omega
        rw [hra, M.linF.2]
        change (fun _ => 0) = vSmul _ (iterOp M.opF (a + 1) w)
        rw [hFa1, vSmul_zero]
    · -- commH
      apply lin_ext_basis (comp_lin (sl2IrrepH_lin a) hsLin) (comp_lin hsLin M.linH)
      intro r
      rw [sl2IrrepH_basis, hsLin.2, hsBasis r]; dsimp only [basisImg]
      rw [M.linH.2, hH_iter r.val, hc0, zero_vSmul, vAdd_zero, vSmul_smul, vSmul_smul, mul_comm]
    · -- π (s v) = v
      apply lin_ext_basis (comp_lin hsLin π.lin) id_lin
      intro r
      rw [hsBasis r]; dsimp only [basisImg]
      rw [π.lin.2, hπF_iter, hπw, sl2IrrepF_iter_basis0 a r.val r.isLt, vSmul_smul,
          inv_mul_cancel₀' (natFact_cast_ne_zero hchar r.val), one_vSmul]

end ClassicalSl2


/-!
## 2. Lusztig Frobenius Pullback L(2a), Steinberg Simples L(2a+1), and Part 1
-/

section LusztigModulesAndPart1

variable {k : Type} [Field k]

/-- Construction of L(2a) = Fr*(V(a)) in the K² = 1 block. -/
private def frobPullbackMod (ζ : k) (a : Nat) : LusMod k ζ (a + 1) where
  opE := fun _ _ => 0
  opF := fun _ _ => 0
  opE2 := sl2IrrepE k a
  opF2 := sl2IrrepF k a
  opK := fun v => vSmul (altSign a) v
  opKinv := fun v => vSmul (altSign a) v
  opH := sl2IrrepH k a
  linE := ⟨fun _ _ => (vAdd_zero _).symm, fun _ _ => (vSmul_zero _).symm⟩
  linF := ⟨fun _ _ => (vAdd_zero _).symm, fun _ _ => (vSmul_zero _).symm⟩
  linE2 := sl2IrrepE_lin a
  linF2 := sl2IrrepF_lin a
  linK := smul_lin (altSign a) id_lin
  linKinv := smul_lin (altSign a) id_lin
  linH := sl2IrrepH_lin a
  rel_KKinv := fun v => by rw [vSmul_smul, altSign_sq, one_vSmul]
  rel_KinvK := fun v => by rw [vSmul_smul, altSign_sq, one_vSmul]
  rel_K4 := fun v => by rw [vSmul_smul, altSign_sq, one_vSmul, vSmul_smul, altSign_sq, one_vSmul]
  rel_E_sq := fun _ => rfl
  rel_F_sq := fun _ => rfl
  rel_KE := fun _ => by rw [vSmul_zero, vSmul_zero]
  rel_KF := fun _ => by rw [vSmul_zero, vSmul_zero]
  rel_KE2 := fun v => ((sl2IrrepE_lin a).2 (altSign a) v).symm
  rel_KF2 := fun v => ((sl2IrrepF_lin a).2 (altSign a) v).symm
  rel_EF := fun v => by funext p; dsimp only [vSmul, vSub]; rw [sub_self, mul_zero, sub_self]
  rel_E2E := fun _ => lin_zero (sl2IrrepE_lin a)
  rel_F2F := fun _ => lin_zero (sl2IrrepF_lin a)
  rel_E2F := fun _ => by funext p; dsimp only [vSmul, vSub, vAdd]; rw [lin_zero (sl2IrrepE_lin a), sub_self, mul_zero, mul_zero, add_zero, mul_zero]
  rel_F2E := fun _ => by rw [lin_zero (sl2IrrepF_lin a), vSub_self, vSmul_zero, vAdd_zero]
  rel_H_def := fun v => by rw [vSmul_smul, altSign_sq, one_vSmul, sl2Irrep_rel_EF]
  rel_HE2 := sl2Irrep_rel_HE a
  rel_HF2 := sl2Irrep_rel_HF a
  rel_HE := fun _ => by rw [lin_zero (sl2IrrepH_lin a), vSub_self, vSmul_zero, vSmul_zero, vSmul_zero, vAdd_zero]
  rel_HF := fun _ => by rw [lin_zero (sl2IrrepH_lin a), vSub_self, vSmul_zero, vSmul_zero, vSmul_zero, vAdd_zero, vSmul_zero]

private lemma frobPullbackMod_spec (ζ : k) (a : Nat) :
    IsFrobPullback a (frobPullbackMod (k := k) ζ a) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

-- Linearity lemmas for Steinberg operators
private lemma stOpE_lin (a : Nat) : IsKLinear (stOpE (k := k) a) := by
  constructor
  · intro u v; funext p; dsimp only [stOpE, vAdd]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  · intro c v; funext p; dsimp only [stOpE, vSmul]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, mul_zero]

private lemma stOpF_lin (a : Nat) : IsKLinear (stOpF (k := k) a) := by
  constructor
  · intro u v; funext p; dsimp only [stOpF, vAdd]
    by_cases h : a + 1 ≤ p.val
    · rw [dif_pos h, dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  · intro c v; funext p; dsimp only [stOpF, vSmul]
    by_cases h : a + 1 ≤ p.val
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, mul_zero]

private lemma stOpE2_lin (a : Nat) : IsKLinear (stOpE2 (k := k) a) := by
  constructor
  · intro u v; funext p; dsimp only [stOpE2, vAdd]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]
      exact congrFun ((sl2IrrepE_lin a).1 (fun r => u ⟨r.val, by omega⟩) (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
    · rw [dif_neg h, dif_neg h, dif_neg h]
      exact congrFun ((sl2IrrepE_lin a).1 (fun r => u ⟨a + 1 + r.val, by omega⟩) (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩
  · intro c v; funext p; dsimp only [stOpE2, vSmul]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h]
      exact congrFun ((sl2IrrepE_lin a).2 c (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
    · rw [dif_neg h, dif_neg h]
      exact congrFun ((sl2IrrepE_lin a).2 c (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩

private lemma stOpF2_lin (a : Nat) : IsKLinear (stOpF2 (k := k) a) := by
  constructor
  · intro u v; funext p; dsimp only [stOpF2, vAdd]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]
      have h1 := congrFun ((sl2IrrepF_lin a).1 (fun r => u ⟨r.val, by omega⟩) (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
      dsimp only [vAdd] at h1; exact (congrArg (fun x => -x) h1).trans (neg_add' _ _)
    · rw [dif_neg h, dif_neg h, dif_neg h]
      have h1 := congrFun ((sl2IrrepF_lin a).1 (fun r => u ⟨a + 1 + r.val, by omega⟩) (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩
      dsimp only [vAdd] at h1; exact (congrArg (fun x => -x) h1).trans (neg_add' _ _)
  · intro c v; funext p; dsimp only [stOpF2, vSmul]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h]
      have h1 := congrFun ((sl2IrrepF_lin a).2 c (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
      dsimp only [vSmul] at h1; exact (congrArg (fun x => -x) h1).trans (mul_neg _ _).symm
    · rw [dif_neg h, dif_neg h]
      have h1 := congrFun ((sl2IrrepF_lin a).2 c (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩
      dsimp only [vSmul] at h1; exact (congrArg (fun x => -x) h1).trans (mul_neg _ _).symm

private lemma stOpK_lin (ζ : k) (a : Nat) : IsKLinear (stOpK ζ a) := by
  constructor
  · intro u v; funext p; dsimp only [stOpK, vAdd]; exact mul_add _ _ _
  · intro c v; funext p; dsimp only [stOpK, vSmul]; ac_rfl

private lemma stOpKinv_lin (ζ : k) (a : Nat) : IsKLinear (stOpKinv ζ a) := by
  constructor
  · intro u v; funext p; dsimp only [stOpKinv, vAdd]; exact mul_add _ _ _
  · intro c v; funext p; dsimp only [stOpKinv, vSmul]; ac_rfl

private lemma stOpH_lin (a : Nat) : IsKLinear (stOpH (k := k) a) := by
  constructor
  · intro u v; funext p; dsimp only [stOpH, vAdd]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]
      exact congrFun ((sl2IrrepH_lin a).1 (fun r => u ⟨r.val, by omega⟩) (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
    · rw [dif_neg h, dif_neg h, dif_neg h]
      exact congrFun ((sl2IrrepH_lin a).1 (fun r => u ⟨a + 1 + r.val, by omega⟩) (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩
  · intro c v; funext p; dsimp only [stOpH, vSmul]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h]
      exact congrFun ((sl2IrrepH_lin a).2 c (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
    · rw [dif_neg h, dif_neg h]
      exact congrFun ((sl2IrrepH_lin a).2 c (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩

/-- Construction of the Steinberg simple module L(2a+1) = L(1) ⊗ Fr*(V(a)) in the K² = -1 block. -/
private def steinbergMod {ζ : k} (hζ : ζ * ζ = -1) (a : Nat) : LusMod k ζ (2 * (a + 1)) where
  opE := stOpE a
  opF := stOpF a
  opE2 := stOpE2 a
  opF2 := stOpF2 a
  opK := stOpK ζ a
  opKinv := stOpKinv ζ a
  opH := stOpH a
  linE := stOpE_lin a
  linF := stOpF_lin a
  linE2 := stOpE2_lin a
  linF2 := stOpF2_lin a
  linK := stOpK_lin ζ a
  linKinv := stOpKinv_lin ζ a
  linH := stOpH_lin a
  rel_KKinv := fun v => by
    funext p; dsimp only [stOpK, stOpKinv]
    by_cases h : p.val < a + 1
    · rw [if_pos h, if_pos h, ← mul_assoc, mul_neg, hζ, neg_neg', one_mul]
    · rw [if_neg h, if_neg h, ← mul_assoc, neg_mul, hζ, neg_neg', one_mul]
  rel_KinvK := fun v => by
    funext p; dsimp only [stOpK, stOpKinv]
    by_cases h : p.val < a + 1
    · rw [if_pos h, if_pos h, ← mul_assoc, neg_mul, hζ, neg_neg', one_mul]
    · rw [if_neg h, if_neg h, ← mul_assoc, mul_neg, hζ, neg_neg', one_mul]
  rel_K4 := fun v => by
    funext p; dsimp only [stOpK]
    by_cases h : p.val < a + 1
    · rw [if_pos h, ← mul_assoc, ← mul_assoc, hζ, neg_one_mul, ← mul_assoc, neg_mul, hζ, neg_neg', one_mul]
    · rw [if_neg h, ← mul_assoc, ← mul_assoc, neg_mul_neg, hζ, neg_one_mul, ← mul_assoc, neg_mul, neg_mul_neg, hζ, neg_neg', one_mul]
  rel_E_sq := fun v => by
    funext p; dsimp only [stOpE]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_neg (by omega)]
    · rw [dif_neg h]
  rel_F_sq := fun v => by
    funext p; dsimp only [stOpF]
    by_cases h : a + 1 ≤ p.val
    · rw [dif_pos h, dif_neg (by omega)]
    · rw [dif_neg h]
  rel_KE := fun v => by
    funext p; dsimp only [stOpK, stOpE, vSmul]
    by_cases h : p.val < a + 1
    · rw [if_pos h, dif_pos h, dif_pos h, if_neg (by omega), neg_one_mul, neg_mul, neg_neg']
    · rw [dif_neg h, dif_neg h, mul_zero, mul_zero]
  rel_KF := fun v => by
    funext p; dsimp only [stOpK, stOpF, vSmul]
    by_cases h : a + 1 ≤ p.val
    · rw [if_neg (by omega), dif_pos h, dif_pos h, if_pos (by omega), neg_one_mul, neg_mul]
    · rw [dif_neg h, dif_neg h, mul_zero, mul_zero]
  rel_KE2 := fun v => by
    funext p; dsimp only [stOpK, stOpE2]
    by_cases h : p.val < a + 1
    · rw [if_pos h, dif_pos h, dif_pos h]
      have h1 : (fun r : Fin (a + 1) => (if (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then ζ else -ζ) * v ⟨r.val, by omega⟩) =
          vSmul ζ (fun r : Fin (a + 1) => v ⟨r.val, by omega⟩) := by
        funext r; dsimp only [vSmul]; rw [if_pos r.isLt]
      rw [h1, (sl2IrrepE_lin a).2]; rfl
    · rw [if_neg h, dif_neg h, dif_neg h]
      have h1 : (fun r : Fin (a + 1) => (if (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then ζ else -ζ) * v ⟨a + 1 + r.val, by omega⟩) =
          vSmul (-ζ) (fun r : Fin (a + 1) => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; dsimp only [vSmul]; rw [if_neg (by omega)]
      rw [h1, (sl2IrrepE_lin a).2]; rfl
  rel_KF2 := fun v => by
    funext p; dsimp only [stOpK, stOpF2]
    by_cases h : p.val < a + 1
    · rw [if_pos h, dif_pos h, dif_pos h]
      have h1 : (fun r : Fin (a + 1) => (if (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then ζ else -ζ) * v ⟨r.val, by omega⟩) =
          vSmul ζ (fun r : Fin (a + 1) => v ⟨r.val, by omega⟩) := by
        funext r; dsimp only [vSmul]; rw [if_pos r.isLt]
      rw [h1, (sl2IrrepF_lin a).2]; dsimp only [vSmul]; rw [mul_neg]
    · rw [if_neg h, dif_neg h, dif_neg h]
      have h1 : (fun r : Fin (a + 1) => (if (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then ζ else -ζ) * v ⟨a + 1 + r.val, by omega⟩) =
          vSmul (-ζ) (fun r : Fin (a + 1) => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; dsimp only [vSmul]; rw [if_neg (by omega)]
      rw [h1, (sl2IrrepF_lin a).2]; dsimp only [vSmul]; rw [mul_neg]
  rel_EF := fun v => by
    funext p; dsimp only [vSmul, vSub, stOpE, stOpF, stOpK, stOpKinv]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos (by omega), dif_neg (by omega), if_pos h, if_pos h]
      have heq : (⟨a + 1 + p.val - (a + 1), by omega⟩ : Fin (2 * (a + 1))) = p := Fin.ext (by dsimp only; omega)
      rw [heq, sub_zero', sub_eq_add_neg, neg_mul, neg_neg', ← add_mul, add_mul, one_mul]
    · rw [dif_neg h, dif_pos (by omega), dif_pos (by omega), if_neg h, if_neg h]
      have heq : (⟨a + 1 + (p.val - (a + 1)), by omega⟩ : Fin (2 * (a + 1))) = p := Fin.ext (by dsimp only; omega)
      rw [heq, zero_sub, mul_neg, sub_eq_add_neg, neg_mul, ← neg_add', ← add_mul, add_mul, one_mul]
  rel_E2E := fun v => by
    funext p; dsimp only [stOpE2, stOpE]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_neg (by omega)]
      have h1 : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then v ⟨a + 1 + r.val, by omega⟩ else 0) =
          (fun r : Fin (a + 1) => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; rw [dif_pos r.isLt]
      rw [h1]
      have heq : (⟨a + 1 + p.val - (a + 1), by omega⟩ : Fin (a + 1)) = ⟨p.val, h⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]
    · rw [dif_neg h, dif_neg h]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 + r.val < a + 1 then v ⟨a + 1 + (a + 1 + r.val), by omega⟩ else 0) =
          fun _ => 0 := by
        funext r; rw [dif_neg (by omega)]
      rw [h1, lin_zero (sl2IrrepE_lin a)]
  rel_F2F := fun v => by
    funext p; dsimp only [stOpF2, stOpF]
    by_cases h : a + 1 ≤ p.val
    · rw [dif_neg (by omega), dif_pos h, dif_pos (by omega)]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 ≤ (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val then v ⟨a + 1 + r.val - (a + 1), by omega⟩ else 0) =
          (fun r : Fin (a + 1) => v ⟨r.val, by omega⟩) := by
        funext r; rw [dif_pos (by (try dsimp only); omega)]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      rw [h1]
    · rw [dif_pos (by omega), dif_neg h]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 ≤ (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val then v ⟨r.val - (a + 1), by omega⟩ else 0) =
          fun _ => 0 := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]
      rw [h1, lin_zero (sl2IrrepF_lin a), neg_zero]
  rel_E2F := fun v => by
    funext p; dsimp only [vSmul, vSub, vAdd, stOpE2, stOpF, stOpK, stOpKinv, stOpE]
    have hRHS : (if p.val < a + 1 then ζ else -ζ) * (if h : p.val < a + 1 then v ⟨a + 1 + p.val, by omega⟩ else 0) +
        (if p.val < a + 1 then -ζ else ζ) * (if h : p.val < a + 1 then v ⟨a + 1 + p.val, by omega⟩ else 0) = 0 := by
      rw [← add_mul]
      by_cases h : p.val < a + 1
      · rw [if_pos h, if_pos h, add_neg_cancel, zero_mul]
      · rw [if_neg h, if_neg h, neg_add_cancel, zero_mul]
    rw [hRHS, mul_zero]
    by_cases h : a + 1 ≤ p.val
    · rw [dif_neg (by omega), dif_pos h, dif_pos (by omega)]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 ≤ (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val then v ⟨a + 1 + r.val - (a + 1), by omega⟩ else 0) =
          (fun r : Fin (a + 1) => v ⟨r.val, by omega⟩) := by
        funext r; rw [dif_pos (by (try dsimp only); omega)]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      rw [h1, sub_self, mul_zero]
    · rw [dif_pos (by omega), dif_neg h]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 ≤ (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val then v ⟨r.val - (a + 1), by omega⟩ else 0) =
          fun _ => 0 := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]
      rw [h1, lin_zero (sl2IrrepE_lin a), sub_self, mul_zero]
  rel_F2E := fun v => by
    funext p; dsimp only [vSmul, vSub, vAdd, stOpF2, stOpE, stOpK, stOpKinv, stOpF]
    have hRHS : (if h : a + 1 ≤ p.val then (if (⟨p.val - (a + 1), by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then ζ else -ζ) * v ⟨p.val - (a + 1), by omega⟩ else 0) +
        (if h : a + 1 ≤ p.val then (if (⟨p.val - (a + 1), by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then -ζ else ζ) * v ⟨p.val - (a + 1), by omega⟩ else 0) = 0 := by
      by_cases h : a + 1 ≤ p.val
      · rw [dif_pos h, dif_pos h, ← add_mul, if_pos (by (try dsimp only); omega), if_pos (by (try dsimp only); omega), add_neg_cancel, zero_mul]
      · rw [dif_neg h, dif_neg h, add_zero]
    rw [hRHS]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_neg (by omega)]
      have h1 : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then v ⟨a + 1 + r.val, by omega⟩ else 0) =
          (fun r : Fin (a + 1) => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; rw [dif_pos r.isLt]
      rw [h1]
      have heq : (⟨a + 1 + p.val - (a + 1), by omega⟩ : Fin (a + 1)) = ⟨p.val, h⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, sub_self, mul_zero]
    · rw [dif_neg h, dif_neg h]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 + r.val < a + 1 then v ⟨a + 1 + (a + 1 + r.val), by omega⟩ else 0) =
          fun _ => 0 := by
        funext r; rw [dif_neg (by omega)]
      rw [h1, lin_zero (sl2IrrepF_lin a), neg_zero, sub_self, mul_zero]
  rel_H_def := fun v => by
    funext p; dsimp only [stOpH, stOpK, vSub, stOpE2, stOpF2]
    have hK2 : ∀ x : k, (if p.val < a + 1 then ζ else -ζ) * ((if p.val < a + 1 then ζ else -ζ) * x) = -x := by
      intro x; rw [← mul_assoc]
      by_cases h : p.val < a + 1
      · rw [if_pos h, hζ, neg_one_mul]
      · rw [if_neg h, neg_mul_neg, hζ, neg_one_mul]
    rw [hK2]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]
      have hF : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            -(sl2IrrepF k a (fun r' => v ⟨r'.val, by omega⟩) ⟨r.val, h1⟩) else
            -(sl2IrrepF k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨r.val - (a + 1), by omega⟩)) =
          vSmul (-1) (sl2IrrepF k a (fun r => v ⟨r.val, by omega⟩)) := by
        funext r; rw [dif_pos r.isLt]; dsimp only [vSmul]; rw [neg_one_mul]
      have hE : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepE k a (fun r' => v ⟨r'.val, by omega⟩) ⟨r.val, h1⟩ else
            sl2IrrepE k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨r.val - (a + 1), by omega⟩) =
          sl2IrrepE k a (fun r => v ⟨r.val, by omega⟩) := by
        funext r; rw [dif_pos r.isLt]
      rw [hF, hE, (sl2IrrepE_lin a).2]
      dsimp only [vSmul]
      rw [neg_one_mul, sub_eq_add_neg, neg_neg', neg_add', neg_neg', ← sub_eq_add_neg]
      exact (congrFun (sl2Irrep_rel_EF a (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩).symm
    · rw [dif_neg h, dif_neg h, dif_neg h]
      have hF : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            -(sl2IrrepF k a (fun r' => v ⟨r'.val, by omega⟩) ⟨a + 1 + r.val, h1⟩) else
            -(sl2IrrepF k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨a + 1 + r.val - (a + 1), by omega⟩)) =
          vSmul (-1) (sl2IrrepF k a (fun r => v ⟨a + 1 + r.val, by omega⟩)) := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]; dsimp only [vSmul]; rw [neg_one_mul]
        congr 2; exact Fin.ext (by dsimp only; omega)
      have hE : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepE k a (fun r' => v ⟨r'.val, by omega⟩) ⟨a + 1 + r.val, h1⟩ else
            sl2IrrepE k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨a + 1 + r.val - (a + 1), by omega⟩) =
          sl2IrrepE k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hF, hE, (sl2IrrepE_lin a).2]
      dsimp only [vSmul]
      rw [neg_one_mul, sub_eq_add_neg, neg_neg', neg_add', neg_neg', ← sub_eq_add_neg]
      exact (congrFun (sl2Irrep_rel_EF a (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩).symm
  rel_HE2 := fun v => by
    funext p; dsimp only [vSub, vSmul, stOpH, stOpE2]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]
      have hE : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepE k a (fun r' => v ⟨r'.val, by omega⟩) ⟨r.val, h1⟩ else
            sl2IrrepE k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨r.val - (a + 1), by omega⟩) =
          sl2IrrepE k a (fun r => v ⟨r.val, by omega⟩) := by funext r; rw [dif_pos r.isLt]
      have hH : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepH k a (fun r' => v ⟨r'.val, by omega⟩) ⟨r.val, h1⟩ else
            sl2IrrepH k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨r.val - (a + 1), by omega⟩) =
          sl2IrrepH k a (fun r => v ⟨r.val, by omega⟩) := by funext r; rw [dif_pos r.isLt]
      rw [hE, hH]
      exact congrFun (sl2Irrep_rel_HE a (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
    · rw [dif_neg h, dif_neg h, dif_neg h]
      have hE : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepE k a (fun r' => v ⟨r'.val, by omega⟩) ⟨a + 1 + r.val, h1⟩ else
            sl2IrrepE k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨a + 1 + r.val - (a + 1), by omega⟩) =
          sl2IrrepE k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      have hH : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepH k a (fun r' => v ⟨r'.val, by omega⟩) ⟨a + 1 + r.val, h1⟩ else
            sl2IrrepH k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨a + 1 + r.val - (a + 1), by omega⟩) =
          sl2IrrepH k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hE, hH]
      exact congrFun (sl2Irrep_rel_HE a (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩
  rel_HF2 := fun v => by
    funext p; dsimp only [vSub, vSmul, stOpH, stOpF2]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]
      have hF : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            -(sl2IrrepF k a (fun r' => v ⟨r'.val, by omega⟩) ⟨r.val, h1⟩) else
            -(sl2IrrepF k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨r.val - (a + 1), by omega⟩)) =
          vSmul (-1) (sl2IrrepF k a (fun r => v ⟨r.val, by omega⟩)) := by
        funext r; rw [dif_pos r.isLt]; dsimp only [vSmul]; rw [neg_one_mul]
      have hH : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepH k a (fun r' => v ⟨r'.val, by omega⟩) ⟨r.val, h1⟩ else
            sl2IrrepH k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨r.val - (a + 1), by omega⟩) =
          sl2IrrepH k a (fun r => v ⟨r.val, by omega⟩) := by funext r; rw [dif_pos r.isLt]
      rw [hF, hH, (sl2IrrepH_lin a).2]; dsimp only [vSmul]
      rw [neg_one_mul, sub_eq_add_neg, neg_neg', mul_neg]
      have h1 := congrFun (sl2Irrep_rel_HF a (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
      dsimp only [vSub, vSmul] at h1
      have h2 := congrArg (fun x => -x) h1
      rw [sub_eq_add_neg, neg_add', neg_neg'] at h2
      exact h2
    · rw [dif_neg h, dif_neg h, dif_neg h]
      have hF : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            -(sl2IrrepF k a (fun r' => v ⟨r'.val, by omega⟩) ⟨a + 1 + r.val, h1⟩) else
            -(sl2IrrepF k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨a + 1 + r.val - (a + 1), by omega⟩)) =
          vSmul (-1) (sl2IrrepF k a (fun r => v ⟨a + 1 + r.val, by omega⟩)) := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]; dsimp only [vSmul]; rw [neg_one_mul]
        congr 2; exact Fin.ext (by dsimp only; omega)
      have hH : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then
            sl2IrrepH k a (fun r' => v ⟨r'.val, by omega⟩) ⟨a + 1 + r.val, h1⟩ else
            sl2IrrepH k a (fun r' => v ⟨a + 1 + r'.val, by omega⟩) ⟨a + 1 + r.val - (a + 1), by omega⟩) =
          sl2IrrepH k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
        funext r; rw [dif_neg (by (try dsimp only); omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hF, hH, (sl2IrrepH_lin a).2]; dsimp only [vSmul]
      rw [neg_one_mul, sub_eq_add_neg, neg_neg', mul_neg]
      have h1 := congrFun (sl2Irrep_rel_HF a (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩
      dsimp only [vSub, vSmul] at h1
      have h2 := congrArg (fun x => -x) h1
      rw [sub_eq_add_neg, neg_add', neg_neg'] at h2
      exact h2
  rel_HE := fun v => by
    funext p; dsimp only [vSmul, vSub, vAdd, stOpH, stOpE, stOpK]
    have hK2 : ∀ x : k, x + (if p.val < a + 1 then ζ else -ζ) * ((if p.val < a + 1 then ζ else -ζ) * x) = 0 := by
      intro x; rw [← mul_assoc]
      by_cases h : p.val < a + 1
      · rw [if_pos h, hζ, neg_one_mul, add_neg_cancel]
      · rw [if_neg h, neg_mul_neg, hζ, neg_one_mul, add_neg_cancel]
    rw [hK2]
    by_cases h : p.val < a + 1
    · rw [dif_pos h, dif_pos h, dif_neg (by omega)]
      have h1 : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then v ⟨a + 1 + r.val, by omega⟩ else 0) =
          (fun r : Fin (a + 1) => v ⟨a + 1 + r.val, by omega⟩) := by funext r; rw [dif_pos r.isLt]
      rw [h1]
      have heq : (⟨a + 1 + p.val - (a + 1), by omega⟩ : Fin (a + 1)) = ⟨p.val, h⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, sub_self, mul_zero]
    · rw [dif_neg h, dif_neg h]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 + r.val < a + 1 then v ⟨a + 1 + (a + 1 + r.val), by omega⟩ else 0) =
          fun _ => 0 := by funext r; rw [dif_neg (by omega)]
      rw [h1, lin_zero (sl2IrrepH_lin a), sub_self, mul_zero]
  rel_HF := fun v => by
    funext p; dsimp only [vSmul, vSub, vAdd, stOpH, stOpF, stOpK]
    have hK2 : ∀ x : k, x + (if p.val < a + 1 then ζ else -ζ) * ((if p.val < a + 1 then ζ else -ζ) * x) = 0 := by
      intro x; rw [← mul_assoc]
      by_cases h : p.val < a + 1
      · rw [if_pos h, hζ, neg_one_mul, add_neg_cancel]
      · rw [if_neg h, neg_mul_neg, hζ, neg_one_mul, add_neg_cancel]
    rw [hK2, mul_zero]
    by_cases h : a + 1 ≤ p.val
    · rw [dif_neg (by omega), dif_pos h, dif_pos (by omega)]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 ≤ (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val then v ⟨a + 1 + r.val - (a + 1), by omega⟩ else 0) =
          (fun r : Fin (a + 1) => v ⟨r.val, by omega⟩) := by
        funext r; rw [dif_pos (by (try dsimp only); omega)]; exact congrArg v (Fin.ext (by dsimp only; omega))
      rw [h1, sub_self, mul_zero]
    · rw [dif_pos (by omega), dif_neg h]
      have h1 : (fun r : Fin (a + 1) => if h1 : a + 1 ≤ (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val then v ⟨r.val - (a + 1), by omega⟩ else 0) =
          fun _ => 0 := by funext r; rw [dif_neg (by (try dsimp only); omega)]
      rw [h1, lin_zero (sl2IrrepH_lin a), sub_self, mul_zero]

private lemma steinbergMod_spec {ζ : k} (hζ : ζ * ζ = -1) (a : Nat) :
    IsSteinbergIrrep a (steinbergMod hζ a) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Part 1a: L(2a) is irreducible. -/
private lemma frobPullback_irred (hchar : IsCharZeroField k) (ζ : k) (a : Nat) :
    IsIrredLusMod (frobPullbackMod (k := k) ζ a) := by
  refine ⟨Nat.succ_pos a, fun W hW => ?_⟩
  by_cases hall : ∀ v, W v → v = fun _ => 0
  · exact Or.inl hall
  · right
    have hex : ∃ v, W v ∧ v ≠ fun _ => 0 :=
      Classical.byContradiction fun h => hall fun v hv =>
        Classical.byContradiction fun hne => h ⟨v, hv, hne⟩
    rcases hex with ⟨v, hvW, hvne⟩
    exact sl2Irrep_submod_all hchar a W hW.1 hW.2.1 hW.2.2.1
      hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.1 v hvW hvne

/-- Part 1b: Steinberg simple L(2a+1) is irreducible. -/
private lemma steinberg_irred (hchar : IsCharZeroField k) {ζ : k} (hζ : ζ * ζ = -1) (a : Nat) :
    IsIrredLusMod (steinbergMod hζ a) := by
  refine ⟨by omega, fun W hW => ?_⟩
  by_cases hall : ∀ v, W v → v = fun _ => 0
  · exact Or.inl hall
  · right
    have hex : ∃ v, W v ∧ v ≠ fun _ => 0 :=
      Classical.byContradiction fun h => hall fun v hv =>
        Classical.byContradiction fun hne => h ⟨v, hv, hne⟩
    rcases hex with ⟨v, hvW, hvne⟩
    let emb0 : (Fin (a + 1) → k) → (Fin (2 * (a + 1)) → k) :=
      fun u p => if h : p.val < a + 1 then u ⟨p.val, h⟩ else 0
    let emb1 : (Fin (a + 1) → k) → (Fin (2 * (a + 1)) → k) :=
      fun u p => if h : a + 1 ≤ p.val then u ⟨p.val - (a + 1), by omega⟩ else 0
    have hemb0_proj : ∀ w, vSmul ((1 + 1 : k) * ζ)⁻¹ (vAdd (stOpK ζ a w) (vSmul ζ w)) =
        emb0 (fun r => w ⟨r.val, by omega⟩) := by
      intro w; funext p; dsimp only [vSmul, vAdd, stOpK, emb0]
      have h2ζ : (1 + 1 : k) * ζ ≠ 0 := mul_ne_zero' (two_ne_zero hchar) (ζ_ne_zero hζ)
      by_cases h : p.val < a + 1
      · rw [if_pos h, dif_pos h, ← add_mul, ← mul_assoc]
        have h1 : ((1 + 1 : k) * ζ)⁻¹ * (ζ + ζ) = 1 := by
          have : ζ + ζ = (1 + 1 : k) * ζ := by rw [add_mul, one_mul]
          rw [this, inv_mul_cancel₀' h2ζ]
        rw [h1, one_mul]
      · rw [if_neg h, dif_neg h, ← add_mul, neg_add_cancel, zero_mul, mul_zero]
    have hemb1_proj : ∀ w, vSmul (-((1 + 1 : k) * ζ))⁻¹ (vAdd (stOpK ζ a w) (vSmul (-ζ) w)) =
        emb1 (fun r => w ⟨a + 1 + r.val, by omega⟩) := by
      intro w; funext p; dsimp only [vSmul, vAdd, stOpK, emb1]
      have h2ζ : -((1 + 1 : k) * ζ) ≠ 0 := neg_ne_zero' (mul_ne_zero' (two_ne_zero hchar) (ζ_ne_zero hζ))
      by_cases h : a + 1 ≤ p.val
      · rw [if_neg (by omega), dif_pos h, ← add_mul, ← mul_assoc]
        have h1 : (-((1 + 1 : k) * ζ))⁻¹ * (-ζ + -ζ) = 1 := by
          have : -ζ + -ζ = -((1 + 1 : k) * ζ) := by rw [add_mul, one_mul, neg_add']
          rw [this, inv_mul_cancel₀' h2ζ]
        rw [h1, one_mul]
        exact congrArg w (Fin.ext (by dsimp only; omega))
      · rw [if_pos (by omega), dif_neg h, ← add_mul, add_neg_cancel, zero_mul, mul_zero]
    have hW_emb0_of_W : ∀ w, W w → W (emb0 (fun r => w ⟨r.val, by omega⟩)) := by
      intro w hw; rw [← hemb0_proj w]
      exact hW.2.2.1 _ _ (hW.2.1 _ _ (hW.2.2.2.2.2.2.2.1 w hw) (hW.2.2.1 ζ w hw))
    have hW_emb1_of_W : ∀ w, W w → W (emb1 (fun r => w ⟨a + 1 + r.val, by omega⟩)) := by
      intro w hw; rw [← hemb1_proj w]
      exact hW.2.2.1 _ _ (hW.2.1 _ _ (hW.2.2.2.2.2.2.2.1 w hw) (hW.2.2.1 (-ζ) w hw))
    have hF_emb0 : ∀ u, stOpF a (emb0 u) = emb1 u := by
      intro u; funext p; dsimp only [stOpF, emb0, emb1]
      by_cases h : a + 1 ≤ p.val
      · rw [dif_pos h, dif_pos h, dif_pos (by omega)]
      · rw [dif_neg h, dif_neg h]
    have hE_emb1 : ∀ u, stOpE a (emb1 u) = emb0 u := by
      intro u; funext p; dsimp only [stOpE, emb0, emb1]
      by_cases h : p.val < a + 1
      · rw [dif_pos h, dif_pos h, dif_pos (by omega)]
        exact congrArg u (Fin.ext (by dsimp only; omega))
      · rw [dif_neg h, dif_neg h]
    let W0 : (Fin (a + 1) → k) → Prop := fun u => W (emb0 u)
    have hW0_zero : W0 (fun _ => 0) := by
      have : emb0 (fun _ => 0) = fun _ => 0 := by funext p; dsimp only [emb0]; split <;> rfl
      dsimp only [W0]; rw [this]; exact hW.1
    have hW0_add : ∀ u1 u2, W0 u1 → W0 u2 → W0 (vAdd u1 u2) := by
      intro u1 u2 h1 h2; dsimp only [W0]
      have : emb0 (vAdd u1 u2) = vAdd (emb0 u1) (emb0 u2) := by
        funext p; dsimp only [emb0, vAdd]; by_cases h : p.val < a + 1
        · rw [dif_pos h, dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      rw [this]; exact hW.2.1 _ _ h1 h2
    have hW0_smul : ∀ c u, W0 u → W0 (vSmul c u) := by
      intro c u h1; dsimp only [W0]
      have : emb0 (vSmul c u) = vSmul c (emb0 u) := by
        funext p; dsimp only [emb0, vSmul]; by_cases h : p.val < a + 1
        · rw [dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h, mul_zero]
      rw [this]; exact hW.2.2.1 c _ h1
    have hW0_E : ∀ u, W0 u → W0 (sl2IrrepE k a u) := by
      intro u hu; dsimp only [W0]
      have : emb0 (sl2IrrepE k a u) = stOpE2 a (emb0 u) := by
        funext p; dsimp only [emb0, stOpE2]
        by_cases h : p.val < a + 1
        · rw [dif_pos h, dif_pos h]
          have h1 : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r.val, h1⟩ else 0) = u := by
            funext r; rw [dif_pos r.isLt]
          rw [h1]
        · rw [dif_neg h, dif_neg h]
          have h1 : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r.val, h1⟩ else 0) = fun _ => 0 := by
            funext r; rw [dif_neg (by (try dsimp only); omega)]
          rw [h1, lin_zero (sl2IrrepE_lin a)]
      rw [this]; exact hW.2.2.2.2.2.1 _ hu
    have hW0_F : ∀ u, W0 u → W0 (sl2IrrepF k a u) := by
      intro u hu; dsimp only [W0]
      have : emb0 (sl2IrrepF k a u) = vSmul (-1) (stOpF2 a (emb0 u)) := by
        funext p; dsimp only [emb0, stOpF2, vSmul]
        by_cases h : p.val < a + 1
        · rw [dif_pos h, dif_pos h, neg_one_mul, neg_neg']
          have h1 : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r.val, h1⟩ else 0) = u := by
            funext r; rw [dif_pos r.isLt]
          rw [h1]
        · rw [dif_neg h, dif_neg h]
          have h1 : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r.val, h1⟩ else 0) = fun _ => 0 := by
            funext r; rw [dif_neg (by (try dsimp only); omega)]
          rw [h1, lin_zero (sl2IrrepF_lin a), neg_zero, mul_zero]
      rw [this]; exact hW.2.2.1 (-1) _ (hW.2.2.2.2.2.2.1 _ hu)
    -- Extract a nonzero element of W0 from v ≠ 0
    have hW0_ne : ∃ u, W0 u ∧ u ≠ fun _ => 0 := by
      by_cases h0 : (fun r : Fin (a + 1) => v ⟨r.val, by omega⟩) ≠ fun _ => 0
      · exact ⟨_, hW_emb0_of_W v hvW, h0⟩
      · have h0eq : (fun r : Fin (a + 1) => v ⟨r.val, by omega⟩) = fun _ => 0 :=
          Classical.byContradiction h0
        have h1ne : (fun r : Fin (a + 1) => v ⟨a + 1 + r.val, by omega⟩) ≠ fun _ => 0 := by
          intro h1eq; apply hvne; funext p
          by_cases hp : p.val < a + 1
          · exact congrFun h0eq ⟨p.val, hp⟩
          · have h2 := congrFun h1eq ⟨p.val - (a + 1), by omega⟩
            have heq : (⟨a + 1 + (p.val - (a + 1)), by omega⟩ : Fin (2 * (a + 1))) = p := Fin.ext (by dsimp only; omega)
            rw [heq] at h2; exact h2
        refine ⟨fun r => v ⟨a + 1 + r.val, by omega⟩, ?_, h1ne⟩
        change W (emb0 (fun r => v ⟨a + 1 + r.val, by omega⟩))
        rw [← hE_emb1 (fun r => v ⟨a + 1 + r.val, by omega⟩)]
        exact hW.2.2.2.1 _ (hW_emb1_of_W v hvW)
    rcases hW0_ne with ⟨u0, hu0W, hu0ne⟩
    have hW0_all : ∀ u, W0 u :=
      sl2Irrep_submod_all hchar a W0 hW0_zero hW0_add hW0_smul hW0_E hW0_F u0 hu0W hu0ne
    intro x
    have hsplit : x = vAdd (emb0 (fun r => x ⟨r.val, by omega⟩)) (emb1 (fun r => x ⟨a + 1 + r.val, by omega⟩)) := by
      funext p; dsimp only [vAdd, emb0, emb1]
      by_cases hp : p.val < a + 1
      · rw [dif_pos hp, dif_neg (by omega), add_zero]
      · rw [dif_neg hp, dif_pos (by omega), zero_add]
        exact congrArg x (Fin.ext (by dsimp only; omega))
    rw [hsplit]
    apply hW.2.1
    · exact hW0_all (fun r => x ⟨r.val, by omega⟩)
    · rw [← hF_emb0 (fun r => x ⟨a + 1 + r.val, by omega⟩)]; exact hW.2.2.2.2.1 _ (hW0_all (fun r => x ⟨a + 1 + r.val, by omega⟩))

/-- Part 1c: Pairwise non-isomorphism between L(2a), L(2b) for a ≠ b. -/
private lemma frobPullback_noniso (hchar : IsCharZeroField k) (ζ : k) {a b : Nat} (hne : a ≠ b) :
    ¬ LusIso (frobPullbackMod (k := k) ζ a) (frobPullbackMod (k := k) ζ b) := by
  rintro ⟨f, g, hgf, _⟩
  let fSl2 : Sl2Hom (sl2IrrepMod (k := k) a) (sl2IrrepMod (k := k) b) :=
    ⟨f.toFun, f.lin, f.commE2, f.commF2, f.commH⟩
  have hf0 : f.toFun (vBasis ⟨0, by omega⟩) = fun _ => 0 := sl2Irrep_hom_zero_of_ne hchar hne fSl2 (vBasis ⟨0, by omega⟩)
  have h1 := hgf (vBasis ⟨0, by omega⟩)
  rw [hf0, lin_zero g.lin] at h1
  have h2 := congrFun h1 ⟨0, by omega⟩
  dsimp only [vBasis] at h2; rw [if_pos rfl] at h2
  exact one_ne_zero' h2.symm

/-- Part 1d: Pairwise non-isomorphism between Steinberg simples St(a), St(b) for a ≠ b. -/
private lemma steinberg_noniso (hchar : IsCharZeroField k) {ζ : k} (hζ : ζ * ζ = -1)
    {a b : Nat} (hne : a ≠ b) :
    ¬ LusIso (steinbergMod hζ a) (steinbergMod hζ b) := by
  rintro ⟨f, g, hgf, _⟩
  let emb0a : (Fin (a + 1) → k) → (Fin (2 * (a + 1)) → k) :=
    fun u p => if h : p.val < a + 1 then u ⟨p.val, h⟩ else 0
  let proj0b : (Fin (2 * (b + 1)) → k) → (Fin (b + 1) → k) :=
    fun w r => w ⟨r.val, by omega⟩
  have hK_emb0a : ∀ u, stOpK ζ a (emb0a u) = vSmul ζ (emb0a u) := by
    intro u; funext p; dsimp only [stOpK, emb0a, vSmul]
    by_cases h : p.val < a + 1
    · rw [if_pos h, dif_pos h]
    · rw [dif_neg h, mul_zero, mul_zero]
  have hf_top_zero : ∀ u (r : Fin (b + 1)), f.toFun (emb0a u) ⟨b + 1 + r.val, by omega⟩ = 0 := by
    intro u r
    have hK := f.commK (emb0a u)
    change f.toFun (stOpK ζ a (emb0a u)) = stOpK ζ b (f.toFun (emb0a u)) at hK
    rw [hK_emb0a, f.lin.2] at hK
    have hp := congrFun hK ⟨b + 1 + r.val, by omega⟩
    dsimp only [vSmul, stOpK] at hp
    rw [if_neg (by omega)] at hp
    have h2 : ((1 + 1 : k) * ζ) * f.toFun (emb0a u) ⟨b + 1 + r.val, by omega⟩ = 0 := by
      rw [add_mul, one_mul, add_mul]
      calc ζ * f.toFun (emb0a u) ⟨b + 1 + r.val, by omega⟩ +
            ζ * f.toFun (emb0a u) ⟨b + 1 + r.val, by omega⟩
          = (-ζ) * f.toFun (emb0a u) ⟨b + 1 + r.val, by omega⟩ +
            ζ * f.toFun (emb0a u) ⟨b + 1 + r.val, by omega⟩ := congrArg (· + _) hp
        _ = 0 := by rw [neg_mul, neg_add_cancel]
    rcases mul_eq_zero' h2 with h2ζ | hval
    · exact absurd h2ζ (mul_ne_zero' (two_ne_zero hchar) (ζ_ne_zero hζ))
    · exact hval
  have hemb0_lin : IsKLinear emb0a := by
    constructor
    · intro u v; funext p; dsimp only [emb0a, vAdd]
      by_cases h : p.val < a + 1
      · rw [dif_pos h, dif_pos h, dif_pos h]
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
    · intro c v; funext p; dsimp only [emb0a, vSmul]
      by_cases h : p.val < a + 1
      · rw [dif_pos h, dif_pos h]
      · rw [dif_neg h, dif_neg h, mul_zero]
  have hproj0_lin : IsKLinear proj0b := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let hSl2 : Sl2Hom (sl2IrrepMod (k := k) a) (sl2IrrepMod (k := k) b) :=
    { toFun := fun u => proj0b (f.toFun (emb0a u))
      lin := ⟨fun u v => by dsimp only [proj0b]; rw [hemb0_lin.1, f.lin.1]; rfl, fun c v => by dsimp only [proj0b]; rw [hemb0_lin.2, f.lin.2]; rfl⟩
      commE := fun u => by
        funext r; dsimp only [proj0b, sl2IrrepMod]
        have h1 : emb0a (sl2IrrepE k a u) = stOpE2 a (emb0a u) := by
          funext p; dsimp only [emb0a, stOpE2]
          by_cases hp : p.val < a + 1
          · rw [dif_pos hp, dif_pos hp]
            have : (fun r' : Fin (a + 1) => if h1 : (⟨r'.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r'.val, h1⟩ else 0) = u := by
              funext r'; rw [dif_pos r'.isLt]
            rw [this]
          · rw [dif_neg hp, dif_neg hp]
            have : (fun r' : Fin (a + 1) => if h1 : (⟨a + 1 + r'.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r'.val, h1⟩ else 0) = fun _ => 0 := by
              funext r'; rw [dif_neg (by (try dsimp only); omega)]
            rw [this, lin_zero (sl2IrrepE_lin a)]
        rw [h1]
        have hcomm := congrFun (f.commE2 (emb0a u)) ⟨r.val, by omega⟩
        change f.toFun (stOpE2 a (emb0a u)) ⟨r.val, by omega⟩ = stOpE2 b (f.toFun (emb0a u)) ⟨r.val, by omega⟩ at hcomm
        rw [hcomm]; dsimp only [stOpE2]; rw [dif_pos r.isLt]
      commF := fun u => by
        funext r; dsimp only [proj0b, sl2IrrepMod]
        have h1 : emb0a (sl2IrrepF k a u) = vSmul (-1) (stOpF2 a (emb0a u)) := by
          funext p; dsimp only [emb0a, stOpF2, vSmul]
          by_cases hp : p.val < a + 1
          · rw [dif_pos hp, dif_pos hp, neg_one_mul, neg_neg']
            have : (fun r' : Fin (a + 1) => if h1 : (⟨r'.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r'.val, h1⟩ else 0) = u := by
              funext r'; rw [dif_pos r'.isLt]
            rw [this]
          · rw [dif_neg hp, dif_neg hp]
            have : (fun r' : Fin (a + 1) => if h1 : (⟨a + 1 + r'.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r'.val, h1⟩ else 0) = fun _ => 0 := by
              funext r'; rw [dif_neg (by (try dsimp only); omega)]
            rw [this, lin_zero (sl2IrrepF_lin a), neg_zero, mul_zero]
        rw [h1, f.lin.2]
        have hcomm := congrFun (f.commF2 (emb0a u)) ⟨r.val, by omega⟩
        change f.toFun (stOpF2 a (emb0a u)) ⟨r.val, by omega⟩ = stOpF2 b (f.toFun (emb0a u)) ⟨r.val, by omega⟩ at hcomm
        dsimp only [vSmul]; rw [hcomm]; dsimp only [stOpF2]; rw [dif_pos r.isLt, neg_one_mul, neg_neg']
      commH := fun u => by
        funext r; dsimp only [proj0b, sl2IrrepMod]
        have h1 : emb0a (sl2IrrepH k a u) = stOpH a (emb0a u) := by
          funext p; dsimp only [emb0a, stOpH]
          by_cases hp : p.val < a + 1
          · rw [dif_pos hp, dif_pos hp]
            have : (fun r' : Fin (a + 1) => if h1 : (⟨r'.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r'.val, h1⟩ else 0) = u := by
              funext r'; rw [dif_pos r'.isLt]
            rw [this]
          · rw [dif_neg hp, dif_neg hp]
            have : (fun r' : Fin (a + 1) => if h1 : (⟨a + 1 + r'.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r'.val, h1⟩ else 0) = fun _ => 0 := by
              funext r'; rw [dif_neg (by (try dsimp only); omega)]
            rw [this, lin_zero (sl2IrrepH_lin a)]
        rw [h1]
        have hcomm := congrFun (f.commH (emb0a u)) ⟨r.val, by omega⟩
        change f.toFun (stOpH a (emb0a u)) ⟨r.val, by omega⟩ = stOpH b (f.toFun (emb0a u)) ⟨r.val, by omega⟩ at hcomm
        rw [hcomm]; dsimp only [stOpH]; rw [dif_pos r.isLt] }
  have hzero := sl2Irrep_hom_zero_of_ne hchar hne hSl2 (vBasis ⟨0, by omega⟩)
  have hf_zero : f.toFun (emb0a (vBasis ⟨0, by omega⟩)) = fun _ => 0 := by
    funext p
    by_cases hp : p.val < b + 1
    · exact congrFun hzero ⟨p.val, hp⟩
    · have h1 := hf_top_zero (vBasis ⟨0, by omega⟩) ⟨p.val - (b + 1), by omega⟩
      have heq : (⟨b + 1 + (p.val - (b + 1)), by omega⟩ : Fin (2 * (b + 1))) = p := Fin.ext (by dsimp only; omega)
      rw [heq] at h1; exact h1
  have h1 := hgf (emb0a (vBasis ⟨0, by omega⟩))
  rw [hf_zero, lin_zero g.lin] at h1
  have h2 := congrFun h1 ⟨0, by omega⟩
  dsimp only [emb0a, vBasis] at h2
  rw [dif_pos (by omega), if_pos rfl] at h2
  exact one_ne_zero' h2.symm

/-- Part 1e: No L(2a) is isomorphic to any Steinberg simple L(2b+1) (K² = +1 vs -1). -/
private lemma frobPullback_noniso_steinberg (hchar : IsCharZeroField k) {ζ : k} (hζ : ζ * ζ = -1)
    (a b : Nat) :
    ¬ LusIso (frobPullbackMod (k := k) ζ a) (steinbergMod hζ b) := by
  rintro ⟨f, g, hgf, _⟩
  let v0 : Fin (a + 1) → k := vBasis ⟨0, by omega⟩
  have hK2 : f.toFun ((frobPullbackMod (k := k) ζ a).opK ((frobPullbackMod (k := k) ζ a).opK v0)) =
      (steinbergMod hζ b).opK ((steinbergMod hζ b).opK (f.toFun v0)) := by
    rw [f.commK, f.commK]
  have hLHS : (frobPullbackMod (k := k) ζ a).opK ((frobPullbackMod (k := k) ζ a).opK v0) = v0 := by
    change vSmul (altSign a) (vSmul (altSign a) v0) = v0
    rw [vSmul_smul, altSign_sq, one_vSmul]
  have hRHS : (steinbergMod hζ b).opK ((steinbergMod hζ b).opK (f.toFun v0)) = vSmul (-1) (f.toFun v0) := by
    funext p; change stOpK ζ b (stOpK ζ b (f.toFun v0)) p = _
    dsimp only [stOpK, vSmul]; rw [← mul_assoc]
    by_cases h : p.val < b + 1
    · rw [if_pos h, hζ]
    · rw [if_neg h, neg_mul_neg, hζ]
  rw [hLHS, hRHS] at hK2
  have hf0 : f.toFun v0 = fun _ => 0 := by
    funext p
    have hp := congrFun hK2 p; dsimp only [vSmul] at hp
    have h2 : (1 + 1 : k) * f.toFun v0 p = 0 := by
      rw [add_mul, one_mul]
      calc f.toFun v0 p + f.toFun v0 p = -1 * f.toFun v0 p + f.toFun v0 p := congrArg (· + _) hp
        _ = 0 := by rw [neg_one_mul, neg_add_cancel]
    rcases mul_eq_zero' h2 with h20 | hval
    · exact absurd h20 (two_ne_zero hchar)
    · exact hval
  have h1 := hgf v0
  rw [hf0, lin_zero g.lin] at h1
  have h2 := congrFun h1 ⟨0, by omega⟩
  dsimp only [v0, vBasis] at h2; rw [if_pos rfl] at h2
  exact one_ne_zero' h2.symm

/-- Part 1f/1g: Full faithfulness of Fr* on Hom(L(2a), L(2b)) ↔ Hom(V(a), V(b)). -/
private lemma frobPullback_hom_to_sl2 {ζ : k} (a b : Nat)
    (f : LusHom (frobPullbackMod (k := k) ζ a) (frobPullbackMod (k := k) ζ b)) :
    ∃ g : Sl2Hom (sl2IrrepMod (k := k) a) (sl2IrrepMod (k := k) b), ∀ v, f.toFun v = g.toFun v :=
  ⟨⟨f.toFun, f.lin, f.commE2, f.commF2, f.commH⟩, fun _ => rfl⟩

private lemma sl2_hom_to_frobPullback (hchar : IsCharZeroField k) {ζ : k} (a b : Nat)
    (g : Sl2Hom (sl2IrrepMod (k := k) a) (sl2IrrepMod (k := k) b)) :
    ∃ f : LusHom (frobPullbackMod (k := k) ζ a) (frobPullbackMod (k := k) ζ b),
      ∀ v, f.toFun v = g.toFun v := by
  refine ⟨⟨g.toFun, g.lin,
    fun _ => lin_zero g.lin,
    fun _ => lin_zero g.lin,
    g.commE, g.commF, ?_, ?_, g.commH⟩, fun _ => rfl⟩
  · intro v
    by_cases hab : a = b
    · subst hab; exact g.lin.2 (altSign a) v
    · have h0 := sl2Irrep_hom_zero_of_ne hchar hab g
      change g.toFun (vSmul (altSign a) v) = vSmul (altSign b) (g.toFun v)
      rw [h0, h0, vSmul_zero]
  · intro v
    by_cases hab : a = b
    · subst hab; exact g.lin.2 (altSign a) v
    · have h0 := sl2Irrep_hom_zero_of_ne hchar hab g
      change g.toFun (vSmul (altSign a) v) = vSmul (altSign b) (g.toFun v)
      rw [h0, h0, vSmul_zero]

end LusztigModulesAndPart1


/-!
## 3. Cocycle Extensions, Part 2 (Weyl & Dual-Weyl), and Part 3 (Complete Ext¹(L(2a), L(2b)))
-/

section CocycleAndPart2Part3

variable {k : Type} [Field k]

/-- Six cocycle equations for (φ_E, φ_F) : V(a) → V(b) when altSign b = -altSign a. -/
private structure IsValidCocycle (a b : Nat)
    (phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)) : Prop where
  linE : IsKLinear phiE
  linF : IsKLinear phiF
  cE2E : ∀ v, sl2IrrepE k b (phiE v) = phiE (sl2IrrepE k a v)
  cF2F : ∀ v, sl2IrrepF k b (phiF v) = phiF (sl2IrrepF k a v)
  cE2F : ∀ v, vSub (sl2IrrepE k b (phiF v)) (phiF (sl2IrrepE k a v)) = vSmul (-(altSign b)) (phiE v)
  cF2E : ∀ v, vSub (sl2IrrepF k b (phiE v)) (phiE (sl2IrrepF k a v)) = vSmul (altSign a) (phiF v)
  cHE : ∀ v, vSub (sl2IrrepH k b (phiE v)) (phiE (sl2IrrepH k a v)) = phiE v
  cHF : ∀ v, vSub (sl2IrrepH k b (phiF v)) (phiF (sl2IrrepH k a v)) = vSmul (-1) (phiF v)

private def extBot {α : Type} {a b : Nat} (v : Fin ((b + 1) + (a + 1)) → α) : Fin (b + 1) → α :=
  fun r => v ⟨r.val, by omega⟩

private def extTop {α : Type} {a b : Nat} (v : Fin ((b + 1) + (a + 1)) → α) : Fin (a + 1) → α :=
  fun r => v ⟨b + 1 + r.val, by omega⟩

private def extPair {α : Type} {a b : Nat} (u : Fin (b + 1) → α) (w : Fin (a + 1) → α) :
    Fin ((b + 1) + (a + 1)) → α :=
  fun p => if h : p.val < b + 1 then u ⟨p.val, h⟩ else w ⟨p.val - (b + 1), by omega⟩

private lemma extBot_pair {α : Type} {a b : Nat} (u : Fin (b + 1) → α) (w : Fin (a + 1) → α) :
    extBot (extPair u w) = u := by
  funext r; dsimp only [extBot, extPair]; rw [dif_pos r.isLt]

private lemma extTop_pair {α : Type} {a b : Nat} (u : Fin (b + 1) → α) (w : Fin (a + 1) → α) :
    extTop (extPair u w) = w := by
  funext r; dsimp only [extTop, extPair]; rw [dif_neg (by omega)]
  exact congrArg w (Fin.ext (by dsimp only; omega))

private lemma extPair_add {a b : Nat} (u1 u2 : Fin (b + 1) → k) (w1 w2 : Fin (a + 1) → k) :
    extPair (vAdd u1 u2) (vAdd w1 w2) = vAdd (extPair u1 w1) (extPair u2 w2) := by
  funext p; dsimp only [extPair, vAdd]
  by_cases h : p.val < b + 1
  · rw [dif_pos h, dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, dif_neg h]

private lemma extPair_smul {a b : Nat} (c : k) (u : Fin (b + 1) → k) (w : Fin (a + 1) → k) :
    extPair (vSmul c u) (vSmul c w) = vSmul c (extPair u w) := by
  funext p; dsimp only [extPair, vSmul]
  by_cases h : p.val < b + 1
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

private lemma extPair_sub {a b : Nat} (u1 u2 : Fin (b + 1) → k) (w1 w2 : Fin (a + 1) → k) :
    vSub (extPair u1 w1) (extPair u2 w2) = extPair (vSub u1 u2) (vSub w1 w2) := by
  funext p; dsimp only [extPair, vSub]
  by_cases h : p.val < b + 1
  · rw [dif_pos h, dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, dif_neg h]

/-- Unified cocycle extension module M of L(2a) by L(2b) when altSign b = -altSign a. -/
private def cocycleExtMod (ζ : k) {a b : Nat}
    (hpar : (altSign (k := k) b) = -(altSign (k := k) a))
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF) : LusMod k ζ ((b + 1) + (a + 1)) where
  opE := fun v => extPair (phiE (extTop v)) (fun _ => 0)
  opF := fun v => extPair (phiF (extTop v)) (fun _ => 0)
  opE2 := fun v => extPair (sl2IrrepE k b (extBot v)) (sl2IrrepE k a (extTop v))
  opF2 := fun v => extPair (sl2IrrepF k b (extBot v)) (sl2IrrepF k a (extTop v))
  opK := fun v p => (if p.val < b + 1 then altSign b else altSign a) * v p
  opKinv := fun v p => (if p.val < b + 1 then altSign b else altSign a) * v p
  opH := fun v => extPair (sl2IrrepH k b (extBot v)) (sl2IrrepH k a (extTop v))
  linE := ⟨fun u v => by
      change extPair (phiE (vAdd (extTop u) (extTop v))) (fun _ => 0) = _
      rw [hc.linE.1, ← extPair_add]; apply congrArg (extPair _); funext _; exact (add_zero (0 : k)).symm,
    fun c v => by
      change extPair (phiE (vSmul c (extTop v))) (fun _ => 0) = _
      rw [hc.linE.2, ← extPair_smul]; apply congrArg (extPair _); funext _; exact (mul_zero c).symm⟩
  linF := ⟨fun u v => by
      change extPair (phiF (vAdd (extTop u) (extTop v))) (fun _ => 0) = _
      rw [hc.linF.1, ← extPair_add]; apply congrArg (extPair _); funext _; exact (add_zero (0 : k)).symm,
    fun c v => by
      change extPair (phiF (vSmul c (extTop v))) (fun _ => 0) = _
      rw [hc.linF.2, ← extPair_smul]; apply congrArg (extPair _); funext _; exact (mul_zero c).symm⟩
  linE2 := ⟨fun u v => by
      change extPair (sl2IrrepE k b (vAdd (extBot u) (extBot v))) (sl2IrrepE k a (vAdd (extTop u) (extTop v))) = _
      rw [(sl2IrrepE_lin b).1, (sl2IrrepE_lin a).1, extPair_add],
    fun c v => by
      change extPair (sl2IrrepE k b (vSmul c (extBot v))) (sl2IrrepE k a (vSmul c (extTop v))) = _
      rw [(sl2IrrepE_lin b).2, (sl2IrrepE_lin a).2, extPair_smul]⟩
  linF2 := ⟨fun u v => by
      change extPair (sl2IrrepF k b (vAdd (extBot u) (extBot v))) (sl2IrrepF k a (vAdd (extTop u) (extTop v))) = _
      rw [(sl2IrrepF_lin b).1, (sl2IrrepF_lin a).1, extPair_add],
    fun c v => by
      change extPair (sl2IrrepF k b (vSmul c (extBot v))) (sl2IrrepF k a (vSmul c (extTop v))) = _
      rw [(sl2IrrepF_lin b).2, (sl2IrrepF_lin a).2, extPair_smul]⟩
  linK := ⟨fun u v => by funext p; dsimp only [vAdd]; exact mul_add _ _ _,
           fun c v => by funext p; dsimp only [vSmul]; ac_rfl⟩
  linKinv := ⟨fun u v => by funext p; dsimp only [vAdd]; exact mul_add _ _ _,
              fun c v => by funext p; dsimp only [vSmul]; ac_rfl⟩
  linH := ⟨fun u v => by
      change extPair (sl2IrrepH k b (vAdd (extBot u) (extBot v))) (sl2IrrepH k a (vAdd (extTop u) (extTop v))) = _
      rw [(sl2IrrepH_lin b).1, (sl2IrrepH_lin a).1, extPair_add],
    fun c v => by
      change extPair (sl2IrrepH k b (vSmul c (extBot v))) (sl2IrrepH k a (vSmul c (extTop v))) = _
      rw [(sl2IrrepH_lin b).2, (sl2IrrepH_lin a).2, extPair_smul]⟩
  rel_KKinv := fun v => by
    funext p; rw [← mul_assoc]
    by_cases h : p.val < b + 1
    · rw [if_pos h, altSign_sq, one_mul]
    · rw [if_neg h, altSign_sq, one_mul]
  rel_KinvK := fun v => by
    funext p; rw [← mul_assoc]
    by_cases h : p.val < b + 1
    · rw [if_pos h, altSign_sq, one_mul]
    · rw [if_neg h, altSign_sq, one_mul]
  rel_K4 := fun v => by
    have hK2 : ∀ (w : Fin ((b + 1) + (a + 1)) → k) (p : Fin ((b + 1) + (a + 1))), (if p.val < b + 1 then altSign b else altSign a) *
        ((if p.val < b + 1 then altSign b else altSign a) * w p) = w p := by
      intro w p; rw [← mul_assoc]
      by_cases h : p.val < b + 1
      · rw [if_pos h, altSign_sq, one_mul]
      · rw [if_neg h, altSign_sq, one_mul]
    funext p; dsimp only; rw [hK2, hK2]
  rel_E_sq := fun v => by
    rw [extTop_pair, lin_zero hc.linE]; funext p; dsimp only [extPair]; split <;> rfl
  rel_F_sq := fun v => by
    rw [extTop_pair, lin_zero hc.linF]; funext p; dsimp only [extPair]; split <;> rfl
  rel_KE := fun v => by
    have hKtop : extTop (fun p => (if p.val < b + 1 then altSign b else altSign a) * v p) =
        vSmul (altSign a) (extTop v) := by
      funext r; dsimp only [extTop, vSmul]; rw [if_neg (by omega)]
    rw [hKtop, hc.linE.2]
    funext p; dsimp only [extPair, vSmul]
    by_cases h : p.val < b + 1
    · simp only [if_pos h, dif_pos h, hpar, neg_mul, one_mul]
    · simp only [dif_neg h, mul_zero]
  rel_KF := fun v => by
    have hKtop : extTop (fun p => (if p.val < b + 1 then altSign b else altSign a) * v p) =
        vSmul (altSign a) (extTop v) := by
      funext r; dsimp only [extTop, vSmul]; rw [if_neg (by omega)]
    rw [hKtop, hc.linF.2]
    funext p; dsimp only [extPair, vSmul]
    by_cases h : p.val < b + 1
    · simp only [if_pos h, dif_pos h, hpar, neg_mul, one_mul]
    · simp only [dif_neg h, mul_zero]
  rel_KE2 := fun v => by
    have hKb : extBot (fun p => (if p.val < b + 1 then altSign b else altSign a) * v p) =
        vSmul (altSign b) (extBot v) := by
      funext r; dsimp only [extBot, vSmul]; rw [if_pos r.isLt]
    have hKt : extTop (fun p => (if p.val < b + 1 then altSign b else altSign a) * v p) =
        vSmul (altSign a) (extTop v) := by
      funext r; dsimp only [extTop, vSmul]; rw [if_neg (by omega)]
    rw [hKb, hKt, (sl2IrrepE_lin b).2, (sl2IrrepE_lin a).2]
    funext p; dsimp only [extPair, vSmul]
    by_cases h : p.val < b + 1
    · simp only [if_pos h, dif_pos h]
    · simp only [if_neg h, dif_neg h]
  rel_KF2 := fun v => by
    have hKb : extBot (fun p => (if p.val < b + 1 then altSign b else altSign a) * v p) =
        vSmul (altSign b) (extBot v) := by
      funext r; dsimp only [extBot, vSmul]; rw [if_pos r.isLt]
    have hKt : extTop (fun p => (if p.val < b + 1 then altSign b else altSign a) * v p) =
        vSmul (altSign a) (extTop v) := by
      funext r; dsimp only [extTop, vSmul]; rw [if_neg (by omega)]
    rw [hKb, hKt, (sl2IrrepF_lin b).2, (sl2IrrepF_lin a).2]
    funext p; dsimp only [extPair, vSmul]
    by_cases h : p.val < b + 1
    · simp only [if_pos h, dif_pos h]
    · simp only [if_neg h, dif_neg h]
  rel_EF := fun v => by
    rw [extTop_pair, extTop_pair, lin_zero hc.linE, lin_zero hc.linF, vSub_self, vSmul_zero, vSub_self]
  rel_E2E := fun v => by
    rw [extBot_pair, extTop_pair, extTop_pair, lin_zero (sl2IrrepE_lin a), hc.cE2E]
  rel_F2F := fun v => by
    rw [extBot_pair, extTop_pair, extTop_pair, lin_zero (sl2IrrepF_lin a), hc.cF2F]
  rel_E2F := fun v => by
    rw [extBot_pair, extTop_pair, extTop_pair, lin_zero (sl2IrrepE_lin a), extPair_sub,
        hc.cE2F, vSub_self, ← extPair_smul]
    funext p; dsimp only [extPair, vSmul, vAdd]
    by_cases h : p.val < b + 1
    · simp only [if_pos h, dif_pos h]; rw [← mul_assoc, mul_neg, neg_one_mul, ← add_mul, add_mul, one_mul, neg_mul]
    · simp only [dif_neg h, mul_zero, add_zero]
  rel_F2E := fun v => by
    have hKt : extTop (fun p => (if p.val < b + 1 then altSign b else altSign a) * v p) =
        vSmul (altSign a) (extTop v) := by
      funext r; dsimp only [extTop, vSmul]; rw [if_neg (by omega)]
    rw [extBot_pair, extTop_pair, extTop_pair, lin_zero (sl2IrrepF_lin a), extPair_sub,
        hc.cF2E, vSub_self, hKt, hc.linF.2, ← extPair_smul, ← extPair_add]
    funext p; dsimp only [extPair, vSmul, vAdd]
    by_cases h : p.val < b + 1
    · simp only [dif_pos h]; rw [← mul_assoc, add_mul, one_mul, add_mul]
    · simp only [dif_neg h, mul_zero, add_zero]
  rel_H_def := fun v => by
    have hK2 : ∀ (w : Fin ((b + 1) + (a + 1)) → k) (p : Fin ((b + 1) + (a + 1))), (if p.val < b + 1 then altSign b else altSign a) *
        ((if p.val < b + 1 then altSign b else altSign a) * w p) = w p := by
      intro w p; rw [← mul_assoc]
      by_cases h : p.val < b + 1
      · rw [if_pos h, altSign_sq, one_mul]
      · rw [if_neg h, altSign_sq, one_mul]
    rw [extBot_pair, extTop_pair, extBot_pair, extTop_pair, extPair_sub,
        sl2Irrep_rel_EF b, sl2Irrep_rel_EF a]
    funext p; exact (hK2 _ p).symm
  rel_HE2 := fun v => by
    rw [extBot_pair, extTop_pair, extBot_pair, extTop_pair, extPair_sub,
        sl2Irrep_rel_HE b, sl2Irrep_rel_HE a, extPair_smul]
  rel_HF2 := fun v => by
    rw [extBot_pair, extTop_pair, extBot_pair, extTop_pair, extPair_sub,
        sl2Irrep_rel_HF b, sl2Irrep_rel_HF a, extPair_smul]
  rel_HE := fun v => by
    have hK2 : ∀ (w : Fin ((b + 1) + (a + 1)) → k) (p : Fin ((b + 1) + (a + 1))), (if p.val < b + 1 then altSign b else altSign a) *
        ((if p.val < b + 1 then altSign b else altSign a) * w p) = w p := by
      intro w p; rw [← mul_assoc]
      by_cases h : p.val < b + 1
      · rw [if_pos h, altSign_sq, one_mul]
      · rw [if_neg h, altSign_sq, one_mul]
    rw [extBot_pair, extTop_pair, extTop_pair, lin_zero (sl2IrrepH_lin a), extPair_sub,
        hc.cHE, vSub_self]
    funext p; have hk := hK2 (extPair (phiE (extTop v)) (fun _ => 0)) p
    dsimp only [extPair, vSmul, vAdd] at hk ⊢; rw [hk]
    by_cases h : p.val < b + 1
    · rw [dif_pos h, add_mul, one_mul]
    · rw [dif_neg h, mul_zero, add_zero]
  rel_HF := fun v => by
    have hK2 : ∀ (w : Fin ((b + 1) + (a + 1)) → k) (p : Fin ((b + 1) + (a + 1))), (if p.val < b + 1 then altSign b else altSign a) *
        ((if p.val < b + 1 then altSign b else altSign a) * w p) = w p := by
      intro w p; rw [← mul_assoc]
      by_cases h : p.val < b + 1
      · rw [if_pos h, altSign_sq, one_mul]
      · rw [if_neg h, altSign_sq, one_mul]
    rw [extBot_pair, extTop_pair, extTop_pair, lin_zero (sl2IrrepH_lin a), extPair_sub,
        hc.cHF, vSub_self]
    funext p; have hk := hK2 (extPair (phiF (extTop v)) (fun _ => 0)) p
    dsimp only [extPair, vSmul, vAdd] at hk ⊢; rw [hk]
    by_cases h : p.val < b + 1
    · simp only [dif_pos h]; rw [neg_mul, add_mul, one_mul, neg_one_mul, neg_add', one_mul]
    · simp only [dif_neg h, add_zero, mul_zero]

/-- Canonical SES for a cocycle extension. -/
private def cocycleExtSES (ζ : k) {a b : Nat}
    (hpar : (altSign (k := k) b) = -(altSign (k := k) a))
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF) :
    LusSES (frobPullbackMod (k := k) ζ b) (cocycleExtMod ζ hpar hc) (frobPullbackMod (k := k) ζ a) where
  ι :=
    { toFun := fun u => extPair u (fun _ => 0)
      lin := ⟨fun u v => by rw [← extPair_add]; apply congrArg (extPair _); funext _; exact (add_zero (0 : k)).symm,
              fun c u => by rw [← extPair_smul]; apply congrArg (extPair _); funext _; exact (mul_zero c).symm⟩
      commE := fun u => by
        change extPair (fun _ => 0) (fun _ => 0) = extPair (phiE (extTop (extPair u (fun _ => 0)))) (fun _ => 0)
        rw [extTop_pair, lin_zero hc.linE]
      commF := fun u => by
        change extPair (fun _ => 0) (fun _ => 0) = extPair (phiF (extTop (extPair u (fun _ => 0)))) (fun _ => 0)
        rw [extTop_pair, lin_zero hc.linF]
      commE2 := fun u => by
        change extPair (sl2IrrepE k b u) (fun _ => 0) = extPair (sl2IrrepE k b (extBot (extPair u (fun _ => 0)))) (sl2IrrepE k a (extTop (extPair u (fun _ => 0))))
        rw [extBot_pair, extTop_pair, lin_zero (sl2IrrepE_lin a)]
      commF2 := fun u => by
        change extPair (sl2IrrepF k b u) (fun _ => 0) = extPair (sl2IrrepF k b (extBot (extPair u (fun _ => 0)))) (sl2IrrepF k a (extTop (extPair u (fun _ => 0))))
        rw [extBot_pair, extTop_pair, lin_zero (sl2IrrepF_lin a)]
      commK := fun u => by
        funext p; change extPair (vSmul (altSign b) u) (fun _ => 0) p = _
        dsimp only [cocycleExtMod, extPair, vSmul]
        by_cases h : p.val < b + 1
        · simp only [dif_pos h, if_pos h]
        · simp only [dif_neg h, mul_zero]
      commKinv := fun u => by
        funext p; change extPair (vSmul (altSign b) u) (fun _ => 0) p = _
        dsimp only [cocycleExtMod, extPair, vSmul]
        by_cases h : p.val < b + 1
        · simp only [dif_pos h, if_pos h]
        · simp only [dif_neg h, mul_zero]
      commH := fun u => by
        change extPair (sl2IrrepH k b u) (fun _ => 0) = extPair (sl2IrrepH k b (extBot (extPair u (fun _ => 0)))) (sl2IrrepH k a (extTop (extPair u (fun _ => 0))))
        rw [extBot_pair, extTop_pair, lin_zero (sl2IrrepH_lin a)] }
  π :=
    { toFun := extTop
      lin := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      commE := fun v => extTop_pair (phiE (extTop v)) (fun _ => 0)
      commF := fun v => extTop_pair (phiF (extTop v)) (fun _ => 0)
      commE2 := fun v => extTop_pair (a := a) (b := b) _ _
      commF2 := fun v => extTop_pair (a := a) (b := b) _ _
      commK := fun v => by funext r; dsimp only [extTop, cocycleExtMod, frobPullbackMod, vSmul]; rw [if_neg (by omega : ¬(b + 1 + r.val < b + 1))]
      commKinv := fun v => by funext r; dsimp only [extTop, cocycleExtMod, frobPullbackMod, vSmul]; rw [if_neg (by omega : ¬(b + 1 + r.val < b + 1))]
      commH := fun v => extTop_pair (a := a) (b := b) _ _ }
  ι_inj := fun x y hxy => by
    have h1 := congrArg extBot hxy; rw [extBot_pair, extBot_pair] at h1; exact h1
  π_surj := fun y => ⟨extPair (fun _ => 0) y, by dsimp only; exact extTop_pair (a := a) (b := b) _ _⟩
  exact := fun m => by
    constructor
    · intro hm
      refine ⟨extBot m, ?_⟩
      funext p; dsimp only [extPair, extBot]
      by_cases h : p.val < b + 1
      · rw [dif_pos h]
      · rw [dif_neg h]
        have h1 := congrFun hm ⟨p.val - (b + 1), by omega⟩
        dsimp only [extTop] at h1
        have heq : (⟨b + 1 + (p.val - (b + 1)), by omega⟩ : Fin ((b + 1) + (a + 1))) = p := Fin.ext (by dsimp only; omega)
        rw [heq] at h1; exact h1.symm
    · rintro ⟨u, rfl⟩; dsimp only; exact extTop_pair _ _

private lemma cocycleExt_spec (ζ : k) {a b : Nat}
    (hpar : (altSign (k := k) b) = -(altSign (k := k) a))
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF) :
    IsCocycleExt a b phiE phiF (cocycleExtMod ζ hpar hc) (cocycleExtSES ζ hpar hc) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => by dsimp only [cocycleExtSES, extTop]⟩

/-- Splitting criterion for any cocycle extension with opposite K-eigenvalues. -/
private lemma cocycleExt_splits_iff (hchar : IsCharZeroField k) {ζ : k} {a b : Nat}
    (hpar : (altSign (k := k) b) = -(altSign (k := k) a))
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (M : LusMod k ζ ((b + 1) + (a + 1)))
    (S : LusSES (frobPullbackMod (k := k) ζ b) M (frobPullbackMod (k := k) ζ a))
    (hspec : IsCocycleExt a b phiE phiF M S) :
    Splits S ↔ (∀ v, phiE v = fun _ => 0) ∧ (∀ v, phiF v = fun _ => 0) := by
  rcases hspec with ⟨hE, hF, hE2, hF2, hK, hKinv, hH, _, hπ⟩
  constructor
  · rintro ⟨s, hs⟩
    have hs_eq : ∀ v, s.toFun v = extPair (fun _ => 0) v := by
      intro v; funext p; dsimp only [extPair]
      by_cases h : p.val < b + 1
      · rw [dif_pos h]
        have hKs := congrFun (s.commK v) p
        change s.toFun (vSmul (altSign a) v) p = M.opK (s.toFun v) p at hKs
        rw [s.lin.2, hK, if_pos h, hpar] at hKs
        dsimp only [vSmul] at hKs
        have h2 : ((1 + 1 : k) * altSign a) * s.toFun v p = 0 := by
          rw [add_mul, one_mul, add_mul]
          calc altSign a * s.toFun v p + altSign a * s.toFun v p
              = -(altSign a) * s.toFun v p + altSign a * s.toFun v p := congrArg (· + _) hKs
            _ = 0 := by rw [neg_mul, neg_add_cancel]
        rcases mul_eq_zero' h2 with h2a | hval
        · exact absurd h2a (mul_ne_zero' (two_ne_zero hchar) (altSign_ne_zero a))
        · exact hval
      · rw [dif_neg h]
        have h1 := congrFun (hs v) ⟨p.val - (b + 1), by omega⟩
        rw [hπ] at h1
        have heq : (⟨b + 1 + (p.val - (b + 1)), by omega⟩ : Fin ((b + 1) + (a + 1))) = p := Fin.ext (by dsimp only; omega)
        rw [heq] at h1; exact h1
    constructor
    · intro v; funext i
      have h1 := congrFun (s.commE v) ⟨i.val, by omega⟩
      change s.toFun (fun _ => 0) ⟨i.val, by omega⟩ = M.opE (s.toFun v) ⟨i.val, by omega⟩ at h1
      rw [lin_zero s.lin, hE, dif_pos (by dsimp only; omega), hs_eq v] at h1
      have htop : (fun r : Fin (a + 1) => extPair (a := a) (b := b) (fun _ => 0) v ⟨b + 1 + r.val, by omega⟩) = v := extTop_pair _ v
      rw [htop] at h1; exact h1.symm
    · intro v; funext i
      have h1 := congrFun (s.commF v) ⟨i.val, by omega⟩
      change s.toFun (fun _ => 0) ⟨i.val, by omega⟩ = M.opF (s.toFun v) ⟨i.val, by omega⟩ at h1
      rw [lin_zero s.lin, hF, dif_pos (by dsimp only; omega), hs_eq v] at h1
      have htop : (fun r : Fin (a + 1) => extPair (a := a) (b := b) (fun _ => 0) v ⟨b + 1 + r.val, by omega⟩) = v := extTop_pair _ v
      rw [htop] at h1; exact h1.symm
  · rintro ⟨hphiE, hphiF⟩
    refine ⟨{
      toFun := fun v => extPair (fun _ => 0) v
      lin := ⟨fun u v => by rw [← extPair_add]; apply congrArg (fun x => extPair x _); funext _; exact (add_zero (0 : k)).symm,
              fun c v => by rw [← extPair_smul]; apply congrArg (fun x => extPair x _); funext _; exact (mul_zero c).symm⟩
      commE := fun v => by
        funext p; rw [hE]; dsimp only [extPair, frobPullbackMod]
        by_cases h : p.val < b + 1
        · simp only [dif_pos h, hphiE]
        · simp only [dif_neg h]
      commF := fun v => by
        funext p; rw [hF]; dsimp only [extPair, frobPullbackMod]
        by_cases h : p.val < b + 1
        · simp only [dif_pos h, hphiF]
        · simp only [dif_neg h]
      commE2 := fun v => by
        funext p; rw [hE2]; dsimp only [extPair, frobPullbackMod]
        by_cases h : p.val < b + 1
        · rw [dif_pos h, dif_pos h]
          have hb : (fun r : Fin (b + 1) => if h1 : (⟨r.val, by omega⟩ : Fin ((b + 1) + (a + 1))).val < b + 1 then (0 : k) else v ⟨r.val - (b + 1), by omega⟩) = fun _ => 0 := by
            funext r; rw [dif_pos r.isLt]
          rw [hb, lin_zero (sl2IrrepE_lin b)]
        · simp only [dif_neg h]
          have ht : (fun r : Fin (a + 1) => if h1 : (⟨b + 1 + r.val, by omega⟩ : Fin ((b + 1) + (a + 1))).val < b + 1 then (0 : k) else v ⟨b + 1 + r.val - (b + 1), by omega⟩) = v := by
            funext r; rw [dif_neg (by dsimp only; omega)]; exact congrArg v (Fin.ext (by dsimp only; omega))
          rw [ht]
      commF2 := fun v => by
        funext p; rw [hF2]; dsimp only [extPair, frobPullbackMod]
        by_cases h : p.val < b + 1
        · rw [dif_pos h, dif_pos h]
          have hb : (fun r : Fin (b + 1) => if h1 : (⟨r.val, by omega⟩ : Fin ((b + 1) + (a + 1))).val < b + 1 then (0 : k) else v ⟨r.val - (b + 1), by omega⟩) = fun _ => 0 := by
            funext r; rw [dif_pos r.isLt]
          rw [hb, lin_zero (sl2IrrepF_lin b)]
        · simp only [dif_neg h]
          have ht : (fun r : Fin (a + 1) => if h1 : (⟨b + 1 + r.val, by omega⟩ : Fin ((b + 1) + (a + 1))).val < b + 1 then (0 : k) else v ⟨b + 1 + r.val - (b + 1), by omega⟩) = v := by
            funext r; rw [dif_neg (by dsimp only; omega)]; exact congrArg v (Fin.ext (by dsimp only; omega))
          rw [ht]
      commK := fun v => by
        funext p; rw [hK]; dsimp only [extPair, frobPullbackMod, vSmul]
        by_cases h : p.val < b + 1
        · simp only [dif_pos h, if_pos h, mul_zero]
        · simp only [dif_neg h, if_neg h]
      commKinv := fun v => by
        funext p; rw [hKinv]; dsimp only [extPair, frobPullbackMod, vSmul]
        by_cases h : p.val < b + 1
        · simp only [dif_pos h, if_pos h, mul_zero]
        · simp only [dif_neg h, if_neg h]
      commH := fun v => by
        funext p; rw [hH]; dsimp only [extPair, frobPullbackMod]
        by_cases h : p.val < b + 1
        · rw [dif_pos h, dif_pos h]
          have hb : (fun r : Fin (b + 1) => if h1 : (⟨r.val, by omega⟩ : Fin ((b + 1) + (a + 1))).val < b + 1 then (0 : k) else v ⟨r.val - (b + 1), by omega⟩) = fun _ => 0 := by
            funext r; rw [dif_pos r.isLt]
          rw [hb, lin_zero (sl2IrrepH_lin b)]
        · simp only [dif_neg h]
          have ht : (fun r : Fin (a + 1) => if h1 : (⟨b + 1 + r.val, by omega⟩ : Fin ((b + 1) + (a + 1))).val < b + 1 then (0 : k) else v ⟨b + 1 + r.val - (b + 1), by omega⟩) = v := by
            funext r; rw [dif_neg (by dsimp only; omega)]; exact congrArg v (Fin.ext (by dsimp only; omega))
          rw [ht] }, fun v => by funext r; rw [hπ]; exact congrFun (extTop_pair (fun _ => 0) v) r⟩

/-- Validity of the canonical Weyl cocycle (a+1 → a). -/
private lemma weylCocycle_valid (a : Nat) (lam : k) :
    IsValidCocycle (a + 1) a (weylCocycleE (k := k) (a + 1) lam) (weylCocycleF (k := k) (a + 1) lam) where
  linE := ⟨fun u v => by funext i; dsimp only [weylCocycleE, vAdd]; exact mul_add _ _ _,
           fun c v => by funext i; dsimp only [weylCocycleE, vSmul]; ac_rfl⟩
  linF := ⟨fun u v => by funext i; dsimp only [weylCocycleF, vAdd]; exact mul_add _ _ _,
           fun c v => by funext i; dsimp only [weylCocycleF, vSmul]; ac_rfl⟩
  cE2E := fun v => by
    funext i; dsimp only [sl2IrrepE, weylCocycleE]
    by_cases h : i.val + 1 < a + 1
    · rw [dif_pos h, dif_pos (by omega : i.val + 1 + 1 < a + 1 + 1)]
      have hsub : a + 1 - (i.val + 1) = a - i.val := by omega
      have heq : (⟨i.val + 1 + 1, by omega⟩ : Fin (a + 2)) = ⟨(⟨i.val + 1, h⟩ : Fin (a + 1)).val + 1, by omega⟩ := rfl
      rw [hsub, heq]; ac_rfl
    · rw [dif_neg h, dif_neg (by omega : ¬(i.val + 1 + 1 < a + 1 + 1)), mul_zero]
  cF2F := fun v => by
    funext i; dsimp only [sl2IrrepF, weylCocycleF]
    by_cases h : 0 < i.val
    · rw [dif_pos h, dif_pos h]; ac_rfl
    · rw [dif_neg h, dif_neg h, mul_zero]
  cE2F := fun v => by
    funext i; dsimp only [vSub, vSmul, sl2IrrepE, weylCocycleF, weylCocycleE]
    have hRHS : -(altSign (k := k) a) * (-(lam * altSign (a + 1)) * v ⟨i.val + 1, by omega⟩) =
        (-lam) * v ⟨i.val + 1, by omega⟩ := by
      rw [altSign_succ, mul_neg, neg_neg', ← mul_assoc, neg_mul]
      congr 1
      calc -(altSign a * (lam * altSign a)) = -(lam * (altSign a * altSign a)) := by ac_rfl
        _ = -lam := by rw [altSign_sq, mul_one]
    rw [hRHS]
    by_cases h : i.val + 1 < a + 1
    · rw [dif_pos h, dif_pos (by omega : i.val + 1 < a + 1 + 1)]
      rw [← mul_assoc, ← mul_assoc, mul_comm ((a - i.val : Nat) : k) lam, ← sub_mul, ← mul_sub]
      have hsub : a + 1 - i.val = (a - i.val) + 1 := by omega
      rw [hsub, natCast_succ, sub_eq_add_neg, neg_add', ← add_assoc, add_neg_cancel, zero_add,
          mul_neg, mul_one]
    · rw [dif_neg h, dif_pos (by omega : i.val + 1 < a + 1 + 1)]
      have hsub : a + 1 - i.val = 1 := by omega
      rw [hsub, Nat.cast_one, one_mul, zero_sub, neg_mul]
  cF2E := fun v => by
    funext i; dsimp only [vSub, vSmul, sl2IrrepF, weylCocycleE, weylCocycleF]
    rw [dif_pos (by omega : 0 < i.val + 1)]
    by_cases h : 0 < i.val
    · rw [dif_pos h]
      have heq1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (a + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have heq2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq1, heq2, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← sub_mul, natCast_succ]
      congr 1
      have hc : (i.val : k) * -(lam * altSign (a + 1)) - -(lam * altSign (a + 1)) * ((i.val : k) + 1) =
          altSign (a + 1) * lam := by
        have hcomm : altSign (a + 1) * lam = lam * altSign (a + 1) := mul_comm _ _
        rw [hcomm]
        generalize (i.val : k) = I; generalize (lam * altSign (a + 1)) = C
        simp only [sub_eq_add_neg, mul_add, neg_mul, mul_neg, mul_one]
        rw [neg_add', neg_neg', neg_neg']
        calc -(I * C) + (C * I + C) = (-(I * C) + I * C) + C := by rw [mul_comm C I]; ac_rfl
          _ = C := by rw [neg_add_cancel, zero_add]
      exact hc
    · rw [dif_neg h]
      have hi0 : i.val = 0 := by omega
      have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]
      have hi0' : ((i.val + 1 : Nat) : k) = 1 := by rw [hi0, Nat.zero_add, Nat.cast_one]
      rw [hi0', one_mul, zero_sub, neg_mul, neg_neg', ← mul_assoc, mul_comm (altSign (a + 1)) lam]
  cHE := fun v => by
    funext i; dsimp only [vSub, sl2IrrepH, weylCocycleE]
    rw [← mul_assoc, ← mul_assoc, mul_comm (((a : k) - (1 + 1) * (i.val : k))) (-(lam * altSign (a + 1))),
        ← sub_mul, ← mul_sub]
    have hdiff : ((a : k) - (1 + 1) * (i.val : k)) - (((a + 1 : Nat) : k) - (1 + 1) * ((i.val + 1 : Nat) : k)) = 1 := by
      rw [natCast_succ a, natCast_succ i.val, mul_add, mul_one]
      generalize (a : k) = A; generalize (i.val : k) = I
      simp only [sub_eq_add_neg, neg_add', neg_neg']
      calc A + -((1 + 1) * I) + (-A + -1 + ((1 + 1) * I + (1 + 1)))
          = (A + -A) + ((-((1 + 1) * I) + (1 + 1) * I) + (-1 + (1 + 1))) := by ac_rfl
        _ = 1 := by rw [add_neg_cancel, neg_add_cancel, zero_add, zero_add, ← add_assoc, neg_add_cancel, zero_add]
    rw [hdiff, mul_one]
  cHF := fun v => by
    funext i; dsimp only [vSub, vSmul, sl2IrrepH, weylCocycleF]
    rw [← mul_assoc, ← mul_assoc, mul_comm (((a : k) - (1 + 1) * (i.val : k))) lam, ← sub_mul, ← mul_sub]
    have hdiff : ((a : k) - (1 + 1) * (i.val : k)) - (((a + 1 : Nat) : k) - (1 + 1) * (i.val : k)) = -1 := by
      rw [natCast_succ a]
      generalize (a : k) = A; generalize (i.val : k) = I
      simp only [sub_eq_add_neg, neg_add', neg_neg']
      calc A + -((1 + 1) * I) + (-A + -1 + (1 + 1) * I)
          = (A + -A) + ((-((1 + 1) * I) + (1 + 1) * I) + -1) := by ac_rfl
        _ = -1 := by rw [add_neg_cancel, neg_add_cancel, zero_add, zero_add]
    rw [hdiff, mul_neg, mul_one, neg_one_mul, neg_mul]

/-- Validity of the canonical dual-Weyl cocycle (a → a+1). -/
private lemma dualWeylCocycle_valid (a : Nat) (lam : k) :
    IsValidCocycle a (a + 1) (dualWeylCocycleE (k := k) a lam) (dualWeylCocycleF (k := k) a lam) where
  linE := ⟨fun u v => by
      funext i; dsimp only [dualWeylCocycleE, vAdd]
      by_cases h : i.val < a + 1
      · rw [dif_pos h, dif_pos h, dif_pos h, mul_add]
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero],
    fun c v => by
      funext i; dsimp only [dualWeylCocycleE, vSmul]
      by_cases h : i.val < a + 1
      · rw [dif_pos h, dif_pos h]; ac_rfl
      · rw [dif_neg h, dif_neg h, mul_zero]⟩
  linF := ⟨fun u v => by
      funext i; dsimp only [dualWeylCocycleF, vAdd]
      by_cases h : 0 < i.val
      · rw [dif_pos h, dif_pos h, dif_pos h, mul_add]
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero],
    fun c v => by
      funext i; dsimp only [dualWeylCocycleF, vSmul]
      by_cases h : 0 < i.val
      · rw [dif_pos h, dif_pos h]; ac_rfl
      · rw [dif_neg h, dif_neg h, mul_zero]⟩
  cE2E := fun v => by
    funext i; dsimp only [sl2IrrepE, dualWeylCocycleE]
    by_cases h1 : i.val + 1 < a + 1
    · rw [dif_pos (by omega : i.val + 1 < a + 1 + 1), dif_pos h1, dif_pos (by omega : i.val < a + 1), dif_pos h1]
      have hsub : a + 1 - (i.val + 1) = a - i.val := by omega
      rw [hsub]; ac_rfl
    · by_cases h2 : i.val < a + 1
      · rw [dif_pos (by omega : i.val + 1 < a + 1 + 1), dif_neg h1, dif_pos h2, dif_neg h1, mul_zero, mul_zero]
      · rw [dif_neg (by omega : ¬(i.val + 1 < a + 1 + 1)), dif_neg h2]
  cF2F := fun v => by
    funext i; dsimp only [sl2IrrepF, dualWeylCocycleF]
    by_cases h1 : 1 < i.val
    · rw [dif_pos (by omega : 0 < i.val), dif_pos (by omega : 0 < i.val - 1), dif_pos (by omega : 0 < i.val), dif_pos (by omega : 0 < i.val - 1)]
      ac_rfl
    · by_cases h2 : 0 < i.val
      · rw [dif_pos h2, dif_neg (by omega : ¬(0 < i.val - 1)), dif_pos h2, dif_neg (by omega : ¬(0 < i.val - 1)), mul_zero, mul_zero]
      · rw [dif_neg h2, dif_neg h2]
  cE2F := fun v => by
    funext i; dsimp only [vSub, vSmul, sl2IrrepE, dualWeylCocycleF, dualWeylCocycleE]
    rw [altSign_succ, neg_neg']
    by_cases h : i.val < a + 1
    · rw [dif_pos (by omega : i.val + 1 < a + 1 + 1), dif_pos (by omega : 0 < i.val + 1), dif_pos h]
      by_cases h0 : 0 < i.val
      · rw [dif_pos h0, dif_pos (by omega : i.val - 1 + 1 < a + 1)]
        have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 1)) = ⟨i.val, h⟩ := Fin.ext (by dsimp only; omega)
        have heq2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (a + 1)) = ⟨i.val, h⟩ := Fin.ext (by dsimp only; omega)
        rw [heq1, heq2]
        have hsub : a - (i.val - 1) = a + 1 - i.val := by omega
        rw [hsub, natCast_succ i.val]
        have hfactor : ((a + 1 - i.val : Nat) : k) * (lam * altSign a * ((i.val : k) + 1) * v ⟨i.val, h⟩) -
            lam * altSign a * (i.val : k) * (((a + 1 - i.val : Nat) : k) * v ⟨i.val, h⟩) =
            altSign a * (lam * ((a + 1 - i.val : Nat) : k) * v ⟨i.val, h⟩) := by
          generalize ((a + 1 - i.val : Nat) : k) = D; generalize (i.val : k) = I
          generalize (v ⟨i.val, h⟩) = V; generalize (altSign (k := k) a) = S
          have h1 : D * (lam * S * (I + 1) * V) = lam * S * D * V * I + S * (lam * D * V) := by
            rw [mul_add, mul_one, add_mul, mul_add]; ac_rfl
          have h2 : lam * S * I * (D * V) = lam * S * D * V * I := by ac_rfl
          rw [h1, h2, sub_eq_add_neg, add_comm (lam * S * D * V * I), add_assoc, add_neg_cancel, add_zero]
        exact hfactor
      · rw [dif_neg h0, sub_zero']
        have hi0 : i.val = 0 := by omega
        have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 1)) = ⟨i.val, h⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; generalize v ⟨i.val, h⟩ = V; rw [hi0, Nat.zero_add, Nat.cast_one, mul_one]; ac_rfl
    · rw [dif_neg (by omega : ¬(i.val + 1 < a + 1 + 1)), dif_pos (by omega : 0 < i.val), dif_neg (by omega : ¬(i.val - 1 + 1 < a + 1)), dif_neg h,
          mul_zero, sub_self, mul_zero]
  cF2E := fun v => by
    funext i; dsimp only [vSub, vSmul, sl2IrrepF, dualWeylCocycleE, dualWeylCocycleF]
    by_cases h0 : 0 < i.val
    · rw [dif_pos h0, dif_pos (by omega : i.val - 1 < a + 1), dif_pos h0]
      by_cases h1 : i.val < a + 1
      · rw [dif_pos h1, dif_pos h0]
        have hsub : a + 1 - (i.val - 1) = (a + 1 - i.val) + 1 := by omega
        rw [hsub, natCast_succ]
        have hfactor : (i.val : k) * (lam * (((a + 1 - i.val : Nat) : k) + 1) * v ⟨i.val - 1, by omega⟩) -
            lam * ((a + 1 - i.val : Nat) : k) * ((i.val : k) * v ⟨i.val - 1, by omega⟩) =
            altSign a * (lam * altSign a * (i.val : k) * v ⟨i.val - 1, by omega⟩) := by
          have hs : altSign (k := k) a * (lam * altSign a * (i.val : k) * v ⟨i.val - 1, by omega⟩) =
              lam * (i.val : k) * v ⟨i.val - 1, by omega⟩ := by
            calc altSign (k := k) a * (lam * altSign a * (i.val : k) * v ⟨i.val - 1, by omega⟩)
                = (altSign a * altSign a) * (lam * (i.val : k) * v ⟨i.val - 1, by omega⟩) := by ac_rfl
              _ = _ := by rw [altSign_sq, one_mul]
          refine Eq.trans ?_ hs.symm
          generalize ((a + 1 - i.val : Nat) : k) = D; generalize (i.val : k) = I
          generalize (v ⟨i.val - 1, by omega⟩) = V
          have h1 : I * (lam * (D + 1) * V) = lam * D * (I * V) + lam * I * V := by
            rw [mul_add, mul_one, add_mul, mul_add]; ac_rfl
          rw [h1, sub_eq_add_neg, add_comm (lam * D * (I * V)), add_assoc, add_neg_cancel, add_zero]
        exact hfactor
      · rw [dif_neg h1, sub_zero']
        have hsub : ((a + 1 - (i.val - 1) : Nat) : k) = 1 := by
          have h1' : a + 1 - (i.val - 1) = 1 := by omega
          rw [h1', Nat.cast_one]
        rw [hsub, mul_one]
        calc (i.val : k) * (lam * v ⟨i.val - 1, by omega⟩)
            = 1 * (lam * (i.val : k) * v ⟨i.val - 1, by omega⟩) := by rw [one_mul]; ac_rfl
          _ = (altSign a * altSign a) * (lam * (i.val : k) * v ⟨i.val - 1, by omega⟩) := by rw [altSign_sq]
          _ = _ := by ac_rfl
    · rw [dif_neg h0, dif_pos (by omega : i.val < a + 1), dif_neg h0, dif_neg h0, mul_zero, sub_self, mul_zero]
  cHE := fun v => by
    funext i; dsimp only [vSub, sl2IrrepH, dualWeylCocycleE]
    by_cases h : i.val < a + 1
    · rw [dif_pos h, dif_pos h]
      rw [natCast_succ a]
      have hfactor : ((a : k) + 1 - (1 + 1) * (i.val : k)) * (lam * ((a + 1 - i.val : Nat) : k) * v ⟨i.val, h⟩) -
          lam * ((a + 1 - i.val : Nat) : k) * (((a : k) - (1 + 1) * (i.val : k)) * v ⟨i.val, h⟩) =
          lam * ((a + 1 - i.val : Nat) : k) * v ⟨i.val, h⟩ := by
        generalize (lam * ((a + 1 - i.val : Nat) : k)) = C; generalize (v ⟨i.val, h⟩) = V
        generalize (a : k) = A; generalize (i.val : k) = I
        have h1 : C * ((A - (1 + 1) * I) * V) = (A - (1 + 1) * I) * (C * V) := by ac_rfl
        rw [h1, ← sub_mul]
        have h2 : (A + 1 - (1 + 1) * I) - (A - (1 + 1) * I) = 1 := by
          simp only [sub_eq_add_neg, neg_add', neg_neg']
          calc A + 1 + -((1 + 1) * I) + (-A + (1 + 1) * I)
              = (A + -A) + ((-((1 + 1) * I) + (1 + 1) * I) + 1) := by ac_rfl
            _ = 1 := by rw [add_neg_cancel, neg_add_cancel, zero_add, zero_add]
        rw [h2, one_mul]
      exact hfactor
    · rw [dif_neg h, dif_neg h, mul_zero, sub_self]
  cHF := fun v => by
    funext i; dsimp only [vSub, vSmul, sl2IrrepH, dualWeylCocycleF]
    by_cases h : 0 < i.val
    · rw [dif_pos h, dif_pos h]
      rw [natCast_succ a, natCast_sub' (by omega : 1 ≤ i.val), Nat.cast_one]
      generalize (lam * altSign a * (i.val : k)) = C; generalize (v ⟨i.val - 1, by omega⟩) = V
      generalize (a : k) = A; generalize (i.val : k) = I
      have h1 : C * ((A - (1 + 1) * (I - 1)) * V) = (A - (1 + 1) * (I - 1)) * (C * V) := by ac_rfl
      rw [h1, ← sub_mul]
      have h2 : (A + 1 - (1 + 1) * I) - (A - (1 + 1) * (I - 1)) = -1 := by
        rw [mul_sub, mul_one]
        simp only [sub_eq_add_neg, neg_add', neg_neg']
        calc A + 1 + -((1 + 1) * I) + (-A + ((1 + 1) * I + (-1 + -1)))
            = (A + -A) + ((-((1 + 1) * I) + (1 + 1) * I) + ((1 + -1) + -1)) := by ac_rfl
          _ = -1 := by rw [add_neg_cancel, neg_add_cancel, add_neg_cancel, zero_add, zero_add, zero_add]
      rw [h2]
    · rw [dif_neg h, dif_neg h, mul_zero, sub_self, mul_zero]

/-- Part 2a: Weyl extension exists and splits iff lam = 0. -/
private lemma weylExt_exists (hchar : IsCharZeroField k) (ζ : k) (a : Nat) (lam : k) :
    ∃ (M : LusMod k ζ ((a + 1) + (a + 2)))
      (S : LusSES (frobPullbackMod (k := k) ζ a) M (frobPullbackMod (k := k) ζ (a + 1))),
      IsCocycleExt (a + 1) a (weylCocycleE (a + 1) lam) (weylCocycleF (a + 1) lam) M S ∧
      (Splits S ↔ lam = 0) := by
  have hpar : (altSign (k := k) a) = -(altSign (k := k) (a + 1)) := by
    rw [altSign_succ, neg_neg']
  let hc := weylCocycle_valid (k := k) a lam
  refine ⟨cocycleExtMod ζ hpar hc, cocycleExtSES ζ hpar hc, cocycleExt_spec ζ hpar hc, ?_⟩
  rw [cocycleExt_splits_iff hchar hpar _ _ (cocycleExt_spec ζ hpar hc)]
  constructor
  · rintro ⟨_, hF⟩
    have h1 := congrFun (hF (vBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
    dsimp only [weylCocycleF, vBasis] at h1
    rw [if_pos rfl, mul_one] at h1; exact h1
  · intro hlam; subst hlam
    exact ⟨fun _ => by funext _; dsimp only [weylCocycleE]; rw [zero_mul, neg_zero, zero_mul],
           fun _ => by funext _; dsimp only [weylCocycleF]; rw [zero_mul]⟩

/-- Part 2b: Dual-Weyl extension exists and splits iff lam = 0. -/
private lemma dualWeylExt_exists (hchar : IsCharZeroField k) (ζ : k) (a : Nat) (lam : k) :
    ∃ (M : LusMod k ζ ((a + 2) + (a + 1)))
      (S : LusSES (frobPullbackMod (k := k) ζ (a + 1)) M (frobPullbackMod (k := k) ζ a)),
      IsCocycleExt a (a + 1) (dualWeylCocycleE a lam) (dualWeylCocycleF a lam) M S ∧
      (Splits S ↔ lam = 0) := by
  have hpar : (altSign (k := k) (a + 1)) = -(altSign (k := k) a) := altSign_succ a
  let hc := dualWeylCocycle_valid (k := k) a lam
  refine ⟨cocycleExtMod ζ hpar hc, cocycleExtSES ζ hpar hc, cocycleExt_spec ζ hpar hc, ?_⟩
  rw [cocycleExt_splits_iff hchar hpar _ _ (cocycleExt_spec ζ hpar hc)]
  constructor
  · rintro ⟨hE, _⟩
    have h1 := congrFun (hE (vBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
    dsimp only [dualWeylCocycleE, vBasis] at h1
    rw [dif_pos (by omega), if_pos rfl, mul_one, Nat.sub_zero] at h1
    rcases mul_eq_zero' h1 with hlam | ha1
    · exact hlam
    · exact absurd ha1 (hchar a)
  · intro hlam; subst hlam
    exact ⟨fun _ => by funext i; dsimp only [dualWeylCocycleE]; split <;> simp only [zero_mul],
           fun _ => by funext i; dsimp only [dualWeylCocycleF]; split <;> simp only [zero_mul]⟩

/-- Difference of two valid cocycles is a valid cocycle. -/
private lemma validCocycle_sub {a b : Nat}
    {phiE1 phiF1 phiE2 phiF2 : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc1 : IsValidCocycle a b phiE1 phiF1) (hc2 : IsValidCocycle a b phiE2 phiF2) :
    IsValidCocycle a b (fun v => vSub (phiE1 v) (phiE2 v)) (fun v => vSub (phiF1 v) (phiF2 v)) where
  linE := ⟨fun u v => by
      dsimp only; rw [hc1.linE.1, hc2.linE.1]; funext p; dsimp only [vSub, vAdd]
      simp only [sub_eq_add_neg, neg_add']; ac_rfl,
    fun c v => by
      dsimp only; rw [hc1.linE.2, hc2.linE.2]; funext p; dsimp only [vSub, vSmul]; exact (mul_sub _ _ _).symm⟩
  linF := ⟨fun u v => by
      dsimp only; rw [hc1.linF.1, hc2.linF.1]; funext p; dsimp only [vSub, vAdd]
      simp only [sub_eq_add_neg, neg_add']; ac_rfl,
    fun c v => by
      dsimp only; rw [hc1.linF.2, hc2.linF.2]; funext p; dsimp only [vSub, vSmul]; exact (mul_sub _ _ _).symm⟩
  cE2E := fun v => by rw [lin_sub (sl2IrrepE_lin b), hc1.cE2E, hc2.cE2E]
  cF2F := fun v => by rw [lin_sub (sl2IrrepF_lin b), hc1.cF2F, hc2.cF2F]
  cE2F := fun v => by
    rw [lin_sub (sl2IrrepE_lin b)]
    funext p; have h1 := congrFun (hc1.cE2F v) p; have h2 := congrFun (hc2.cE2F v) p
    dsimp only [vSub, vSmul] at h1 h2 ⊢
    rw [mul_sub, ← h1, ← h2]
    generalize sl2IrrepE k b (phiF1 v) p = x1; generalize sl2IrrepE k b (phiF2 v) p = x2
    generalize phiF1 (sl2IrrepE k a v) p = x3; generalize phiF2 (sl2IrrepE k a v) p = x4
    simp only [sub_eq_add_neg, neg_add', neg_neg']
    calc x1 + -x2 + (-x3 + x4) = x1 + (x4 + (-x3 + -x2)) := by ac_rfl
      _ = x1 + (x4 + (-x2 + -x3)) := by rw [add_comm (-x3) (-x2)]
      _ = x1 + -x3 + (-x2 + x4) := by ac_rfl
  cF2E := fun v => by
    rw [lin_sub (sl2IrrepF_lin b)]
    funext p; have h1 := congrFun (hc1.cF2E v) p; have h2 := congrFun (hc2.cF2E v) p
    dsimp only [vSub, vSmul] at h1 h2 ⊢
    rw [mul_sub, ← h1, ← h2]
    generalize sl2IrrepF k b (phiE1 v) p = x1; generalize sl2IrrepF k b (phiE2 v) p = x2
    generalize phiE1 (sl2IrrepF k a v) p = x3; generalize phiE2 (sl2IrrepF k a v) p = x4
    simp only [sub_eq_add_neg, neg_add', neg_neg']
    calc x1 + -x2 + (-x3 + x4) = x1 + (x4 + (-x3 + -x2)) := by ac_rfl
      _ = x1 + (x4 + (-x2 + -x3)) := by rw [add_comm (-x3) (-x2)]
      _ = x1 + -x3 + (-x2 + x4) := by ac_rfl
  cHE := fun v => by
    rw [lin_sub (sl2IrrepH_lin b)]
    funext p; have h1 := congrFun (hc1.cHE v) p; have h2 := congrFun (hc2.cHE v) p
    dsimp only [vSub] at h1 h2 ⊢
    rw [← h1, ← h2]
    generalize sl2IrrepH k b (phiE1 v) p = x1; generalize sl2IrrepH k b (phiE2 v) p = x2
    generalize phiE1 (sl2IrrepH k a v) p = x3; generalize phiE2 (sl2IrrepH k a v) p = x4
    simp only [sub_eq_add_neg, neg_add', neg_neg']
    calc x1 + -x2 + (-x3 + x4) = x1 + (x4 + (-x3 + -x2)) := by ac_rfl
      _ = x1 + (x4 + (-x2 + -x3)) := by rw [add_comm (-x3) (-x2)]
      _ = x1 + -x3 + (-x2 + x4) := by ac_rfl
  cHF := fun v => by
    rw [lin_sub (sl2IrrepH_lin b)]
    funext p; have h1 := congrFun (hc1.cHF v) p; have h2 := congrFun (hc2.cHF v) p
    dsimp only [vSub, vSmul] at h1 h2 ⊢
    rw [mul_sub, ← h1, ← h2]
    generalize sl2IrrepH k b (phiF1 v) p = x1; generalize sl2IrrepH k b (phiF2 v) p = x2
    generalize phiF1 (sl2IrrepH k a v) p = x3; generalize phiF2 (sl2IrrepH k a v) p = x4
    simp only [sub_eq_add_neg, neg_add', neg_neg']
    calc x1 + -x2 + (-x3 + x4) = x1 + (x4 + (-x3 + -x2)) := by ac_rfl
      _ = x1 + (x4 + (-x2 + -x3)) := by rw [add_comm (-x3) (-x2)]
      _ = x1 + -x3 + (-x2 + x4) := by ac_rfl

/-- Uniqueness lemma: if a valid cocycle vanishes on v_0, it vanishes identically. -/
private lemma cocycle_zero_of_basis0 (hchar : IsCharZeroField k) {a b : Nat}
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF)
    (hE0 : phiE (vBasis ⟨0, by omega⟩) = fun _ => 0)
    (hF0 : phiF (vBasis ⟨0, by omega⟩) = fun _ => 0) :
    (∀ v, phiE v = fun _ => 0) ∧ (∀ v, phiF v = fun _ => 0) := by
  have hind : ∀ r (hr : r < a + 1),
      phiE (vBasis ⟨r, hr⟩) = (fun _ => 0) ∧ phiF (vBasis ⟨r, hr⟩) = (fun _ => 0) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨hE0, hF0⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨hEr, hFr⟩
      have hFstep : sl2IrrepF k a (vBasis ⟨r, by omega⟩) =
          vSmul ((r + 1 : Nat) : k) (vBasis ⟨r + 1, hr⟩) := by
        rw [sl2IrrepF_basis, dif_pos hr]
      have hFsucc : phiF (vBasis ⟨r + 1, hr⟩) = fun _ => 0 := by
        have h1 := hc.cF2F (vBasis ⟨r, by omega⟩)
        rw [hFr, lin_zero (sl2IrrepF_lin b), hFstep, hc.linF.2] at h1
        have h2 := congrArg (vSmul (((r + 1 : Nat) : k)⁻¹)) h1.symm
        rw [vSmul_smul, inv_mul_cancel₀' (hchar r), one_vSmul, vSmul_zero] at h2
        exact h2
      have hEsucc : phiE (vBasis ⟨r + 1, hr⟩) = fun _ => 0 := by
        have h1 := hc.cF2E (vBasis ⟨r, by omega⟩)
        rw [hEr, lin_zero (sl2IrrepF_lin b), hFr, vSmul_zero, hFstep, hc.linE.2] at h1
        have h1' : vSmul ((r + 1 : Nat) : k) (phiE (vBasis ⟨r + 1, hr⟩)) = fun _ => 0 := by
          funext p; have hp := congrFun h1 p; dsimp only [vSub] at hp
          rw [zero_sub] at hp
          calc vSmul ((r + 1 : Nat) : k) (phiE (vBasis ⟨r + 1, hr⟩)) p
              = -(-(vSmul ((r + 1 : Nat) : k) (phiE (vBasis ⟨r + 1, hr⟩)) p)) := (neg_neg' _).symm
            _ = -0 := by rw [hp]
            _ = 0 := neg_zero
        have h2 := congrArg (vSmul (((r + 1 : Nat) : k)⁻¹)) h1'
        rw [vSmul_smul, inv_mul_cancel₀' (hchar r), one_vSmul, vSmul_zero] at h2
        exact h2
      exact ⟨hEsucc, hFsucc⟩
  have hzero_lin : IsKLinear (fun (_ : Fin (a + 1) → k) => (fun (_ : Fin (b + 1)) => (0 : k))) :=
    ⟨fun _ _ => (vAdd_zero _).symm, fun _ _ => (vSmul_zero _).symm⟩
  exact ⟨lin_ext_basis hc.linE hzero_lin (fun r => (hind r.val r.isLt).1),
         lin_ext_basis hc.linF hzero_lin (fun r => (hind r.val r.isLt).2)⟩

/-- Helper: if b ≠ a + 1 then phiE(v_0) = 0; if also a ≠ b + 1 then phiF(v_0) = 0. -/
private lemma cocycle_basis0_E (hchar : IsCharZeroField k) {a b : Nat}
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF) :
    phiE (vBasis ⟨0, by omega⟩) = vSmul (phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩) (vBasis ⟨0, by omega⟩) := by
  apply sl2Irrep_kerE hchar b
  rw [hc.cE2E, sl2IrrepE_basis, dif_neg (by dsimp only; omega), lin_zero hc.linE]

private lemma cocycle_basis0_E_zero_of_ne (hchar : IsCharZeroField k) {a b : Nat}
    (hne : b ≠ a + 1)
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF) :
    phiE (vBasis ⟨0, by omega⟩) = fun _ => 0 := by
  have hw := cocycle_basis0_E hchar hc
  have hH := congrFun (hc.cHE (vBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
  rw [sl2IrrepH_basis, Nat.cast_zero, mul_zero, sub_zero', hc.linE.2] at hH
  rw [hw, (sl2IrrepH_lin b).2, sl2IrrepH_basis, Nat.cast_zero, mul_zero, sub_zero'] at hH
  dsimp only [vSub, vSmul, vBasis] at hH
  rw [if_pos rfl, mul_one, mul_comm (phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩) (b : k)] at hH
  have hsub : ((b : k) - ((a + 1 : Nat) : k)) * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ = 0 := by
    rw [natCast_succ a, sub_mul, add_mul, one_mul]
    calc (b : k) * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ -
          ((a : k) * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ + phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩)
        = ((b : k) * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ -
           (a : k) * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩) -
          phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ := by
            simp only [sub_eq_add_neg, neg_add']; ac_rfl
      _ = 0 := by rw [mul_one] at hH; rw [hH, sub_self]
  rcases mul_eq_zero' hsub with hba | hc0
  · exact absurd (natCast_inj hchar (sub_eq_zero' hba)) hne
  · rw [hw, hc0, zero_vSmul]

private lemma cocycle_basis0_F_zero_of_E0 (hchar : IsCharZeroField k) {a b : Nat}
    (hne : a ≠ b + 1)
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF)
    (hE0 : phiE (vBasis ⟨0, by omega⟩) = fun _ => 0) :
    phiF (vBasis ⟨0, by omega⟩) = fun _ => 0 := by
  have hEF : sl2IrrepE k b (phiF (vBasis ⟨0, by omega⟩)) = fun _ => 0 := by
    have h1 := hc.cE2F (vBasis ⟨0, by omega⟩)
    rw [sl2IrrepE_basis, dif_neg (by dsimp only; omega), lin_zero hc.linF, hE0, vSmul_zero] at h1
    funext p; have hp := congrFun h1 p; dsimp only [vSub] at hp; rw [sub_zero'] at hp; exact hp
  have hw := sl2Irrep_kerE hchar b _ hEF
  have hH := congrFun (hc.cHF (vBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
  rw [sl2IrrepH_basis, Nat.cast_zero, mul_zero, sub_zero', hc.linF.2] at hH
  rw [hw, (sl2IrrepH_lin b).2, sl2IrrepH_basis, Nat.cast_zero, mul_zero, sub_zero'] at hH
  dsimp only [vSub, vSmul, vBasis] at hH
  rw [if_pos rfl, mul_one, neg_one_mul, mul_comm (phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩) (b : k)] at hH
  have hsub : (((b + 1 : Nat) : k) - (a : k)) * phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ = 0 := by
    rw [natCast_succ b, sub_mul, add_mul, one_mul]
    calc ((b : k) * phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ + phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩) -
          (a : k) * phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩
        = ((b : k) * phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ -
           (a : k) * phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩) +
          phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ := by
            simp only [sub_eq_add_neg]; ac_rfl
      _ = 0 := by rw [mul_one] at hH; rw [hH, neg_add_cancel]
  rcases mul_eq_zero' hsub with hba | hc0
  · exact absurd (natCast_inj hchar (sub_eq_zero' hba)).symm hne
  · rw [hw, hc0, zero_vSmul]

/-- Classification of valid cocycles in all three regimes. -/
private lemma cocycle_zero_of_far (hchar : IsCharZeroField k) {a b : Nat}
    (h1 : a ≠ b + 1) (h2 : b ≠ a + 1)
    {phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    (hc : IsValidCocycle a b phiE phiF) :
    (∀ v, phiE v = fun _ => 0) ∧ (∀ v, phiF v = fun _ => 0) := by
  have hE0 := cocycle_basis0_E_zero_of_ne hchar h2 hc
  have hF0 := cocycle_basis0_F_zero_of_E0 hchar h1 hc hE0
  exact cocycle_zero_of_basis0 hchar hc hE0 hF0

private lemma cocycle_weyl_unique (hchar : IsCharZeroField k) (a : Nat)
    {phiE phiF : (Fin (a + 2) → k) → (Fin (a + 1) → k)}
    (hc : IsValidCocycle (a + 1) a phiE phiF) :
    ∃ lam : k, (∀ v, phiE v = weylCocycleE (a + 1) lam v) ∧
               (∀ v, phiF v = weylCocycleF (a + 1) lam v) := by
  have hE0 := cocycle_basis0_E_zero_of_ne hchar (by omega : a ≠ (a + 1) + 1) hc
  have hEF : sl2IrrepE k a (phiF (vBasis ⟨0, by omega⟩)) = fun _ => 0 := by
    have h1 := hc.cE2F (vBasis ⟨0, by omega⟩)
    rw [sl2IrrepE_basis, dif_neg (by dsimp only; omega), lin_zero hc.linF, hE0, vSmul_zero] at h1
    funext p; have hp := congrFun h1 p; dsimp only [vSub] at hp; rw [sub_zero'] at hp; exact hp
  have hwF := sl2Irrep_kerE hchar a _ hEF
  let lam : k := phiF (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩
  have hdiff := validCocycle_sub hc (weylCocycle_valid a lam)
  have hdE0 : vSub (phiE (vBasis ⟨0, by omega⟩)) (weylCocycleE (a + 1) lam (vBasis ⟨0, by omega⟩)) = fun _ => 0 := by
    rw [hE0]; funext i; dsimp only [vSub, weylCocycleE, vBasis]
    rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega), mul_zero, sub_self]
  have hdF0 : vSub (phiF (vBasis ⟨0, by omega⟩)) (weylCocycleF (a + 1) lam (vBasis ⟨0, by omega⟩)) = fun _ => 0 := by
    rw [hwF]; funext i; dsimp only [vSub, vSmul, weylCocycleF, vBasis, lam]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]; dsimp only; rw [if_pos rfl, if_pos rfl, mul_one, sub_self]
    · have hne1 : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
      have hne2 : (⟨i.val, by omega⟩ : Fin (a + 2)) ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
      rw [if_neg hne1, if_neg hne2, mul_zero, sub_self]
  rcases cocycle_zero_of_basis0 hchar hdiff hdE0 hdF0 with ⟨hE', hF'⟩
  refine ⟨lam, fun v => ?_, fun v => ?_⟩
  · funext i; exact sub_eq_zero' (congrFun (hE' v) i)
  · funext i; exact sub_eq_zero' (congrFun (hF' v) i)

private lemma cocycle_dualWeyl_unique (hchar : IsCharZeroField k) (a : Nat)
    {phiE phiF : (Fin (a + 1) → k) → (Fin (a + 2) → k)}
    (hc : IsValidCocycle a (a + 1) phiE phiF) :
    ∃ lam : k, (∀ v, phiE v = dualWeylCocycleE a lam v) ∧
               (∀ v, phiF v = dualWeylCocycleF a lam v) := by
  have hwE := cocycle_basis0_E hchar hc
  let lam : k := ((a + 1 : Nat) : k)⁻¹ * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩
  have hdiff := validCocycle_sub hc (dualWeylCocycle_valid a lam)
  have hdE0 : vSub (phiE (vBasis ⟨0, by omega⟩)) (dualWeylCocycleE a lam (vBasis ⟨0, by omega⟩)) = fun _ => 0 := by
    rw [hwE]; funext i; dsimp only [vSub, vSmul, dualWeylCocycleE, vBasis, lam]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]; dsimp only; rw [if_pos rfl, dif_pos (by omega : 0 < a + 1), if_pos rfl, mul_one, mul_one, Nat.sub_zero]
      have h1 : ((a + 1 : Nat) : k)⁻¹ * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ * ((a + 1 : Nat) : k) =
          phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ := by
        calc ((a + 1 : Nat) : k)⁻¹ * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ * ((a + 1 : Nat) : k)
            = (((a + 1 : Nat) : k)⁻¹ * ((a + 1 : Nat) : k)) * phiE (vBasis ⟨0, by omega⟩) ⟨0, by omega⟩ := by ac_rfl
          _ = _ := by rw [inv_mul_cancel₀' (hchar a), one_mul]
      rw [h1, sub_self]
    · have hne1 : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
      rw [if_neg hne1, mul_zero]
      by_cases hlt : i.val < a + 1
      · have hne2 : (⟨i.val, hlt⟩ : Fin (a + 1)) ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
        rw [dif_pos hlt, if_neg hne2, mul_zero, sub_self]
      · rw [dif_neg hlt, sub_self]
  have hdF0 := cocycle_basis0_F_zero_of_E0 hchar (by omega : a ≠ (a + 1) + 1) hdiff hdE0
  rcases cocycle_zero_of_basis0 hchar hdiff hdE0 hdF0 with ⟨hE', hF'⟩
  refine ⟨lam, fun v => ?_, fun v => ?_⟩
  · funext i; exact sub_eq_zero' (congrFun (hE' v) i)
  · funext i; exact sub_eq_zero' (congrFun (hF' v) i)

/-- Opposite-parity SES decomposition: for any LusSES (L b) M (L a) with altSign b = -altSign a,
    extract a valid cocycle (phiE, phiF) and prove ExtEquiv with any cocycle extension of (phiE, phiF). -/
private lemma opposite_parity_ses_decompose (hchar : IsCharZeroField k) {ζ : k} {a b m : Nat}
    (hpar : (altSign (k := k) b) = -(altSign (k := k) a))
    (M : LusMod k ζ m)
    (S : LusSES (frobPullbackMod (k := k) ζ b) M (frobPullbackMod (k := k) ζ a)) :
    ∃ (phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k)),
      IsValidCocycle a b phiE phiF ∧
      (∀ (MC : LusMod k ζ ((b + 1) + (a + 1)))
         (SC : LusSES (frobPullbackMod (k := k) ζ b) MC (frobPullbackMod (k := k) ζ a)),
        IsCocycleExt a b phiE phiF MC SC → ExtEquiv S SC) ∧
      ((∀ v, phiE v = fun _ => 0) ∧ (∀ v, phiF v = fun _ => 0) → Splits S) := by
  let s : k := altSign a
  have hs_sq : s * s = 1 := altSign_sq a
  -- Step 1: K^2 = 1 on M (from (K^2 - 1)^2 = 0 and K^4 = 1)
  have hK2 : ∀ x, M.opK (M.opK x) = x := by
    intro x
    let N : (Fin m → k) → (Fin m → k) := fun z => vSub (M.opK (M.opK z)) z
    have hNpi : ∀ z, S.π.toFun (N z) = fun _ => 0 := by
      intro z; dsimp only [N]
      rw [lin_sub S.π.lin, S.π.commK, S.π.commK]
      change vSub (vSmul s (vSmul s (S.π.toFun z))) (S.π.toFun z) = _
      rw [vSmul_smul, hs_sq, one_vSmul, vSub_self]
    have hN2 : ∀ z, N (N z) = fun _ => 0 := by
      intro z
      rcases (S.exact (N z)).mp (hNpi z) with ⟨u, hu⟩
      rw [← hu]; dsimp only [N]
      rw [← S.ι.commK, ← S.ι.commK]
      change vSub (S.ι.toFun (vSmul (altSign b) (vSmul (altSign b) u))) (S.ι.toFun u) = _
      rw [vSmul_smul, altSign_sq, one_vSmul, vSub_self]
    have hK2_eq : ∀ z, M.opK (M.opK z) = vAdd z (N z) := by
      intro z; funext p; dsimp only [vAdd, N, vSub]
      rw [add_comm, sub_add_cancel]
    have hK4 : M.opK (M.opK (M.opK (M.opK x))) = vAdd x (vSmul (1 + 1) (N x)) := by
      rw [hK2_eq x, M.linK.1, M.linK.1, hK2_eq x, hK2_eq (N x), hN2 x, vAdd_zero]
      funext p; dsimp only [vAdd, vSmul]
      rw [add_mul, one_mul, add_assoc]
    rw [M.rel_K4 x] at hK4
    have h2N : vSmul (1 + 1) (N x) = fun _ => 0 := by
      funext p; have hp := congrFun hK4 p; dsimp only [vAdd, vSmul] at hp
      have h1 : (x p + (1 + 1) * N x p) - x p = 0 := by rw [← hp, sub_self]
      rw [sub_eq_add_neg, add_comm (x p), add_assoc, add_neg_cancel, add_zero] at h1
      exact h1
    have hNx : N x = fun _ => 0 := by
      funext p; have hp := congrFun h2N p; dsimp only [vSmul] at hp
      rcases mul_eq_zero' hp with h20 | hval
      · exact absurd h20 (two_ne_zero hchar)
      · exact hval
    rw [hK2_eq x, hNx, vAdd_zero]
  have hKinv : ∀ x, M.opKinv x = M.opK x := by
    intro x
    calc M.opKinv x = M.opKinv (M.opK (M.opK x)) := by rw [hK2]
      _ = M.opK x := M.rel_KinvK (M.opK x)
  -- Step 2: Projections Pa = (1 + s K)/2 and Pb = (1 - s K)/2
  let inv2 : k := (1 + 1 : k)⁻¹
  have hinv2 : inv2 * (1 + 1 : k) = 1 := inv_mul_cancel₀' (two_ne_zero hchar)
  let Pa : (Fin m → k) → (Fin m → k) := fun x => vSmul inv2 (vAdd x (vSmul s (M.opK x)))
  let Pb : (Fin m → k) → (Fin m → k) := fun x => vSmul inv2 (vSub x (vSmul s (M.opK x)))
  have hPa_lin : IsKLinear Pa := smul_lin inv2 (add_lin id_lin (smul_lin s M.linK))
  have hPb_lin : IsKLinear Pb := by
    refine ⟨fun u v => ?_, fun c v => ?_⟩
    · dsimp only [Pb]; rw [M.linK.1, vSmul_add, ← vSmul_add]
      funext p; dsimp only [vSmul, vSub, vAdd]; rw [← mul_add]; congr 1
      rw [mul_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add']
      generalize u p = x1; generalize v p = x2; generalize s * M.opK u p = x3; generalize s * M.opK v p = x4
      calc x1 + x2 + (-x3 + -x4) = x1 + (x2 + (-x3 + -x4)) := by ac_rfl
        _ = x1 + (-x3 + (x2 + -x4)) := by rw [← add_assoc x2, add_comm x2 (-x3), add_assoc]
        _ = x1 + -x3 + (x2 + -x4) := by ac_rfl
    · dsimp only [Pb]; rw [M.linK.2, vSmul_smul, vSmul_smul, mul_comm s c, ← vSmul_smul]
      funext p; dsimp only [vSmul, vSub]; rw [mul_sub, mul_sub]; ac_rfl
  have hPa_add_Pb : ∀ x, vAdd (Pb x) (Pa x) = x := by
    intro x; funext p; dsimp only [vAdd, Pb, Pa, vSmul, vSub]
    rw [← mul_add, sub_eq_add_neg]
    calc inv2 * ((x p + -(s * M.opK x p)) + (x p + s * M.opK x p))
        = inv2 * ((x p + x p) + (-(s * M.opK x p) + s * M.opK x p)) := by ac_rfl
      _ = inv2 * ((1 + 1) * x p) := by rw [neg_add_cancel, add_zero, add_mul, one_mul]
      _ = x p := by rw [← mul_assoc, hinv2, one_mul]
  have hPa_ι : ∀ u, Pa (S.ι.toFun u) = fun _ => 0 := by
    intro u; dsimp only [Pa]; rw [← S.ι.commK]
    change vSmul inv2 (vAdd (S.ι.toFun u) (vSmul s (S.ι.toFun (vSmul (altSign b) u)))) = _
    rw [S.ι.lin.2, vSmul_smul, hpar, mul_neg, hs_sq]
    funext p; dsimp only [vSmul, vAdd]; rw [neg_one_mul, add_neg_cancel, mul_zero]
  have hPb_ι : ∀ u, Pb (S.ι.toFun u) = S.ι.toFun u := by
    intro u; have h := hPa_add_Pb (S.ι.toFun u); rw [hPa_ι, vAdd_zero] at h; exact h
  have hPa_pi : ∀ x, S.π.toFun (Pa x) = S.π.toFun x := by
    intro x; dsimp only [Pa]; rw [S.π.lin.2, S.π.lin.1, S.π.lin.2, S.π.commK]
    change vSmul inv2 (vAdd (S.π.toFun x) (vSmul s (vSmul s (S.π.toFun x)))) = _
    rw [vSmul_smul, hs_sq, one_vSmul]
    funext p; dsimp only [vSmul, vAdd]
    have h1 : S.π.toFun x p + S.π.toFun x p = (1 + 1) * S.π.toFun x p := by rw [add_mul, one_mul]
    rw [h1, ← mul_assoc, hinv2, one_mul]
  have hPb_pi : ∀ x, S.π.toFun (Pb x) = fun _ => 0 := by
    intro x; dsimp only [Pb]; rw [S.π.lin.2, lin_sub S.π.lin, S.π.lin.2, S.π.commK]
    change vSmul inv2 (vSub (S.π.toFun x) (vSmul s (vSmul s (S.π.toFun x)))) = _
    rw [vSmul_smul, hs_sq, one_vSmul, vSub_self, vSmul_zero]
  have hK_Pa : ∀ x, M.opK (Pa x) = vSmul s (Pa x) := by
    intro x; dsimp only [Pa]; rw [M.linK.2, M.linK.1, M.linK.2, hK2]
    funext p; dsimp only [vSmul, vAdd]
    rw [mul_add, mul_add, mul_add]
    have h1 : inv2 * (s * x p) = s * (inv2 * x p) := by ac_rfl
    have h2 : s * (inv2 * (s * M.opK x p)) = inv2 * M.opK x p := by
      calc s * (inv2 * (s * M.opK x p)) = inv2 * ((s * s) * M.opK x p) := by ac_rfl
        _ = inv2 * M.opK x p := by rw [hs_sq, one_mul]
    rw [h1, h2, add_comm]
  have hK_Pb : ∀ x, M.opK (Pb x) = vSmul (altSign b) (Pb x) := by
    intro x; dsimp only [Pb]; rw [M.linK.2, lin_sub M.linK, M.linK.2, hK2, hpar]
    funext p; dsimp only [vSmul, vSub]
    calc inv2 * (M.opK x p - s * x p) = inv2 * (M.opK x p - s * x p) := rfl
      _ = (-s) * (inv2 * (x p - s * M.opK x p)) := by
          rw [mul_sub, mul_sub, mul_sub]
          have h1 : (-s) * (inv2 * x p) = -(inv2 * (s * x p)) := by rw [neg_mul]; ac_rfl
          have h2 : (-s) * (inv2 * (s * M.opK x p)) = -(inv2 * M.opK x p) := by
            calc (-s) * (inv2 * (s * M.opK x p)) = -(inv2 * ((s * s) * M.opK x p)) := by rw [neg_mul]; ac_rfl
              _ = -(inv2 * M.opK x p) := by rw [hs_sq, one_mul]
          rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, neg_neg', add_comm]
  -- Step 3: Canonical section σ : V(a) → M and retraction q : M → V(b)
  have hσ_ex : ∀ y : Fin (a + 1) → k, ∃ z, S.π.toFun z = y ∧ Pa z = z := by
    intro y; rcases S.π_surj y with ⟨x, hx⟩
    refine ⟨Pa x, ?_, ?_⟩
    · rw [hPa_pi, hx]
    · change vSmul inv2 (vAdd (Pa x) (vSmul s (M.opK (Pa x)))) = Pa x
      rw [hK_Pa, vSmul_smul, hs_sq, one_vSmul]
      funext p; dsimp only [vSmul, vAdd]
      have h1 : Pa x p + Pa x p = (1 + 1) * Pa x p := by rw [add_mul, one_mul]
      rw [h1, ← mul_assoc, hinv2, one_mul]
  let σ : (Fin (a + 1) → k) → (Fin m → k) := fun y => Classical.choose (hσ_ex y)
  have hπσ : ∀ y, S.π.toFun (σ y) = y := fun y => (Classical.choose_spec (hσ_ex y)).1
  have hPaσ : ∀ y, Pa (σ y) = σ y := fun y => (Classical.choose_spec (hσ_ex y)).2
  have hσ_eq : ∀ x, Pa x = σ (S.π.toFun x) := by
    intro x
    have hdiff : S.π.toFun (vSub x (σ (S.π.toFun x))) = fun _ => 0 := by
      rw [lin_sub S.π.lin, hπσ, vSub_self]
    rcases (S.exact _).mp hdiff with ⟨u, hu⟩
    have h1 := congrArg Pa hu
    rw [hPa_ι, lin_sub hPa_lin, hPaσ] at h1
    funext p; exact (sub_eq_zero' (congrFun h1.symm p))
  have hσ_lin : IsKLinear σ := by
    constructor
    · intro y1 y2
      have h1 := hσ_eq (vAdd (σ y1) (σ y2))
      rw [S.π.lin.1, hπσ, hπσ, hPa_lin.1, hPaσ, hPaσ] at h1; exact h1.symm
    · intro c y
      have h1 := hσ_eq (vSmul c (σ y))
      rw [S.π.lin.2, hπσ, hPa_lin.2, hPaσ] at h1; exact h1.symm
  have hKσ : ∀ y, M.opK (σ y) = vSmul s (σ y) := fun y => by rw [← hPaσ y, hK_Pa]
  have hPa_commE2 : ∀ x, Pa (M.opE2 x) = M.opE2 (Pa x) := by
    intro x; dsimp only [Pa]; rw [M.linE2.2, M.linE2.1, M.linE2.2, M.rel_KE2]
  have hPa_commF2 : ∀ x, Pa (M.opF2 x) = M.opF2 (Pa x) := by
    intro x; dsimp only [Pa]; rw [M.linF2.2, M.linF2.1, M.linF2.2, M.rel_KF2]
  have hPa_commH : ∀ x, Pa (M.opH x) = M.opH (Pa x) := by
    intro x
    have hKH : M.opK (M.opH x) = M.opH (M.opK x) := by
      rw [M.rel_H_def x, M.rel_H_def (M.opK x), hK2, hK2, lin_sub M.linK,
          M.rel_KE2, M.rel_KF2, M.rel_KF2, M.rel_KE2]
    dsimp only [Pa]; rw [M.linH.2, M.linH.1, M.linH.2, hKH]
  have hσ_commE2 : ∀ y, σ (sl2IrrepE k a y) = M.opE2 (σ y) := by
    intro y
    have h1 := hσ_eq (M.opE2 (σ y))
    rw [S.π.commE2, hπσ, hPa_commE2, hPaσ] at h1; exact h1.symm
  have hσ_commF2 : ∀ y, σ (sl2IrrepF k a y) = M.opF2 (σ y) := by
    intro y
    have h1 := hσ_eq (M.opF2 (σ y))
    rw [S.π.commF2, hπσ, hPa_commF2, hPaσ] at h1; exact h1.symm
  have hσ_commH : ∀ y, σ (sl2IrrepH k a y) = M.opH (σ y) := by
    intro y
    have h1 := hσ_eq (M.opH (σ y))
    rw [S.π.commH, hπσ, hPa_commH, hPaσ] at h1; exact h1.symm
  -- Retraction q : M → V(b) with ι(q x) = Pb x
  let q : (Fin m → k) → (Fin (b + 1) → k) := fun x => Classical.choose ((S.exact (Pb x)).mp (hPb_pi x))
  have hιq : ∀ x, S.ι.toFun (q x) = Pb x := fun x => Classical.choose_spec ((S.exact (Pb x)).mp (hPb_pi x))
  have hq_ι : ∀ u, q (S.ι.toFun u) = u := fun u => S.ι_inj _ _ (by rw [hιq, hPb_ι])
  have hq_σ : ∀ y, q (σ y) = fun _ => 0 := fun y => S.ι_inj _ _ (by
    rw [hιq, lin_zero S.ι.lin]
    have h := hPa_add_Pb (σ y); rw [hPaσ] at h
    funext p; have hp := congrFun h p; dsimp only [vAdd] at hp
    have h1 : (Pb (σ y) p + σ y p) - σ y p = 0 := by rw [hp, sub_self]
    rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero] at h1; exact h1)
  have hq_lin : IsKLinear q := ⟨fun u v => S.ι_inj _ _ (by rw [S.ι.lin.1, hιq, hιq, hιq, hPb_lin.1]),
                                fun c v => S.ι_inj _ _ (by rw [S.ι.lin.2, hιq, hιq, hPb_lin.2])⟩
  have hdecomp : ∀ x, vAdd (S.ι.toFun (q x)) (σ (S.π.toFun x)) = x := fun x => by
    rw [hιq, ← hσ_eq, hPa_add_Pb]
  -- E and F kill im(ι) and map im(σ) into im(ι)
  have hE_ι : ∀ u, M.opE (S.ι.toFun u) = fun _ => 0 := fun u => by
    rw [← S.ι.commE]; exact lin_zero S.ι.lin
  have hF_ι : ∀ u, M.opF (S.ι.toFun u) = fun _ => 0 := fun u => by
    rw [← S.ι.commF]; exact lin_zero S.ι.lin
  have hE_pi : ∀ x, S.π.toFun (M.opE x) = fun _ => 0 := fun x => S.π.commE x
  have hF_pi : ∀ x, S.π.toFun (M.opF x) = fun _ => 0 := fun x => S.π.commF x
  have hE_in_ι : ∀ x, S.ι.toFun (q (M.opE x)) = M.opE x := fun x => by
    have h := hdecomp (M.opE x); rw [hE_pi, lin_zero hσ_lin, vAdd_zero] at h; exact h
  have hF_in_ι : ∀ x, S.ι.toFun (q (M.opF x)) = M.opF x := fun x => by
    have h := hdecomp (M.opF x); rw [hF_pi, lin_zero hσ_lin, vAdd_zero] at h; exact h
  -- Define phiE and phiF
  let phiE : (Fin (a + 1) → k) → (Fin (b + 1) → k) := fun y => q (M.opE (σ y))
  let phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k) := fun y => q (M.opF (σ y))
  have hE_eq : ∀ x, M.opE x = S.ι.toFun (phiE (S.π.toFun x)) := fun x => by
    calc M.opE x = M.opE (vAdd (S.ι.toFun (q x)) (σ (S.π.toFun x))) := by rw [hdecomp x]
      _ = M.opE (σ (S.π.toFun x)) := by rw [M.linE.1, hE_ι, zero_vAdd]
      _ = S.ι.toFun (phiE (S.π.toFun x)) := (hE_in_ι (σ (S.π.toFun x))).symm
  have hF_eq : ∀ x, M.opF x = S.ι.toFun (phiF (S.π.toFun x)) := fun x => by
    calc M.opF x = M.opF (vAdd (S.ι.toFun (q x)) (σ (S.π.toFun x))) := by rw [hdecomp x]
      _ = M.opF (σ (S.π.toFun x)) := by rw [M.linF.1, hF_ι, zero_vAdd]
      _ = S.ι.toFun (phiF (S.π.toFun x)) := (hF_in_ι (σ (S.π.toFun x))).symm
  have hvalid : IsValidCocycle a b phiE phiF :=
    { linE := ⟨fun u v => by dsimp only [phiE]; rw [hσ_lin.1, M.linE.1, hq_lin.1], fun c v => by dsimp only [phiE]; rw [hσ_lin.2, M.linE.2, hq_lin.2]⟩
      linF := ⟨fun u v => by dsimp only [phiF]; rw [hσ_lin.1, M.linF.1, hq_lin.1], fun c v => by dsimp only [phiF]; rw [hσ_lin.2, M.linF.2, hq_lin.2]⟩
      cE2E := fun y => S.ι_inj _ _ (by
        change S.ι.toFun ((frobPullbackMod (k := k) ζ b).opE2 (phiE y)) = S.ι.toFun (phiE (sl2IrrepE k a y))
        rw [S.ι.commE2, hE_in_ι, M.rel_E2E, hE_in_ι, hσ_commE2])
      cF2F := fun y => S.ι_inj _ _ (by
        change S.ι.toFun ((frobPullbackMod (k := k) ζ b).opF2 (phiF y)) = S.ι.toFun (phiF (sl2IrrepF k a y))
        rw [S.ι.commF2, hF_in_ι, M.rel_F2F, hF_in_ι, hσ_commF2])
      cE2F := fun y => S.ι_inj _ _ (by
        have h1 := M.rel_E2F (σ y)
        rw [hKinv, ← hE_in_ι (σ y), ← S.ι.commK, ← hF_in_ι (σ y), ← S.ι.commE2, ← hσ_commE2, ← hF_in_ι (σ (sl2IrrepE k a y))] at h1
        change vSmul (1 + 1) (vSub (S.ι.toFun (sl2IrrepE k b (phiF y))) (S.ι.toFun (phiF (sl2IrrepE k a y)))) =
               vSmul (-1) (vAdd (S.ι.toFun (vSmul (altSign b) (phiE y))) (S.ι.toFun (vSmul (altSign b) (phiE y)))) at h1
        rw [← lin_sub S.ι.lin, ← S.ι.lin.2, ← S.ι.lin.1, ← S.ι.lin.2] at h1
        have h2 := S.ι_inj _ _ h1
        have h3 := congrArg (vSmul inv2) h2
        rw [vSmul_smul, hinv2, one_vSmul] at h3
        congr 1; funext p; have hp := congrFun h3 p; dsimp only [vSmul, vAdd] at hp ⊢
        rw [hp]
        have hsum : altSign b * phiE y p + altSign b * phiE y p = (1 + 1) * (altSign b * phiE y p) := by
          rw [add_mul, one_mul]
        rw [hsum, neg_one_mul, mul_neg, ← mul_assoc, hinv2, one_mul, neg_mul])
      cF2E := fun y => S.ι_inj _ _ (by
        have h1 := M.rel_F2E (σ y)
        rw [hKinv, hKσ, M.linF.2, ← hF_in_ι (σ y), ← hE_in_ι (σ y), ← S.ι.commF2, ← hσ_commF2, ← hE_in_ι (σ (sl2IrrepF k a y))] at h1
        change vSmul (1 + 1) (vSub (S.ι.toFun (sl2IrrepF k b (phiE y))) (S.ι.toFun (phiE (sl2IrrepF k a y)))) =
               vAdd (vSmul s (S.ι.toFun (phiF y))) (vSmul s (S.ι.toFun (phiF y))) at h1
        rw [← lin_sub S.ι.lin, ← S.ι.lin.2, ← S.ι.lin.2, ← S.ι.lin.1] at h1
        have h2 := S.ι_inj _ _ h1
        have h3 := congrArg (vSmul inv2) h2
        rw [vSmul_smul, hinv2, one_vSmul] at h3
        congr 1; funext p; have hp := congrFun h3 p; dsimp only [vSmul, vAdd] at hp ⊢
        rw [hp]
        have hsum : s * phiF y p + s * phiF y p = (1 + 1) * (s * phiF y p) := by rw [add_mul, one_mul]
        rw [hsum, ← mul_assoc, hinv2, one_mul])
      cHE := fun y => S.ι_inj _ _ (by
        have h1 := M.rel_HE (σ y)
        rw [hK2, ← hE_in_ι (σ y), ← S.ι.commH, ← hσ_commH, ← hE_in_ι (σ (sl2IrrepH k a y))] at h1
        change vSmul (1 + 1) (vSub (S.ι.toFun (sl2IrrepH k b (phiE y))) (S.ι.toFun (phiE (sl2IrrepH k a y)))) =
               vAdd (S.ι.toFun (phiE y)) (S.ι.toFun (phiE y)) at h1
        rw [← lin_sub S.ι.lin, ← S.ι.lin.2, ← S.ι.lin.1] at h1
        have h2 := S.ι_inj _ _ h1
        have h3 := congrArg (vSmul inv2) h2
        rw [vSmul_smul, hinv2, one_vSmul] at h3
        congr 1; funext p; have hp := congrFun h3 p; dsimp only [vSmul, vAdd] at hp ⊢
        rw [hp]
        have hsum : phiE y p + phiE y p = (1 + 1) * phiE y p := by rw [add_mul, one_mul]
        rw [hsum, ← mul_assoc, hinv2, one_mul])
      cHF := fun y => S.ι_inj _ _ (by
        have h1 := M.rel_HF (σ y)
        rw [hK2, ← hF_in_ι (σ y), ← S.ι.commH, ← hσ_commH, ← hF_in_ι (σ (sl2IrrepH k a y))] at h1
        change vSmul (1 + 1) (vSub (S.ι.toFun (sl2IrrepH k b (phiF y))) (S.ι.toFun (phiF (sl2IrrepH k a y)))) =
               vSmul (-1) (vAdd (S.ι.toFun (phiF y)) (S.ι.toFun (phiF y))) at h1
        rw [← lin_sub S.ι.lin, ← S.ι.lin.2, ← S.ι.lin.1, ← S.ι.lin.2] at h1
        have h2 := S.ι_inj _ _ h1
        have h3 := congrArg (vSmul inv2) h2
        rw [vSmul_smul, hinv2, one_vSmul] at h3
        congr 1; funext p; have hp := congrFun h3 p; dsimp only [vSmul, vAdd] at hp ⊢
        rw [hp]
        have hsum : phiF y p + phiF y p = (1 + 1) * phiF y p := by rw [add_mul, one_mul]
        rw [hsum, neg_one_mul, mul_neg, ← mul_assoc, hinv2, one_mul, neg_one_mul]) }
  -- Helper: q commutes with E2, F2, H
  have hq_commE2 : ∀ x, q (M.opE2 x) = sl2IrrepE k b (q x) := fun x => S.ι_inj _ _ (by
    change S.ι.toFun (q (M.opE2 x)) = S.ι.toFun ((frobPullbackMod (k := k) ζ b).opE2 (q x))
    rw [hιq, S.ι.commE2, hιq]; dsimp only [Pb]; rw [M.linE2.2, lin_sub M.linE2, M.linE2.2, M.rel_KE2])
  have hq_commF2 : ∀ x, q (M.opF2 x) = sl2IrrepF k b (q x) := fun x => S.ι_inj _ _ (by
    change S.ι.toFun (q (M.opF2 x)) = S.ι.toFun ((frobPullbackMod (k := k) ζ b).opF2 (q x))
    rw [hιq, S.ι.commF2, hιq]; dsimp only [Pb]; rw [M.linF2.2, lin_sub M.linF2, M.linF2.2, M.rel_KF2])
  have hq_commH : ∀ x, q (M.opH x) = sl2IrrepH k b (q x) := fun x => S.ι_inj _ _ (by
    have hKH : M.opK (M.opH x) = M.opH (M.opK x) := by
      rw [M.rel_H_def x, M.rel_H_def (M.opK x), hK2, hK2, lin_sub M.linK,
          M.rel_KE2, M.rel_KF2, M.rel_KF2, M.rel_KE2]
    change S.ι.toFun (q (M.opH x)) = S.ι.toFun ((frobPullbackMod (k := k) ζ b).opH (q x))
    rw [hιq, S.ι.commH, hιq]; dsimp only [Pb]; rw [M.linH.2, lin_sub M.linH, M.linH.2, hKH])
  refine ⟨phiE, phiF, hvalid, ?_, ?_⟩
  · -- ExtEquiv S SC for any IsCocycleExt a b phiE phiF MC SC
    intro MC SC hSC
    rcases hSC with ⟨hCE, hCF, hCE2, hCF2, hCK, hCKinv, hCH, hCι, hCπ⟩
    let fFun : (Fin m → k) → (Fin ((b + 1) + (a + 1)) → k) := fun x => extPair (q x) (S.π.toFun x)
    let gFun : (Fin ((b + 1) + (a + 1)) → k) → (Fin m → k) := fun z => vAdd (S.ι.toFun (extBot z)) (σ (extTop z))
    have hfLin : IsKLinear fFun :=
      ⟨fun u v => by dsimp only [fFun]; rw [hq_lin.1, S.π.lin.1, extPair_add],
       fun c v => by dsimp only [fFun]; rw [hq_lin.2, S.π.lin.2, extPair_smul]⟩
    have hgLin : IsKLinear gFun :=
      ⟨fun u v => by
          dsimp only [gFun]
          change vAdd (S.ι.toFun (vAdd (extBot u) (extBot v))) (σ (vAdd (extTop u) (extTop v))) = _
          rw [S.ι.lin.1, hσ_lin.1]; funext p; dsimp only [vAdd]; ac_rfl,
       fun c v => by
          dsimp only [gFun]
          change vAdd (S.ι.toFun (vSmul c (extBot v))) (σ (vSmul c (extTop v))) = _
          rw [S.ι.lin.2, hσ_lin.2, vSmul_add]⟩
    have hgf : ∀ x, gFun (fFun x) = x := fun x => by
      dsimp only [gFun, fFun]; rw [extBot_pair, extTop_pair]; exact hdecomp x
    have hfg : ∀ z, fFun (gFun z) = z := fun z => by
      dsimp only [fFun, gFun]
      rw [hq_lin.1, hq_ι, hq_σ, vAdd_zero, S.π.lin.1, (S.exact _).mpr ⟨_, rfl⟩, zero_vAdd, hπσ]
      funext p; dsimp only [extPair, extBot, extTop]
      by_cases h : p.val < b + 1
      · rw [dif_pos h]
      · rw [dif_neg h]; exact congrArg z (Fin.ext (by dsimp only; omega))
    let hfHom : LusHom M MC :=
      { toFun := fFun, lin := hfLin
        commE := fun x => by
          funext p; dsimp only [fFun]; rw [hE_eq x, hq_ι, ← hE_eq x, hE_pi, hCE]
          have ht : (fun r : Fin (a + 1) => extPair (q x) (S.π.toFun x) ⟨b + 1 + r.val, by omega⟩) = S.π.toFun x := extTop_pair _ _
          rw [ht]; rfl
        commF := fun x => by
          funext p; dsimp only [fFun]; rw [hF_eq x, hq_ι, ← hF_eq x, hF_pi, hCF]
          have ht : (fun r : Fin (a + 1) => extPair (q x) (S.π.toFun x) ⟨b + 1 + r.val, by omega⟩) = S.π.toFun x := extTop_pair _ _
          rw [ht]; rfl
        commE2 := fun x => by
          funext p; dsimp only [fFun]; rw [hq_commE2, S.π.commE2, hCE2]
          have hb : (fun r : Fin (b + 1) => extPair (q x) (S.π.toFun x) ⟨r.val, by omega⟩) = q x := extBot_pair _ _
          have ht : (fun r : Fin (a + 1) => extPair (q x) (S.π.toFun x) ⟨b + 1 + r.val, by omega⟩) = S.π.toFun x := extTop_pair _ _
          rw [hb, ht]; rfl
        commF2 := fun x => by
          funext p; dsimp only [fFun]; rw [hq_commF2, S.π.commF2, hCF2]
          have hb : (fun r : Fin (b + 1) => extPair (q x) (S.π.toFun x) ⟨r.val, by omega⟩) = q x := extBot_pair _ _
          have ht : (fun r : Fin (a + 1) => extPair (q x) (S.π.toFun x) ⟨b + 1 + r.val, by omega⟩) = S.π.toFun x := extTop_pair _ _
          rw [hb, ht]; rfl
        commK := fun x => by
          have hqK : q (M.opK x) = vSmul (altSign b) (q x) := S.ι_inj _ _ (by
            rw [hιq, S.ι.lin.2, hιq]
            have h1 : Pb (M.opK x) = M.opK (Pb x) := by dsimp only [Pb]; rw [M.linK.2, lin_sub M.linK, M.linK.2]
            rw [h1, hK_Pb])
          funext p; dsimp only [fFun]; rw [hqK, S.π.commK, hCK]
          dsimp only [extPair, frobPullbackMod, vSmul]
          by_cases h : p.val < b + 1
          · simp only [dif_pos h, if_pos h]
          · simp only [dif_neg h, if_neg h]
        commKinv := fun x => by
          rw [hKinv]
          have hqK : q (M.opK x) = vSmul (altSign b) (q x) := S.ι_inj _ _ (by
            rw [hιq, S.ι.lin.2, hιq]
            have h1 : Pb (M.opK x) = M.opK (Pb x) := by dsimp only [Pb]; rw [M.linK.2, lin_sub M.linK, M.linK.2]
            rw [h1, hK_Pb])
          funext p; dsimp only [fFun]; rw [hqK, S.π.commK, hCKinv]
          dsimp only [extPair, frobPullbackMod, vSmul]
          by_cases h : p.val < b + 1
          · simp only [dif_pos h, if_pos h]
          · simp only [dif_neg h, if_neg h]
        commH := fun x => by
          funext p; dsimp only [fFun]; rw [hq_commH, S.π.commH, hCH]
          have hb : (fun r : Fin (b + 1) => extPair (q x) (S.π.toFun x) ⟨r.val, by omega⟩) = q x := extBot_pair _ _
          have ht : (fun r : Fin (a + 1) => extPair (q x) (S.π.toFun x) ⟨b + 1 + r.val, by omega⟩) = S.π.toFun x := extTop_pair _ _
          rw [hb, ht]; rfl }
    let hgHom : LusHom MC M :=
      { toFun := gFun, lin := hgLin
        commE := fun z => by rw [← hgf (M.opE (gFun z))]; have hc := hfHom.commE (gFun z); dsimp only [hfHom] at hc; rw [hc, hfg]
        commF := fun z => by rw [← hgf (M.opF (gFun z))]; have hc := hfHom.commF (gFun z); dsimp only [hfHom] at hc; rw [hc, hfg]
        commE2 := fun z => by rw [← hgf (M.opE2 (gFun z))]; have hc := hfHom.commE2 (gFun z); dsimp only [hfHom] at hc; rw [hc, hfg]
        commF2 := fun z => by rw [← hgf (M.opF2 (gFun z))]; have hc := hfHom.commF2 (gFun z); dsimp only [hfHom] at hc; rw [hc, hfg]
        commK := fun z => by rw [← hgf (M.opK (gFun z))]; have hc := hfHom.commK (gFun z); dsimp only [hfHom] at hc; rw [hc, hfg]
        commKinv := fun z => by rw [← hgf (M.opKinv (gFun z))]; have hc := hfHom.commKinv (gFun z); dsimp only [hfHom] at hc; rw [hc, hfg]
        commH := fun z => by rw [← hgf (M.opH (gFun z))]; have hc := hfHom.commH (gFun z); dsimp only [hfHom] at hc; rw [hc, hfg] }
    refine ⟨hfHom, hgHom, hgf, hfg, ?_, ?_⟩
    · intro u; funext p; dsimp only [hfHom, fFun]; rw [hq_ι, (S.exact _).mpr ⟨u, rfl⟩, hCι]; rfl
    · intro x; funext r; dsimp only [hfHom, fFun]; rw [hCπ]; exact congrFun (extTop_pair (q x) (S.π.toFun x)) r
  · -- If phiE = 0 and phiF = 0, σ is a LusHom splitting S
    rintro ⟨hE0, hF0⟩
    refine ⟨{
      toFun := σ, lin := hσ_lin
      commE := fun y => by rw [hE_eq, hπσ, hE0, lin_zero S.ι.lin]; exact lin_zero hσ_lin
      commF := fun y => by rw [hF_eq, hπσ, hF0, lin_zero S.ι.lin]; exact lin_zero hσ_lin
      commE2 := hσ_commE2
      commF2 := hσ_commF2
      commK := fun y => by change σ (vSmul s y) = M.opK (σ y); rw [hσ_lin.2, hKσ]
      commKinv := fun y => by change σ (vSmul s y) = M.opKinv (σ y); rw [hKinv, hσ_lin.2, hKσ]
      commH := hσ_commH }, hπσ⟩

/-- Part 3a: For |a - b| ≠ 1, every LusSES (L b) M (L a) splits. -/
private lemma frob_ses_splits_of_far (hchar : IsCharZeroField k) {ζ : k} {a b m : Nat}
    (M : LusMod k ζ m)
    (S : LusSES (frobPullbackMod (k := k) ζ b) M (frobPullbackMod (k := k) ζ a))
    (h1 : a ≠ b + 1) (h2 : b ≠ a + 1) : Splits S := by
  by_cases hpar : a % 2 = b % 2
  · -- Same parity: K = s • id, E = F = 0, reduce to classical sl2_ses_splits!
    let s : k := altSign a
    have hs_eq : (altSign (k := k) b) = s := ((altSign_eq_iff hchar b a).mpr hpar.symm)
    have hs_sq : s * s = 1 := altSign_sq a
    have hK_eq : ∀ x, M.opK x = vSmul s x := by
      intro x
      let N : (Fin m → k) → (Fin m → k) := fun z => vSub (M.opK z) (vSmul s z)
      have hNpi : ∀ z, S.π.toFun (N z) = fun _ => 0 := fun z => by
        dsimp only [N]; rw [lin_sub S.π.lin, S.π.commK, S.π.lin.2]; exact vSub_self _
      have hN2 : ∀ z, N (N z) = fun _ => 0 := fun z => by
        rcases (S.exact (N z)).mp (hNpi z) with ⟨u, hu⟩
        rw [← hu]; dsimp only [N]; rw [← S.ι.commK]
        change vSub (S.ι.toFun (vSmul (altSign b) u)) (vSmul s (S.ι.toFun u)) = _
        rw [hs_eq, S.ι.lin.2, vSub_self]
      have hKstep : ∀ z, M.opK z = vAdd (vSmul s z) (N z) := fun z => by
        funext p; dsimp only [vAdd, N, vSub]; rw [add_comm, sub_add_cancel]
      have hK4 : M.opK (M.opK (M.opK (M.opK x))) = vAdd x (vSmul (((1 + 1) * (1 + 1)) * s) (N x)) := by
        have hK2 : M.opK (M.opK x) = vAdd x (vSmul ((1 + 1) * s) (N x)) := by
          rw [hKstep x, M.linK.1, M.linK.2, hKstep x, hKstep (N x), hN2 x, vAdd_zero,
              vSmul_add, vSmul_smul, hs_sq, one_vSmul]
          funext p; dsimp only [vAdd, vSmul]; rw [add_mul, one_mul, add_mul]; ac_rfl
        have hK3 : M.opK (M.opK (M.opK x)) = vAdd (vSmul s x) (vSmul (1 + (1 + 1)) (N x)) := by
          rw [hK2, M.linK.1, M.linK.2, hKstep x, hKstep (N x), hN2 x, vAdd_zero,
              vSmul_smul, mul_assoc, hs_sq, mul_one]
          funext p; dsimp only [vAdd, vSmul]; simp only [add_mul, one_mul]; ac_rfl
        rw [hK3, M.linK.1, M.linK.2, M.linK.2, hKstep x, hKstep (N x), hN2 x, vAdd_zero,
            vSmul_add, vSmul_smul, hs_sq, one_vSmul, vSmul_smul]
        funext p; dsimp only [vAdd, vSmul]
        have h4 : ((1 + 1 : k) * (1 + 1)) * s = s + (1 + (1 + 1)) * s := by
          simp only [add_mul, mul_add, one_mul, mul_one]; ac_rfl
        rw [h4]; rw [add_mul s _ (N x p), add_assoc]
      rw [M.rel_K4 x] at hK4
      have h4N : vSmul (((1 + 1) * (1 + 1)) * s) (N x) = fun _ => 0 := by
        funext p; have hp := congrFun hK4 p; dsimp only [vAdd, vSmul] at hp
        have h1 : (x p + ((1 + 1) * (1 + 1)) * s * N x p) - x p = 0 := by rw [← hp, sub_self]
        rw [sub_eq_add_neg, add_comm (x p), add_assoc, add_neg_cancel, add_zero] at h1; exact h1
      have hNx : N x = fun _ => 0 := by
        funext p; have hp := congrFun h4N p; dsimp only [vSmul] at hp
        rcases mul_eq_zero' hp with hcoef | hval
        · exact absurd hcoef (mul_ne_zero' (mul_ne_zero' (two_ne_zero hchar) (two_ne_zero hchar)) (altSign_ne_zero a))
        · exact hval
      rw [hKstep x, hNx, vAdd_zero]
    have hKinv_eq : ∀ x, M.opKinv x = vSmul s x := fun x => by
      calc M.opKinv x = M.opKinv (vSmul (s * s) x) := by rw [hs_sq, one_vSmul]
        _ = vSmul s (M.opKinv (M.opK x)) := by rw [← vSmul_smul, M.linKinv.2, hK_eq]
        _ = vSmul s x := by rw [M.rel_KinvK]
    have hE0 : ∀ x, M.opE x = fun _ => 0 := fun x => by
      have h1 := M.rel_KE x; rw [hK_eq, hK_eq, M.linE.2, vSmul_smul] at h1
      funext p; have hp := congrFun h1 p; dsimp only [vSmul] at hp
      have h2 : ((1 + 1 : k) * s) * M.opE x p = 0 := by
        rw [add_mul, one_mul, add_mul]
        calc s * M.opE x p + s * M.opE x p = (-1 * s) * M.opE x p + s * M.opE x p := congrArg (· + _) hp
          _ = 0 := by rw [neg_one_mul, neg_mul, neg_add_cancel]
      rcases mul_eq_zero' h2 with h2s | hval
      · exact absurd h2s (mul_ne_zero' (two_ne_zero hchar) (altSign_ne_zero a))
      · exact hval
    have hF0 : ∀ x, M.opF x = fun _ => 0 := fun x => by
      have h1 := M.rel_KF x; rw [hK_eq, hK_eq, M.linF.2, vSmul_smul] at h1
      funext p; have hp := congrFun h1 p; dsimp only [vSmul] at hp
      have h2 : ((1 + 1 : k) * s) * M.opF x p = 0 := by
        rw [add_mul, one_mul, add_mul]
        calc s * M.opF x p + s * M.opF x p = (-1 * s) * M.opF x p + s * M.opF x p := congrArg (· + _) hp
          _ = 0 := by rw [neg_one_mul, neg_mul, neg_add_cancel]
      rcases mul_eq_zero' h2 with h2s | hval
      · exact absurd h2s (mul_ne_zero' (two_ne_zero hchar) (altSign_ne_zero a))
      · exact hval
    let Msl2 : Sl2Mod k m :=
      { opE := M.opE2, opF := M.opF2, opH := M.opH
        linE := M.linE2, linF := M.linF2, linH := M.linH
        rel_EF := fun v => by have h := M.rel_H_def v; rw [hK_eq, hK_eq, vSmul_smul, hs_sq, one_vSmul] at h; exact h.symm
        rel_HE := M.rel_HE2, rel_HF := M.rel_HF2 }
    let ιsl2 : Sl2Hom (sl2IrrepMod (k := k) b) Msl2 :=
      ⟨S.ι.toFun, S.ι.lin, S.ι.commE2, S.ι.commF2, S.ι.commH⟩
    let πsl2 : Sl2Hom Msl2 (sl2IrrepMod (k := k) a) :=
      ⟨S.π.toFun, S.π.lin, S.π.commE2, S.π.commF2, S.π.commH⟩
    rcases sl2_ses_splits hchar Msl2 ιsl2 πsl2 S.ι_inj S.π_surj S.exact with ⟨σ, hπσ⟩
    refine ⟨{
      toFun := σ.toFun, lin := σ.lin
      commE := fun v => by rw [hE0]; exact lin_zero σ.lin
      commF := fun v => by rw [hF0]; exact lin_zero σ.lin
      commE2 := σ.commE, commF2 := σ.commF
      commK := fun v => by rw [hK_eq]; exact σ.lin.2 s v
      commKinv := fun v => by rw [hKinv_eq]; exact σ.lin.2 s v
      commH := σ.commH }, hπσ⟩
  · -- Opposite parity: use opposite_parity_ses_decompose + cocycle_zero_of_far!
    have hpar' : (altSign (k := k) b) = -(altSign (k := k) a) := by
      dsimp only [altSign]
      by_cases ha : a % 2 = 0
      · have hb : b % 2 ≠ 0 := by omega
        rw [if_pos ha, if_neg hb]
      · have hb : b % 2 = 0 := by omega
        rw [if_neg ha, if_pos hb, neg_neg']
    rcases opposite_parity_ses_decompose hchar hpar' M S with ⟨phiE, phiF, hvalid, _, hsplit⟩
    exact hsplit (cocycle_zero_of_far hchar h1 h2 hvalid)

/-- Helper: ExtEquiv between two cocycle extensions with opposite K-eigenvalues forces equal cocycles. -/
private lemma cocycleExt_extEquiv_eq (hchar : IsCharZeroField k) {ζ : k} {a b : Nat}
    (hpar : (altSign (k := k) b) = -(altSign (k := k) a))
    {phiE1 phiF1 phiE2 phiF2 : (Fin (a + 1) → k) → (Fin (b + 1) → k)}
    {M1 M2 : LusMod k ζ ((b + 1) + (a + 1))}
    {S1 : LusSES (frobPullbackMod (k := k) ζ b) M1 (frobPullbackMod (k := k) ζ a)}
    {S2 : LusSES (frobPullbackMod (k := k) ζ b) M2 (frobPullbackMod (k := k) ζ a)}
    (h1 : IsCocycleExt a b phiE1 phiF1 M1 S1)
    (h2 : IsCocycleExt a b phiE2 phiF2 M2 S2)
    (heq : ExtEquiv S1 S2) :
    (∀ v, phiE1 v = phiE2 v) ∧ (∀ v, phiF1 v = phiF2 v) := by
  rcases h1 with ⟨h1E, h1F, _, _, h1K, _, _, h1ι, h1π⟩
  rcases h2 with ⟨h2E, h2F, _, _, h2K, _, _, h2ι, h2π⟩
  rcases heq with ⟨f, _, _, _, hfι, hfπ⟩
  have hf_top : ∀ v, f.toFun (extPair (fun _ => 0) v) = extPair (fun _ => 0) v := by
    intro v; funext p; dsimp only [extPair]
    by_cases h : p.val < b + 1
    · rw [dif_pos h]
      have hK1 : M1.opK (extPair (fun _ => 0) v) = vSmul (altSign a) (extPair (fun _ => 0) v) := by
        funext q; rw [h1K]; dsimp only [extPair, vSmul]
        by_cases hq : q.val < b + 1
        · rw [dif_pos hq, mul_zero, mul_zero]
        · rw [dif_neg hq, if_neg hq]
      have hKf := congrFun (f.commK (extPair (fun _ => 0) v)) p
      rw [hK1, f.lin.2, h2K, if_pos h, hpar] at hKf
      dsimp only [vSmul] at hKf
      have h2s : ((1 + 1 : k) * altSign a) * f.toFun (extPair (fun _ => 0) v) p = 0 := by
        rw [add_mul, one_mul, add_mul]
        calc altSign a * f.toFun (extPair (fun _ => 0) v) p + altSign a * f.toFun (extPair (fun _ => 0) v) p
            = -(altSign a) * f.toFun (extPair (fun _ => 0) v) p + altSign a * f.toFun (extPair (fun _ => 0) v) p := congrArg (· + _) hKf
          _ = 0 := by rw [neg_mul, neg_add_cancel]
      rcases mul_eq_zero' h2s with h2a | hval
      · exact absurd h2a (mul_ne_zero' (two_ne_zero hchar) (altSign_ne_zero a))
      · exact hval
    · rw [dif_neg h]
      have hpi := congrFun (hfπ (extPair (fun _ => 0) v)) ⟨p.val - (b + 1), by omega⟩
      rw [h2π, h1π] at hpi
      have heq1 : (⟨b + 1 + (p.val - (b + 1)), by omega⟩ : Fin ((b + 1) + (a + 1))) = p := Fin.ext (by dsimp only; omega)
      rw [heq1] at hpi; rw [hpi]; dsimp only [extPair]; rw [dif_neg h]
  constructor
  · intro v; funext i
    have h1' := congrFun (f.commE (extPair (fun _ => 0) v)) ⟨i.val, by omega⟩
    have hM1E : M1.opE (extPair (fun _ => 0) v) = S1.ι.toFun (phiE1 v) := by
      funext p; rw [h1E, h1ι]
      by_cases h : p.val < b + 1
      · rw [dif_pos h, dif_pos h]
        have ht : (fun r : Fin (a + 1) => extPair (a := a) (b := b) (fun _ => 0) v ⟨b + 1 + r.val, by omega⟩) = v := extTop_pair _ v
        rw [ht]
      · rw [dif_neg h, dif_neg h]
    rw [hM1E, hfι, h2ι, dif_pos (by dsimp only; omega), hf_top v, h2E, dif_pos (by dsimp only; omega)] at h1'
    have ht : (fun r : Fin (a + 1) => extPair (a := a) (b := b) (fun _ => 0) v ⟨b + 1 + r.val, by omega⟩) = v := extTop_pair _ v
    rw [ht] at h1'; exact h1'
  · intro v; funext i
    have h1' := congrFun (f.commF (extPair (fun _ => 0) v)) ⟨i.val, by omega⟩
    have hM1F : M1.opF (extPair (fun _ => 0) v) = S1.ι.toFun (phiF1 v) := by
      funext p; rw [h1F, h1ι]
      by_cases h : p.val < b + 1
      · rw [dif_pos h, dif_pos h]
        have ht : (fun r : Fin (a + 1) => extPair (a := a) (b := b) (fun _ => 0) v ⟨b + 1 + r.val, by omega⟩) = v := extTop_pair _ v
        rw [ht]
      · rw [dif_neg h, dif_neg h]
    rw [hM1F, hfι, h2ι, dif_pos (by dsimp only; omega), hf_top v, h2F, dif_pos (by dsimp only; omega)] at h1'
    have ht : (fun r : Fin (a + 1) => extPair (a := a) (b := b) (fun _ => 0) v ⟨b + 1 + r.val, by omega⟩) = v := extTop_pair _ v
    rw [ht] at h1'; exact h1'

private lemma extEquiv_symm {ζ : k} {nA nM1 nM2 nB : Nat}
    {A : LusMod k ζ nA} {M1 : LusMod k ζ nM1} {M2 : LusMod k ζ nM2} {B : LusMod k ζ nB}
    {S1 : LusSES A M1 B} {S2 : LusSES A M2 B}
    (h : ExtEquiv S1 S2) : ExtEquiv S2 S1 := by
  rcases h with ⟨f, g, hgf, hfg, hfι, hfπ⟩
  exact ⟨g, f, hfg, hgf, fun a => by rw [← hfι, hgf], fun m => by rw [← hfπ (g.toFun m), hfg]⟩

private lemma extEquiv_trans {ζ : k} {nA nM1 nM2 nM3 nB : Nat}
    {A : LusMod k ζ nA} {M1 : LusMod k ζ nM1} {M2 : LusMod k ζ nM2} {M3 : LusMod k ζ nM3}
    {B : LusMod k ζ nB}
    {S1 : LusSES A M1 B} {S2 : LusSES A M2 B} {S3 : LusSES A M3 B}
    (h12 : ExtEquiv S1 S2) (h23 : ExtEquiv S2 S3) : ExtEquiv S1 S3 := by
  rcases h12 with ⟨f1, g1, hgf1, hfg1, hf1ι, hf1π⟩
  rcases h23 with ⟨f2, g2, hgf2, hfg2, hf2ι, hf2π⟩
  refine ⟨⟨fun x => f2.toFun (f1.toFun x), comp_lin f1.lin f2.lin,
      fun v => by rw [f1.commE, f2.commE],
      fun v => by rw [f1.commF, f2.commF],
      fun v => by rw [f1.commE2, f2.commE2],
      fun v => by rw [f1.commF2, f2.commF2],
      fun v => by rw [f1.commK, f2.commK],
      fun v => by rw [f1.commKinv, f2.commKinv],
      fun v => by rw [f1.commH, f2.commH]⟩,
    ⟨fun y => g1.toFun (g2.toFun y), comp_lin g2.lin g1.lin,
      fun v => by rw [g2.commE, g1.commE],
      fun v => by rw [g2.commF, g1.commF],
      fun v => by rw [g2.commE2, g1.commE2],
      fun v => by rw [g2.commF2, g1.commF2],
      fun v => by rw [g2.commK, g1.commK],
      fun v => by rw [g2.commKinv, g1.commKinv],
      fun v => by rw [g2.commH, g1.commH]⟩,
    fun x => by dsimp only; rw [hgf2, hgf1],
    fun y => by dsimp only; rw [hfg1, hfg2],
    fun a => by dsimp only; rw [hf1ι, hf2ι],
    fun m => by dsimp only; rw [hf2π, hf1π]⟩

/-- Part 3b: Classification of Ext¹(L(2(a+1)), L(2a)) (Weyl extensions). -/
private lemma frob_ses_weyl_classify (hchar : IsCharZeroField k) {ζ : k} {a m : Nat}
    (M : LusMod k ζ m)
    (S : LusSES (frobPullbackMod (k := k) ζ a) M (frobPullbackMod (k := k) ζ (a + 1))) :
    ∃ lam : k,
      (∀ (MW : LusMod k ζ ((a + 1) + (a + 2)))
         (SW : LusSES (frobPullbackMod (k := k) ζ a) MW (frobPullbackMod (k := k) ζ (a + 1))),
        IsCocycleExt (a + 1) a (weylCocycleE (a + 1) lam) (weylCocycleF (a + 1) lam) MW SW →
        ExtEquiv S SW) ∧
      (∀ lam' : k,
        (∃ (MW : LusMod k ζ ((a + 1) + (a + 2)))
           (SW : LusSES (frobPullbackMod (k := k) ζ a) MW (frobPullbackMod (k := k) ζ (a + 1))),
          IsCocycleExt (a + 1) a (weylCocycleE (a + 1) lam') (weylCocycleF (a + 1) lam') MW SW ∧
          ExtEquiv S SW) → lam' = lam) := by
  have hpar : (altSign (k := k) a) = -(altSign (k := k) (a + 1)) := by rw [altSign_succ, neg_neg']
  rcases opposite_parity_ses_decompose hchar hpar M S with ⟨phiE, phiF, hvalid, hequiv, _⟩
  rcases cocycle_weyl_unique hchar a hvalid with ⟨lam, hEeq, hFeq⟩
  have hphiE : phiE = weylCocycleE (a + 1) lam := funext hEeq
  have hphiF : phiF = weylCocycleF (a + 1) lam := funext hFeq
  subst hphiE; subst hphiF
  refine ⟨lam, hequiv, ?_⟩
  rintro lam' ⟨MW', SW', hSW', hSSW'⟩
  rcases weylExt_exists hchar ζ a lam with ⟨MW, SW, hSW, _⟩
  have heq' : ExtEquiv SW' SW := extEquiv_trans (extEquiv_symm hSSW') (hequiv MW SW hSW)
  rcases cocycleExt_extEquiv_eq hchar hpar hSW' hSW heq' with ⟨_, hFeq'⟩
  have h1 := congrFun (hFeq' (vBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
  dsimp only [weylCocycleF, vBasis] at h1
  rw [if_pos rfl, mul_one, mul_one] at h1; exact h1

/-- Part 3c: Classification of Ext¹(L(2a), L(2(a+1))) (dual-Weyl extensions). -/
private lemma frob_ses_dualWeyl_classify (hchar : IsCharZeroField k) {ζ : k} {a m : Nat}
    (M : LusMod k ζ m)
    (S : LusSES (frobPullbackMod (k := k) ζ (a + 1)) M (frobPullbackMod (k := k) ζ a)) :
    ∃ lam : k,
      (∀ (MD : LusMod k ζ ((a + 2) + (a + 1)))
         (SD : LusSES (frobPullbackMod (k := k) ζ (a + 1)) MD (frobPullbackMod (k := k) ζ a)),
        IsCocycleExt a (a + 1) (dualWeylCocycleE a lam) (dualWeylCocycleF a lam) MD SD →
        ExtEquiv S SD) ∧
      (∀ lam' : k,
        (∃ (MD : LusMod k ζ ((a + 2) + (a + 1)))
           (SD : LusSES (frobPullbackMod (k := k) ζ (a + 1)) MD (frobPullbackMod (k := k) ζ a)),
          IsCocycleExt a (a + 1) (dualWeylCocycleE a lam') (dualWeylCocycleF a lam') MD SD ∧
          ExtEquiv S SD) → lam' = lam) := by
  have hpar : (altSign (k := k) (a + 1)) = -(altSign (k := k) a) := altSign_succ a
  rcases opposite_parity_ses_decompose hchar hpar M S with ⟨phiE, phiF, hvalid, hequiv, _⟩
  rcases cocycle_dualWeyl_unique hchar a hvalid with ⟨lam, hEeq, hFeq⟩
  have hphiE : phiE = dualWeylCocycleE a lam := funext hEeq
  have hphiF : phiF = dualWeylCocycleF a lam := funext hFeq
  subst hphiE; subst hphiF
  refine ⟨lam, hequiv, ?_⟩
  rintro lam' ⟨MD', SD', hSD', hSSD'⟩
  rcases dualWeylExt_exists hchar ζ a lam with ⟨MD, SD, hSD, _⟩
  have heq' : ExtEquiv SD' SD := extEquiv_trans (extEquiv_symm hSSD') (hequiv MD SD hSD)
  rcases cocycleExt_extEquiv_eq hchar hpar hSD' hSD heq' with ⟨hEeq', _⟩
  have h1 := congrFun (hEeq' (vBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
  dsimp only [dualWeylCocycleE, vBasis] at h1
  rw [dif_pos (by omega), dif_pos (by omega), if_pos rfl, mul_one, mul_one, Nat.sub_zero] at h1
  have hsub : (lam' - lam) * ((a + 1 : Nat) : k) = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero' hsub with hlam | ha1
  · exact sub_eq_zero' hlam
  · exact absurd ha1 (hchar a)

end CocycleAndPart2Part3


/-!
## 4. Part 4: Steinberg Block Semisimplicity and Main Theorem Assembly
-/

section SteinbergSemisimplicityAndMain

variable {k : Type} [Field k]

/-- Centrality of K² on any U_ζ^Lus(sl_2)-module. -/
private lemma lus_K2_commE {ζ : k} {m : Nat} (M : LusMod k ζ m) (x : Fin m → k) :
    M.opK (M.opK (M.opE x)) = M.opE (M.opK (M.opK x)) := by
  rw [M.rel_KE, M.linK.2, M.rel_KE, vSmul_smul, neg_mul_neg, one_mul, one_vSmul]

private lemma lus_K2_commF {ζ : k} {m : Nat} (M : LusMod k ζ m) (x : Fin m → k) :
    M.opK (M.opK (M.opF x)) = M.opF (M.opK (M.opK x)) := by
  rw [M.rel_KF, M.linK.2, M.rel_KF, vSmul_smul, neg_mul_neg, one_mul, one_vSmul]

private lemma lus_K2_commE2 {ζ : k} {m : Nat} (M : LusMod k ζ m) (x : Fin m → k) :
    M.opK (M.opK (M.opE2 x)) = M.opE2 (M.opK (M.opK x)) := by
  rw [M.rel_KE2, M.rel_KE2]

private lemma lus_K2_commF2 {ζ : k} {m : Nat} (M : LusMod k ζ m) (x : Fin m → k) :
    M.opK (M.opK (M.opF2 x)) = M.opF2 (M.opK (M.opK x)) := by
  rw [M.rel_KF2, M.rel_KF2]

private lemma lus_K2_commKinv {ζ : k} {m : Nat} (M : LusMod k ζ m) (x : Fin m → k) :
    M.opK (M.opK (M.opKinv x)) = M.opKinv (M.opK (M.opK x)) := by
  rw [M.rel_KKinv, M.rel_KinvK]

private lemma lus_K2_commH {ζ : k} {m : Nat} (M : LusMod k ζ m) (x : Fin m → k) :
    M.opK (M.opK (M.opH x)) = M.opH (M.opK (M.opK x)) := by
  rw [M.rel_H_def x, M.rel_H_def (M.opK (M.opK x)), M.rel_K4,
      lin_sub (comp_lin M.linK M.linK), lus_K2_commE2, lus_K2_commF2,
      lus_K2_commF2, lus_K2_commE2, M.rel_K4]

/-- Any mixed-block extension (K² = s on quotient B, K² = -s on submodule A, s² = 1) splits. -/
private lemma mixed_block_ses_splits (hchar : IsCharZeroField k) {ζ : k} {nA m nB : Nat}
    {A : LusMod k ζ nA} {M : LusMod k ζ m} {B : LusMod k ζ nB}
    (S : LusSES A M B) (s : k) (hs_sq : s * s = 1)
    (hA : ∀ u, A.opK (A.opK u) = vSmul (-s) u)
    (hB : ∀ y, B.opK (B.opK y) = vSmul s y) :
    Splits S := by
  let inv2 : k := (1 + 1 : k)⁻¹
  have hinv2 : inv2 * (1 + 1 : k) = 1 := inv_mul_cancel₀' (two_ne_zero hchar)
  let P : (Fin m → k) → (Fin m → k) := fun x => vSmul inv2 (vAdd x (vSmul s (M.opK (M.opK x))))
  have hP_lin : IsKLinear P := smul_lin inv2 (add_lin id_lin (smul_lin s (comp_lin M.linK M.linK)))
  have hP_idem : ∀ x, P (P x) = P x := by
    intro x; dsimp only [P]
    rw [M.linK.2, M.linK.2, M.linK.1, M.linK.1, M.linK.2, M.linK.2, M.rel_K4]
    funext p; dsimp only [vSmul, vAdd]
    have h1 : s * (inv2 * (M.opK (M.opK x) p + s * x p)) = inv2 * (s * M.opK (M.opK x) p + x p) := by
      rw [mul_add, mul_add, mul_add]; congr 1
      · ac_rfl
      · calc s * (inv2 * (s * x p)) = inv2 * ((s * s) * x p) := by ac_rfl
          _ = inv2 * x p := by rw [hs_sq, one_mul]
    rw [h1, ← mul_add, add_comm (s * M.opK (M.opK x) p) (x p)]
    have h2 : (x p + s * M.opK (M.opK x) p) + (x p + s * M.opK (M.opK x) p) =
        (1 + 1) * (x p + s * M.opK (M.opK x) p) := by rw [add_mul, one_mul]
    rw [h2, ← mul_assoc inv2 (1 + 1), hinv2, one_mul]
  have hP_ι : ∀ u, P (S.ι.toFun u) = fun _ => 0 := by
    intro u; dsimp only [P]; rw [← S.ι.commK, ← S.ι.commK, hA, S.ι.lin.2, vSmul_smul, mul_neg, hs_sq]
    funext p; dsimp only [vSmul, vAdd]; rw [neg_one_mul, add_neg_cancel, mul_zero]
  have hP_pi : ∀ x, S.π.toFun (P x) = S.π.toFun x := by
    intro x; dsimp only [P]; rw [S.π.lin.2, S.π.lin.1, S.π.lin.2, S.π.commK, S.π.commK, hB, vSmul_smul, hs_sq, one_vSmul]
    funext p; dsimp only [vSmul, vAdd]
    have h1 : S.π.toFun x p + S.π.toFun x p = (1 + 1) * S.π.toFun x p := by rw [add_mul, one_mul]
    rw [h1, ← mul_assoc, hinv2, one_mul]
  have hσ_ex : ∀ y, ∃ z, S.π.toFun z = y ∧ P z = z := by
    intro y; rcases S.π_surj y with ⟨x, hx⟩
    exact ⟨P x, by rw [hP_pi, hx], hP_idem x⟩
  let σ : (Fin nB → k) → (Fin m → k) := fun y => Classical.choose (hσ_ex y)
  have hπσ : ∀ y, S.π.toFun (σ y) = y := fun y => (Classical.choose_spec (hσ_ex y)).1
  have hPσ : ∀ y, P (σ y) = σ y := fun y => (Classical.choose_spec (hσ_ex y)).2
  have hσ_eq : ∀ x, P x = σ (S.π.toFun x) := by
    intro x
    have hdiff : S.π.toFun (vSub x (σ (S.π.toFun x))) = fun _ => 0 := by
      rw [lin_sub S.π.lin, hπσ, vSub_self]
    rcases (S.exact _).mp hdiff with ⟨u, hu⟩
    have h1 := congrArg P hu
    rw [hP_ι, lin_sub hP_lin, hPσ] at h1
    funext p; exact sub_eq_zero' (congrFun h1.symm p)
  have hσ_lin : IsKLinear σ := by
    constructor
    · intro y1 y2; have h1 := hσ_eq (vAdd (σ y1) (σ y2))
      rw [S.π.lin.1, hπσ, hπσ, hP_lin.1, hPσ, hPσ] at h1; exact h1.symm
    · intro c y; have h1 := hσ_eq (vSmul c (σ y))
      rw [S.π.lin.2, hπσ, hP_lin.2, hPσ] at h1; exact h1.symm
  refine ⟨{
    toFun := σ, lin := hσ_lin
    commE := fun y => by
      have h1 := hσ_eq (M.opE (σ y))
      have hP : P (M.opE (σ y)) = M.opE (P (σ y)) := by dsimp only [P]; rw [M.linE.2, M.linE.1, M.linE.2, lus_K2_commE]
      rw [S.π.commE, hπσ, hP, hPσ] at h1; exact h1.symm
    commF := fun y => by
      have h1 := hσ_eq (M.opF (σ y))
      have hP : P (M.opF (σ y)) = M.opF (P (σ y)) := by dsimp only [P]; rw [M.linF.2, M.linF.1, M.linF.2, lus_K2_commF]
      rw [S.π.commF, hπσ, hP, hPσ] at h1; exact h1.symm
    commE2 := fun y => by
      have h1 := hσ_eq (M.opE2 (σ y))
      have hP : P (M.opE2 (σ y)) = M.opE2 (P (σ y)) := by dsimp only [P]; rw [M.linE2.2, M.linE2.1, M.linE2.2, lus_K2_commE2]
      rw [S.π.commE2, hπσ, hP, hPσ] at h1; exact h1.symm
    commF2 := fun y => by
      have h1 := hσ_eq (M.opF2 (σ y))
      have hP : P (M.opF2 (σ y)) = M.opF2 (P (σ y)) := by dsimp only [P]; rw [M.linF2.2, M.linF2.1, M.linF2.2, lus_K2_commF2]
      rw [S.π.commF2, hπσ, hP, hPσ] at h1; exact h1.symm
    commK := fun y => by
      have h1 := hσ_eq (M.opK (σ y))
      have hP : P (M.opK (σ y)) = M.opK (P (σ y)) := by dsimp only [P]; rw [M.linK.2, M.linK.1, M.linK.2]
      rw [S.π.commK, hπσ, hP, hPσ] at h1; exact h1.symm
    commKinv := fun y => by
      have h1 := hσ_eq (M.opKinv (σ y))
      have hP : P (M.opKinv (σ y)) = M.opKinv (P (σ y)) := by dsimp only [P]; rw [M.linKinv.2, M.linKinv.1, M.linKinv.2, lus_K2_commKinv]
      rw [S.π.commKinv, hπσ, hP, hPσ] at h1; exact h1.symm
    commH := fun y => by
      have h1 := hσ_eq (M.opH (σ y))
      have hP : P (M.opH (σ y)) = M.opH (P (σ y)) := by dsimp only [P]; rw [M.linH.2, M.linH.1, M.linH.2, lus_K2_commH]
      rw [S.π.commH, hπσ, hP, hPσ] at h1; exact h1.symm }, hπσ⟩

private lemma frobPullback_K2 {ζ : k} (a : Nat) (v : Fin (a + 1) → k) :
    (frobPullbackMod (k := k) ζ a).opK ((frobPullbackMod (k := k) ζ a).opK v) = vSmul 1 v := by
  change vSmul (altSign a) (vSmul (altSign a) v) = vSmul 1 v
  rw [vSmul_smul, altSign_sq]

private lemma steinberg_K2 {ζ : k} (hζ : ζ * ζ = -1) (a : Nat) (v : Fin (2 * (a + 1)) → k) :
    (steinbergMod hζ a).opK ((steinbergMod hζ a).opK v) = vSmul (-1) v := by
  funext p; change stOpK ζ a (stOpK ζ a v) p = _
  dsimp only [stOpK, vSmul]; rw [← mul_assoc]
  by_cases h : p.val < a + 1
  · rw [if_pos h, hζ]
  · rw [if_neg h, neg_mul_neg, hζ]

/-- Part 4b & 4c: All mixed extensions between St and L split. -/
private lemma steinberg_frob_ses_splits (hchar : IsCharZeroField k) {ζ : k} (hζ : ζ * ζ = -1)
    {a b m : Nat} (M : LusMod k ζ m)
    (S : LusSES (steinbergMod hζ b) M (frobPullbackMod (k := k) ζ a)) : Splits S :=
  mixed_block_ses_splits hchar S 1 (one_mul 1) (steinberg_K2 hζ b) (frobPullback_K2 a)

private lemma frob_steinberg_ses_splits (hchar : IsCharZeroField k) {ζ : k} (hζ : ζ * ζ = -1)
    {a b m : Nat} (M : LusMod k ζ m)
    (S : LusSES (frobPullbackMod (k := k) ζ b) M (steinbergMod hζ a)) : Splits S :=
  mixed_block_ses_splits hchar S (-1) (by rw [neg_mul_neg, one_mul])
    (fun u => by rw [neg_neg']; exact frobPullback_K2 b u) (steinberg_K2 hζ a)

/-- Helper: classical sl_2 Casimir on steinbergMod acts as a(a+2) • id. -/
private def steinbergSl2Mod {ζ : k} (hζ : ζ * ζ = -1) (a : Nat) : Sl2Mod k (2 * (a + 1)) where
  opE := stOpE2 a
  opF := fun v => vSmul (-1) (stOpF2 a v)
  opH := stOpH a
  linE := stOpE2_lin a
  linF := smul_lin (-1) (stOpF2_lin a)
  linH := stOpH_lin a
  rel_EF := fun v => by
    have h := (steinbergMod hζ a).rel_H_def v
    change stOpH a v = stOpK ζ a (stOpK ζ a (vSub (stOpE2 a (stOpF2 a v)) (stOpF2 a (stOpE2 a v)))) at h
    have hK2 := steinberg_K2 hζ a (vSub (stOpE2 a (stOpF2 a v)) (stOpF2 a (stOpE2 a v)))
    change stOpK ζ a (stOpK ζ a _) = _ at hK2
    rw [hK2] at h; rw [h, (stOpE2_lin a).2]
    funext p; dsimp only [vSub, vSmul]; rw [neg_one_mul, neg_one_mul, neg_one_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add']
  rel_HE := (steinbergMod hζ a).rel_HE2
  rel_HF := fun v => by
    have h := (steinbergMod hζ a).rel_HF2 v
    change vSub (stOpH a (stOpF2 a v)) (stOpF2 a (stOpH a v)) = vSmul (-(1 + 1)) (stOpF2 a v) at h
    rw [(stOpH_lin a).2]
    funext p; have hp := congrFun h p; dsimp only [vSub, vSmul] at hp ⊢
    rw [← mul_sub, hp]; ac_rfl

private lemma sl2Casimir_steinberg {ζ : k} (hζ : ζ * ζ = -1) (a : Nat) (v : Fin (2 * (a + 1)) → k) :
    sl2Casimir (steinbergSl2Mod hζ a) v =
      vSmul (((a : Nat) : k) * (((a : Nat) : k) + (1 + 1))) v := by
  have hF : ∀ u p, (steinbergSl2Mod hζ a).opF u p =
      if h : p.val < a + 1 then sl2IrrepF k a (fun r => u ⟨r.val, by omega⟩) ⟨p.val, h⟩
      else sl2IrrepF k a (fun r => u ⟨a + 1 + r.val, by omega⟩) ⟨p.val - (a + 1), by omega⟩ := by
    intro u p; dsimp only [steinbergSl2Mod, vSmul, stOpF2]
    by_cases h : p.val < a + 1
    · simp only [dif_pos h, neg_one_mul, neg_neg']
    · simp only [dif_neg h, neg_one_mul, neg_neg']
  funext p; dsimp only [sl2Casimir, vAdd, vSmul]
  rw [hF]
  by_cases h : p.val < a + 1
  · rw [dif_pos h]; dsimp only [steinbergSl2Mod]
    have hE : (fun r : Fin (a + 1) => stOpE2 a v ⟨r.val, by omega⟩) = sl2IrrepE k a (fun r => v ⟨r.val, by omega⟩) := by
      funext r; dsimp only [stOpE2]; rw [dif_pos r.isLt]
    rw [hE]; change (1 + 1) * (1 + 1) * sl2IrrepF k a (sl2IrrepE k a _) ⟨p.val, h⟩ + (stOpH a (stOpH a v) p + (1 + 1) * stOpH a v p) = _
    dsimp only [stOpH]; rw [dif_pos h, dif_pos h]
    have hH' : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then sl2IrrepH k a (fun r_1 => v ⟨r_1.val, by omega⟩) ⟨r.val, h1⟩ else sl2IrrepH k a (fun r_1 => v ⟨a + 1 + r_1.val, by omega⟩) ⟨r.val - (a + 1), by omega⟩) = sl2IrrepH k a (fun r => v ⟨r.val, by omega⟩) := by
      funext r; rw [dif_pos r.isLt]
    rw [hH']
    exact congrFun (sl2Casimir_irrep a (fun r => v ⟨r.val, by omega⟩)) ⟨p.val, h⟩
  · rw [dif_neg h]; dsimp only [steinbergSl2Mod]
    have hE : (fun r : Fin (a + 1) => stOpE2 a v ⟨a + 1 + r.val, by omega⟩) = sl2IrrepE k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
      funext r; dsimp only [stOpE2]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hE]; change (1 + 1) * (1 + 1) * sl2IrrepF k a (sl2IrrepE k a _) ⟨p.val - (a + 1), by omega⟩ + (stOpH a (stOpH a v) p + (1 + 1) * stOpH a v p) = _
    dsimp only [stOpH]; rw [dif_neg h, dif_neg h]
    have hH' : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then sl2IrrepH k a (fun r_1 => v ⟨r_1.val, by omega⟩) ⟨a + 1 + r.val, h1⟩ else sl2IrrepH k a (fun r_1 => v ⟨a + 1 + r_1.val, by omega⟩) ⟨a + 1 + r.val - (a + 1), by omega⟩) = sl2IrrepH k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
      funext r; rw [dif_neg (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hH']
    have h1 := congrFun (sl2Casimir_irrep a (fun r => v ⟨a + 1 + r.val, by omega⟩)) ⟨p.val - (a + 1), by omega⟩
    have heq : (⟨a + 1 + (p.val - (a + 1)), by omega⟩ : Fin (2 * (a + 1))) = p := Fin.ext (by dsimp only; omega)
    dsimp only [vSmul] at h1; rw [heq] at h1; exact h1

/-- Part 4a: Every Steinberg-Steinberg extension 0 → St(b) → M → St(a) → 0 splits. -/
private lemma steinberg_ses_splits (hchar : IsCharZeroField k) {ζ : k} (hζ : ζ * ζ = -1)
    {a b m : Nat} (M : LusMod k ζ m)
    (S : LusSES (steinbergMod hζ b) M (steinbergMod hζ a)) : Splits S := by
  -- Step 1: K² = -1 on M
  have hK2 : ∀ x, M.opK (M.opK x) = vSmul (-1) x := by
    intro x
    let N : (Fin m → k) → (Fin m → k) := fun z => vAdd (M.opK (M.opK z)) z
    have hNpi : ∀ z, S.π.toFun (N z) = fun _ => 0 := fun z => by
      dsimp only [N]; rw [S.π.lin.1, S.π.commK, S.π.commK, steinberg_K2 hζ a]
      funext p; dsimp only [vAdd, vSmul]; rw [neg_one_mul, neg_add_cancel]
    have hN2 : ∀ z, N (N z) = fun _ => 0 := fun z => by
      rcases (S.exact (N z)).mp (hNpi z) with ⟨u, hu⟩
      rw [← hu]; dsimp only [N]; rw [← S.ι.commK, ← S.ι.commK, steinberg_K2 hζ b, S.ι.lin.2]
      funext p; dsimp only [vAdd, vSmul]; rw [neg_one_mul, neg_add_cancel]
    have hK2_eq : ∀ z, M.opK (M.opK z) = vAdd (vSmul (-1) z) (N z) := fun z => by
      funext p; dsimp only [vAdd, vSmul, N]
      rw [neg_one_mul, add_comm (M.opK (M.opK z) p), ← add_assoc, neg_add_cancel, zero_add]
    have hK4 : M.opK (M.opK (M.opK (M.opK x))) = vAdd x (vSmul (-(1 + 1)) (N x)) := by
      rw [hK2_eq x, M.linK.1, M.linK.1, M.linK.2, M.linK.2, hK2_eq x, hK2_eq (N x), hN2 x,
          vAdd_zero, vSmul_add, vSmul_smul, neg_mul_neg, one_mul, one_vSmul]
      funext p; dsimp only [vAdd, vSmul]
      rw [neg_one_mul, add_assoc, neg_mul, add_mul, one_mul, neg_add']
    rw [M.rel_K4 x] at hK4
    have hNx : N x = fun _ => 0 := by
      funext p; have hp := congrFun hK4 p; dsimp only [vAdd, vSmul] at hp
      have h1 : (-(1 + 1 : k)) * N x p = 0 := by
        have h2 : (x p + -(1 + 1) * N x p) - x p = 0 := by rw [← hp, sub_self]
        rw [sub_eq_add_neg, add_comm (x p), add_assoc, add_neg_cancel, add_zero] at h2; exact h2
      rcases mul_eq_zero' h1 with h20 | hval
      · exact absurd h20 (neg_ne_zero' (two_ne_zero hchar))
      · exact hval
    rw [hK2_eq x, hNx, vAdd_zero]
  have hKinv : ∀ x, M.opKinv x = vSmul (-1) (M.opK x) := fun x => by
    calc M.opKinv x = M.opKinv (vSmul (-1) (vSmul (-1) x)) := by rw [vSmul_smul, neg_mul_neg, one_mul, one_vSmul]
      _ = vSmul (-1) (M.opKinv (M.opK (M.opK x))) := by rw [← hK2 x, M.linKinv.2]
      _ = vSmul (-1) (M.opK x) := by rw [M.rel_KinvK]
  -- Step 2: E, F commute with E2, F2, H on M
  have hE2F : ∀ x, M.opE2 (M.opF x) = M.opF (M.opE2 x) := fun x => by
    have h := M.rel_E2F x; rw [hKinv] at h
    funext p; have hp := congrFun h p; dsimp only [vSmul, vSub, vAdd] at hp
    rw [neg_one_mul, neg_one_mul, add_neg_cancel, neg_zero] at hp
    rcases mul_eq_zero' hp with h20 | hdiff
    · exact absurd h20 (two_ne_zero hchar)
    · exact sub_eq_zero' hdiff
  have hF2E : ∀ x, M.opF2 (M.opE x) = M.opE (M.opF2 x) := fun x => by
    have h := M.rel_F2E x; rw [hKinv, M.linF.2] at h
    funext p; have hp := congrFun h p; dsimp only [vSmul, vSub, vAdd] at hp
    rw [neg_one_mul, add_neg_cancel] at hp
    rcases mul_eq_zero' hp with h20 | hdiff
    · exact absurd h20 (two_ne_zero hchar)
    · exact sub_eq_zero' hdiff
  have hHE : ∀ x, M.opH (M.opE x) = M.opE (M.opH x) := fun x => by
    have h := M.rel_HE x; rw [hK2] at h
    funext p; have hp := congrFun h p; dsimp only [vSmul, vSub, vAdd] at hp
    rw [neg_one_mul, add_neg_cancel] at hp
    rcases mul_eq_zero' hp with h20 | hdiff
    · exact absurd h20 (two_ne_zero hchar)
    · exact sub_eq_zero' hdiff
  have hHF : ∀ x, M.opH (M.opF x) = M.opF (M.opH x) := fun x => by
    have h := M.rel_HF x; rw [hK2] at h
    funext p; have hp := congrFun h p; dsimp only [vSmul, vSub, vAdd] at hp
    rw [neg_one_mul, neg_one_mul, add_neg_cancel, neg_zero] at hp
    rcases mul_eq_zero' hp with h20 | hdiff
    · exact absurd h20 (two_ne_zero hchar)
    · exact sub_eq_zero' hdiff
  -- Step 3: Underlying classical Sl2Mod on M: (E2, -F2, H)
  let Msl2 : Sl2Mod k m :=
    { opE := M.opE2
      opF := fun x => vSmul (-1) (M.opF2 x)
      opH := M.opH
      linE := M.linE2
      linF := smul_lin (-1) M.linF2
      linH := M.linH
      rel_EF := fun v => by
        have h := M.rel_H_def v; rw [hK2] at h; rw [h, M.linE2.2]
        funext p; dsimp only [vSub, vSmul]; rw [neg_one_mul, neg_one_mul, neg_one_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add']
      rel_HE := M.rel_HE2
      rel_HF := fun v => by
        have h := M.rel_HF2 v; rw [M.linH.2]
        funext p; have hp := congrFun h p; dsimp only [vSub, vSmul] at hp ⊢
        rw [← mul_sub, hp]; ac_rfl }
  let ιsl2 : Sl2Hom (steinbergSl2Mod hζ b) Msl2 :=
    ⟨S.ι.toFun, S.ι.lin, S.ι.commE2, fun v => by
      change S.ι.toFun (vSmul (-1) ((steinbergMod hζ b).opF2 v)) = vSmul (-1) (M.opF2 (S.ι.toFun v))
      rw [S.ι.lin.2, S.ι.commF2], S.ι.commH⟩
  let πsl2 : Sl2Hom Msl2 (steinbergSl2Mod hζ a) :=
    ⟨S.π.toFun, S.π.lin, S.π.commE2, fun v => by
      change S.π.toFun (vSmul (-1) (M.opF2 v)) = vSmul (-1) ((steinbergMod hζ a).opF2 (S.π.toFun v))
      rw [S.π.lin.2, S.π.commF2], S.π.commH⟩
  -- Case split: a ≠ b (Casimir splits directly!) vs a = b (P0-projected highest-weight lift!)
  by_cases hab : a ≠ b
  · let ca : k := ((a : Nat) : k) * (((a : Nat) : k) + (1 + 1))
    let cb : k := ((b : Nat) : k) * (((b : Nat) : k) + (1 + 1))
    have hdiff_ne : ca - cb ≠ 0 := fun h => casimir_eig_ne hchar hab (sub_eq_zero' h)
    let P : (Fin m → k) → (Fin m → k) :=
      fun x => vSmul ((ca - cb)⁻¹) (vSub (sl2Casimir Msl2 x) (vSmul cb x))
    have hP_lin : IsKLinear P := by
      refine ⟨fun u v => ?_, fun c v => ?_⟩
      · dsimp only [P]; rw [(sl2Casimir_lin Msl2).1, vSmul_add]
        funext p; dsimp only [vSmul, vSub, vAdd]; rw [← mul_add (ca - cb)⁻¹]; congr 1
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add']
        generalize sl2Casimir Msl2 u p = x1; generalize sl2Casimir Msl2 v p = x2
        generalize cb * u p = x3; generalize cb * v p = x4
        calc x1 + x2 + (-x3 + -x4) = x1 + (x2 + (-x3 + -x4)) := by ac_rfl
          _ = x1 + (-x3 + (x2 + -x4)) := by rw [← add_assoc x2, add_comm x2 (-x3), add_assoc]
          _ = x1 + -x3 + (x2 + -x4) := by ac_rfl
      · dsimp only [P]; rw [(sl2Casimir_lin Msl2).2, vSmul_smul, vSmul_smul, mul_comm cb c]
        funext p; dsimp only [vSmul, vSub]; rw [mul_assoc c cb, ← mul_sub, ← mul_assoc, mul_comm _ c, mul_assoc]
    have hP_ι : ∀ u, P (S.ι.toFun u) = fun _ => 0 := fun u => by
      dsimp only [P]; change vSmul _ (vSub (sl2Casimir Msl2 (ιsl2.toFun u)) (vSmul cb (S.ι.toFun u))) = _
      rw [← sl2Casimir_comm_hom ιsl2 u, sl2Casimir_steinberg hζ b u]
      change vSmul _ (vSub (S.ι.toFun (vSmul cb u)) (vSmul cb (S.ι.toFun u))) = _
      rw [S.ι.lin.2, vSub_self, vSmul_zero]
    have hP_pi : ∀ x, S.π.toFun (P x) = S.π.toFun x := fun x => by
      dsimp only [P]; rw [S.π.lin.2, lin_sub S.π.lin, S.π.lin.2]
      change vSmul _ (vSub (πsl2.toFun (sl2Casimir Msl2 x)) (vSmul cb (S.π.toFun x))) = _
      rw [sl2Casimir_comm_hom πsl2 x, sl2Casimir_steinberg hζ a]
      funext p; dsimp only [vSmul, vSub]; rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀' hdiff_ne, one_mul]
    have hC_commE : ∀ x, sl2Casimir Msl2 (M.opE x) = M.opE (sl2Casimir Msl2 x) := fun x => by
      dsimp only [sl2Casimir, Msl2]
      rw [M.linE.1, M.linE.1, M.linE.2, M.linE.2, M.linE.2, M.rel_E2E, ← hF2E, hHE, hHE]
    have hC_commF : ∀ x, sl2Casimir Msl2 (M.opF x) = M.opF (sl2Casimir Msl2 x) := fun x => by
      dsimp only [sl2Casimir, Msl2]
      rw [M.linF.1, M.linF.1, M.linF.2, M.linF.2, M.linF.2, hE2F, M.rel_F2F, hHF, hHF]
    have hC_commK : ∀ x, sl2Casimir Msl2 (M.opK x) = M.opK (sl2Casimir Msl2 x) := fun x => by
      have hH_expr : ∀ z, M.opH z = vSmul (-1) (vSub (M.opE2 (M.opF2 z)) (M.opF2 (M.opE2 z))) := fun z => by
        have h := M.rel_H_def z; rw [hK2] at h; exact h
      have hKH : ∀ y, M.opK (M.opH y) = M.opH (M.opK y) := fun y => by
        rw [hH_expr y, hH_expr (M.opK y), M.linK.2, lin_sub M.linK, M.rel_KE2, M.rel_KF2, M.rel_KF2, M.rel_KE2]
      dsimp only [sl2Casimir, Msl2]
      rw [M.linK.1, M.linK.1, M.linK.2, M.linK.2, M.linK.2, M.rel_KF2, M.rel_KE2, hKH, hKH]
    have hP_eq_of_pi : ∀ x y, S.π.toFun x = S.π.toFun y → P x = P y := by
      intro x y hxy
      have hdiff : S.π.toFun (vSub x y) = fun _ => 0 := by rw [lin_sub S.π.lin, hxy, vSub_self]
      rcases (S.exact _).mp hdiff with ⟨u, hu⟩
      have h1 := congrArg P hu; rw [hP_ι, lin_sub hP_lin] at h1
      funext p; exact sub_eq_zero' (congrFun h1.symm p)
    let σ : (Fin (2 * (a + 1)) → k) → (Fin m → k) := fun y => Classical.choose (S.π_surj y)
    have hπσ : ∀ y, S.π.toFun (σ y) = y := fun y => Classical.choose_spec (S.π_surj y)
    let sFun : (Fin (2 * (a + 1)) → k) → (Fin m → k) := fun y => P (σ y)
    have hsLin : IsKLinear sFun :=
      ⟨fun u v => by dsimp only [sFun]; rw [← hP_lin.1]; exact hP_eq_of_pi _ _ (by rw [S.π.lin.1, hπσ, hπσ, hπσ]),
       fun c v => by dsimp only [sFun]; rw [← hP_lin.2]; exact hP_eq_of_pi _ _ (by rw [S.π.lin.2, hπσ, hπσ])⟩
    have hP_comm_op : ∀ (opM : (Fin m → k) → (Fin m → k)),
        IsKLinear opM → (∀ x, sl2Casimir Msl2 (opM x) = opM (sl2Casimir Msl2 x)) →
        ∀ x, P (opM x) = opM (P x) := by
      intro opM hop hcomm x; dsimp only [P]; rw [hop.2, lin_sub hop, hop.2, hcomm]
    refine ⟨{
      toFun := sFun, lin := hsLin
      commE := fun y => by
        dsimp only [sFun]; rw [← hP_comm_op M.opE M.linE hC_commE]
        exact hP_eq_of_pi _ _ (by rw [hπσ, S.π.commE, hπσ])
      commF := fun y => by
        dsimp only [sFun]; rw [← hP_comm_op M.opF M.linF hC_commF]
        exact hP_eq_of_pi _ _ (by rw [hπσ, S.π.commF, hπσ])
      commE2 := fun y => by
        dsimp only [sFun]; rw [← hP_comm_op M.opE2 M.linE2 (sl2Casimir_commE Msl2)]
        exact hP_eq_of_pi _ _ (by rw [hπσ, S.π.commE2, hπσ])
      commF2 := fun y => by
        have hC_F2 : ∀ x, sl2Casimir Msl2 (M.opF2 x) = M.opF2 (sl2Casimir Msl2 x) := fun x => by
          have h1 := sl2Casimir_commF Msl2 x
          dsimp only [Msl2] at h1
          rw [(sl2Casimir_lin Msl2).2] at h1
          have h2 := congrArg (vSmul (-1)) h1
          rw [vSmul_smul, vSmul_smul, neg_mul_neg, one_mul, one_vSmul, one_vSmul] at h2; exact h2
        dsimp only [sFun]; rw [← hP_comm_op M.opF2 M.linF2 hC_F2]
        exact hP_eq_of_pi _ _ (by rw [hπσ, S.π.commF2, hπσ])
      commK := fun y => by
        dsimp only [sFun]; rw [← hP_comm_op M.opK M.linK hC_commK]
        exact hP_eq_of_pi _ _ (by rw [hπσ, S.π.commK, hπσ])
      commKinv := fun y => by
        have hC_Kinv : ∀ x, sl2Casimir Msl2 (M.opKinv x) = M.opKinv (sl2Casimir Msl2 x) := fun x => by
          rw [hKinv, hKinv, (sl2Casimir_lin Msl2).2, hC_commK]
        dsimp only [sFun]; rw [← hP_comm_op M.opKinv M.linKinv hC_Kinv]
        exact hP_eq_of_pi _ _ (by rw [hπσ, S.π.commKinv, hπσ])
      commH := fun y => by
        dsimp only [sFun]; rw [← hP_comm_op M.opH M.linH (sl2Casimir_commH Msl2)]
        exact hP_eq_of_pi _ _ (by rw [hπσ, S.π.commH, hπσ]) }, fun y => by dsimp only [sFun]; rw [hP_pi, hπσ]⟩
  · -- Case a = b: P0-projected highest-weight lift + F transfer to M_-!
    have heq : a = b := Classical.byContradiction hab
    subst heq
    let emb0 : (Fin (a + 1) → k) → (Fin (2 * (a + 1)) → k) :=
      fun u p => if h : p.val < a + 1 then u ⟨p.val, h⟩ else 0
    let emb1 : (Fin (a + 1) → k) → (Fin (2 * (a + 1)) → k) :=
      fun u p => if h : a + 1 ≤ p.val then u ⟨p.val - (a + 1), by omega⟩ else 0
    have h2ζ_ne : (1 + 1 : k) * ζ ≠ 0 := mul_ne_zero' (two_ne_zero hchar) (ζ_ne_zero hζ)
    let P0 : (Fin m → k) → (Fin m → k) := fun x => vSmul (((1 + 1 : k) * ζ)⁻¹) (vAdd (M.opK x) (vSmul ζ x))
    have hK_P0 : ∀ x, M.opK (P0 x) = vSmul ζ (P0 x) := fun x => by
      dsimp only [P0]; rw [M.linK.2, M.linK.1, M.linK.2, hK2]
      funext p; dsimp only [vSmul, vAdd]
      rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← hζ]; ac_rfl
    have hP0_st : ∀ w, vSmul (((1 + 1 : k) * ζ)⁻¹) (vAdd (stOpK ζ a w) (vSmul ζ w)) =
        emb0 (fun r => w ⟨r.val, by omega⟩) := fun w => by
      funext p; dsimp only [vSmul, vAdd, stOpK, emb0]
      by_cases h : p.val < a + 1
      · rw [if_pos h, dif_pos h, ← add_mul, ← mul_assoc]
        have h1 : ((1 + 1 : k) * ζ)⁻¹ * (ζ + ζ) = 1 := by
          have : ζ + ζ = (1 + 1 : k) * ζ := by rw [add_mul, one_mul]
          rw [this, inv_mul_cancel₀' h2ζ_ne]
        rw [h1, one_mul]
      · rw [if_neg h, dif_neg h, ← add_mul, neg_add_cancel, zero_mul, mul_zero]
    have hE_of_K : ∀ x, M.opK x = vSmul ζ x → M.opE x = fun _ => 0 := by
      intro x hKx
      have hpiE : S.π.toFun (M.opE x) = fun _ => 0 := by
        rw [S.π.commE]
        have hKpi : stOpK ζ a (S.π.toFun x) = vSmul ζ (S.π.toFun x) := by
          change (steinbergMod hζ a).opK (S.π.toFun x) = _; rw [← S.π.commK, hKx, S.π.lin.2]
        funext p; dsimp only [steinbergMod, stOpE]
        by_cases h : p.val < a + 1
        · rw [dif_pos h]
          have hp := congrFun hKpi ⟨a + 1 + p.val, by omega⟩
          dsimp only [stOpK, vSmul] at hp; rw [if_neg (by omega)] at hp
          have h2 : ((1 + 1 : k) * ζ) * S.π.toFun x ⟨a + 1 + p.val, by omega⟩ = 0 := by
            rw [add_mul, one_mul, add_mul]
            calc ζ * S.π.toFun x ⟨a + 1 + p.val, by omega⟩ + ζ * S.π.toFun x ⟨a + 1 + p.val, by omega⟩
                = (-ζ) * S.π.toFun x ⟨a + 1 + p.val, by omega⟩ + ζ * S.π.toFun x ⟨a + 1 + p.val, by omega⟩ := congrArg (· + _) hp.symm
              _ = 0 := by rw [neg_mul, neg_add_cancel]
          rcases mul_eq_zero' h2 with h20 | hval
          · exact absurd h20 h2ζ_ne
          · exact hval
        · rw [dif_neg h]
      rcases (S.exact _).mp hpiE with ⟨u, hu⟩
      have hEu0 : stOpE a u = fun _ => 0 := S.ι_inj _ _ (by
        change S.ι.toFun ((steinbergMod hζ a).opE u) = _
        rw [S.ι.commE, hu, M.rel_E_sq, lin_zero S.ι.lin])
      have hKu : stOpK ζ a u = vSmul (-ζ) u := S.ι_inj _ _ (by
        change S.ι.toFun ((steinbergMod hζ a).opK u) = _
        rw [S.ι.commK, hu, M.rel_KE, hKx, M.linE.2, vSmul_smul, neg_one_mul, S.ι.lin.2, hu])
      have hu0 : u = fun _ => 0 := by
        funext p
        by_cases h : p.val < a + 1
        · have hp := congrFun hKu p; dsimp only [stOpK, vSmul] at hp; rw [if_pos h] at hp
          have h2 : ((1 + 1 : k) * ζ) * u p = 0 := by
            rw [add_mul, one_mul, add_mul]
            calc ζ * u p + ζ * u p = (-ζ) * u p + ζ * u p := congrArg (· + _) hp
              _ = 0 := by rw [neg_mul, neg_add_cancel]
          rcases mul_eq_zero' h2 with h20 | hval
          · exact absurd h20 h2ζ_ne
          · exact hval
        · have hp := congrFun hEu0 ⟨p.val - (a + 1), by omega⟩
          dsimp only [stOpE] at hp; rw [dif_pos (by omega)] at hp
          have heq : (⟨a + 1 + (p.val - (a + 1)), by omega⟩ : Fin (2 * (a + 1))) = p := Fin.ext (by dsimp only; omega)
          rw [heq] at hp; exact hp
      rw [← hu, hu0, lin_zero S.ι.lin]
    have hEF_of_K : ∀ x, M.opK x = vSmul ζ x → M.opE (M.opF x) = x := by
      intro x hKx
      have h := M.rel_EF x
      rw [hE_of_K x hKx, lin_zero M.linF, hKinv, hKx] at h
      funext p; have hp := congrFun h p; dsimp only [vSmul, vSub] at hp
      rw [sub_zero', neg_one_mul, sub_eq_add_neg, neg_neg'] at hp
      have hsum : ζ * x p + ζ * x p = ((1 + 1) * ζ) * x p := by rw [add_mul, one_mul, add_mul]
      rw [hsum] at hp
      have hsub : ((1 + 1) * ζ) * (M.opE (M.opF x) p - x p) = 0 := by rw [mul_sub, hp, sub_self]
      rcases mul_eq_zero' hsub with h20 | hval
      · exact absurd h20 h2ζ_ne
      · exact sub_eq_zero' hval
    -- Helper identities for emb0 with sl2Irrep
    have hemb0_E : ∀ u, stOpE2 a (emb0 u) = emb0 (sl2IrrepE k a u) := fun u => by
      funext p; dsimp only [stOpE2, emb0]
      by_cases h : p.val < a + 1
      · rw [dif_pos h, dif_pos h]
        have : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r.val, h1⟩ else 0) = u := by
          funext r; rw [dif_pos r.isLt]
        rw [this]
      · rw [dif_neg h, dif_neg h]
        have : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r.val, h1⟩ else 0) = fun _ => 0 := by
          funext r; rw [dif_neg (by dsimp only; omega)]
        rw [this, lin_zero (sl2IrrepE_lin a)]
    have hemb0_F : ∀ u, (steinbergSl2Mod hζ a).opF (emb0 u) = emb0 (sl2IrrepF k a u) := fun u => by
      funext p; dsimp only [steinbergSl2Mod, vSmul, stOpF2, emb0]
      by_cases h : p.val < a + 1
      · rw [dif_pos h, dif_pos h, neg_one_mul, neg_neg']
        have : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r.val, h1⟩ else 0) = u := by
          funext r; rw [dif_pos r.isLt]
        rw [this]
      · rw [dif_neg h, dif_neg h]
        have : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r.val, h1⟩ else 0) = fun _ => 0 := by
          funext r; rw [dif_neg (by dsimp only; omega)]
        rw [this, lin_zero (sl2IrrepF_lin a), neg_zero, mul_zero]
    have hemb0_H : ∀ u, stOpH a (emb0 u) = emb0 (sl2IrrepH k a u) := fun u => by
      funext p; dsimp only [stOpH, emb0]
      by_cases h : p.val < a + 1
      · rw [dif_pos h, dif_pos h]
        have : (fun r : Fin (a + 1) => if h1 : (⟨r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨r.val, h1⟩ else 0) = u := by
          funext r; rw [dif_pos r.isLt]
        rw [this]
      · rw [dif_neg h, dif_neg h]
        have : (fun r : Fin (a + 1) => if h1 : (⟨a + 1 + r.val, by omega⟩ : Fin (2 * (a + 1))).val < a + 1 then u ⟨a + 1 + r.val, h1⟩ else 0) = fun _ => 0 := by
          funext r; rw [dif_neg (by dsimp only; omega)]
        rw [this, lin_zero (sl2IrrepH_lin a)]
    have hemb0_K : ∀ u, stOpK ζ a (emb0 u) = vSmul ζ (emb0 u) := fun u => by
      funext p; dsimp only [stOpK, emb0, vSmul]
      by_cases h : p.val < a + 1
      · rw [if_pos h, dif_pos h]
      · rw [dif_neg h, mul_zero, mul_zero]
    have hK_ι_emb0 : ∀ x, M.opK x = vSmul ζ x → S.π.toFun x = (fun _ => 0) →
        ∃ u : Fin (a + 1) → k, S.ι.toFun (emb0 u) = x := by
      intro x hKx hpi
      rcases (S.exact x).mp hpi with ⟨z, hz⟩
      have hKz : stOpK ζ a z = vSmul ζ z := S.ι_inj _ _ (by change S.ι.toFun ((steinbergMod hζ a).opK z) = _; rw [S.ι.commK, hz, hKx, S.ι.lin.2, hz])
      refine ⟨fun r => z ⟨r.val, by omega⟩, ?_⟩
      rw [← hz]; congr 1; funext p; dsimp only [emb0]
      by_cases h : p.val < a + 1
      · rw [dif_pos h]
      · rw [dif_neg h]
        have hp := congrFun hKz p; dsimp only [stOpK, vSmul] at hp; rw [if_neg h] at hp
        have h2 : ((1 + 1 : k) * ζ) * z p = 0 := by
          rw [add_mul, one_mul, add_mul]
          calc ζ * z p + ζ * z p = (-ζ) * z p + ζ * z p := congrArg (· + _) hp.symm
            _ = 0 := by rw [neg_mul, neg_add_cancel]
        rcases mul_eq_zero' h2 with h20 | hval
        · exact absurd h20 h2ζ_ne
        · exact hval.symm
    -- Lift emb0 (vBasis 0) into M_+ and kill r ≥ 1 components of (H - a) w0
    rcases S.π_surj (emb0 (vBasis ⟨0, by omega⟩)) with ⟨w_raw, hw_raw⟩
    let w0 : Fin m → k := P0 w_raw
    have hKw0 : M.opK w0 = vSmul ζ w0 := hK_P0 w_raw
    have hπw0 : S.π.toFun w0 = emb0 (vBasis ⟨0, by omega⟩) := by
      dsimp only [w0, P0]; rw [S.π.lin.2, S.π.lin.1, S.π.commK, S.π.lin.2, hw_raw]; dsimp only [steinbergMod]; rw [hP0_st]
      funext r; dsimp only [emb0]; by_cases h : r.val < a + 1
      · simp only [dif_pos h]
      · simp only [dif_neg h]
    have hHw0_K : M.opK (vSub (M.opH w0) (vSmul ((a : Nat) : k) w0)) =
        vSmul ζ (vSub (M.opH w0) (vSmul ((a : Nat) : k) w0)) := by
      have hH_expr : ∀ z, M.opH z = vSmul (-1) (vSub (M.opE2 (M.opF2 z)) (M.opF2 (M.opE2 z))) := fun z => by
        have h := M.rel_H_def z; rw [hK2] at h; exact h
      have hKH : M.opK (M.opH w0) = M.opH (M.opK w0) := by
        rw [hH_expr w0, hH_expr (M.opK w0), M.linK.2, lin_sub M.linK, M.rel_KE2, M.rel_KF2, M.rel_KF2, M.rel_KE2]
      rw [lin_sub M.linK, hKH, hKw0, M.linH.2, M.linK.2, hKw0, vSmul_smul, mul_comm ((a : Nat) : k) ζ, ← vSmul_smul]
      funext p; dsimp only [vSub, vSmul]; exact (mul_sub _ _ _).symm
    have hHw0_pi : S.π.toFun (vSub (M.opH w0) (vSmul ((a : Nat) : k) w0)) = fun _ => 0 := by
      rw [lin_sub S.π.lin, S.π.commH, hπw0, S.π.lin.2, hπw0]; dsimp only [steinbergMod]
      rw [hemb0_H, sl2IrrepH_basis,
          Nat.cast_zero, mul_zero, sub_zero']
      have hemb0_smul : ∀ c u, emb0 (vSmul c u) = vSmul c (emb0 u) := fun c u => by
        funext p; dsimp only [emb0, vSmul]; by_cases h : p.val < a + 1
        · simp only [dif_pos h]
        · simp only [dif_neg h, mul_zero]
      rw [hemb0_smul, vSub_self]
    rcases hK_ι_emb0 _ hHw0_K hHw0_pi with ⟨u, hu⟩
    let u' : Fin (a + 1) → k := fun r => if r.val = 0 then 0 else (-((1 + 1 : k) * (r.val : k)))⁻¹ * u r
    let w : Fin m → k := vSub w0 (S.ι.toFun (emb0 u'))
    let c : k := u ⟨0, by omega⟩
    have hKw : M.opK w = vSmul ζ w := by
      dsimp only [w]; rw [lin_sub M.linK, hKw0, ← S.ι.commK]; dsimp only [steinbergMod]; rw [hemb0_K, S.ι.lin.2]
      funext p; dsimp only [vSub, vSmul]; exact (mul_sub _ _ _).symm
    have hπw : S.π.toFun w = emb0 (vBasis ⟨0, by omega⟩) := by
      dsimp only [w]; rw [lin_sub S.π.lin, hπw0, (S.exact _).mpr ⟨_, rfl⟩]; funext p; exact sub_zero' _
    have hHw : M.opH w = vAdd (vSmul ((a : Nat) : k) w) (vSmul c (S.ι.toFun (emb0 (vBasis ⟨0, by omega⟩)))) := by
      have hdiff : vSub (M.opH w) (vSmul ((a : Nat) : k) w) =
          vSmul c (S.ι.toFun (emb0 (vBasis ⟨0, by omega⟩))) := by
        dsimp only [w]
        rw [lin_sub M.linH, lin_sub (smul_lin _ id_lin), ← S.ι.commH, ← S.ι.lin.2]
        have hstep : vSub (vSub (M.opH w0) (S.ι.toFun (stOpH a (emb0 u'))))
                          (vSub (vSmul ((a : Nat) : k) w0) (S.ι.toFun (vSmul ((a : Nat) : k) (emb0 u')))) =
            vSub (vSub (M.opH w0) (vSmul ((a : Nat) : k) w0))
                 (vSub (S.ι.toFun (stOpH a (emb0 u'))) (S.ι.toFun (vSmul ((a : Nat) : k) (emb0 u')))) := by
          funext p; dsimp only [vSub]; simp only [sub_eq_add_neg, neg_add', neg_neg']
          generalize M.opH w0 p = x1; generalize S.ι.toFun (stOpH a (emb0 u')) p = x2
          generalize vSmul ((a : Nat) : k) w0 p = x3; generalize S.ι.toFun (vSmul ((a : Nat) : k) (emb0 u')) p = x4
          calc x1 + -x2 + (-x3 + x4) = x1 + (x4 + (-x3 + -x2)) := by ac_rfl
            _ = x1 + (x4 + (-x2 + -x3)) := by rw [add_comm (-x3) (-x2)]
            _ = x1 + -x3 + (-x2 + x4) := by ac_rfl
        dsimp only [steinbergMod]; rw [hstep, ← hu, hemb0_H, ← lin_sub S.ι.lin, ← lin_sub S.ι.lin, ← S.ι.lin.2]
        congr 1; funext p; dsimp only [vSub, emb0, vSmul, sl2IrrepH, vBasis, u']
        by_cases hp : p.val < a + 1
        · simp only [dif_pos hp]
          by_cases hr : p.val = 0
          · have hr0 : (⟨p.val, hp⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext hr
            rw [if_pos hr, hr0, if_pos rfl, mul_zero, mul_zero, sub_self, sub_zero', mul_one]
          · have hrne : (⟨p.val, hp⟩ : Fin (a + 1)) ≠ ⟨0, by omega⟩ := fun h => hr (congrArg Fin.val h)
            rw [if_neg hr, if_neg hrne, mul_zero]
            have hdenom : -((1 + 1 : k) * (p.val : k)) ≠ 0 :=
              neg_ne_zero' (mul_ne_zero' (two_ne_zero hchar) (natCast_ne_zero hchar (by omega)))
            have hcoef : (((a : k) - (1 + 1) * (p.val : k)) * ((-((1 + 1) * (p.val : k)))⁻¹ * u ⟨p.val, hp⟩) -
                          (a : k) * ((-((1 + 1) * (p.val : k)))⁻¹ * u ⟨p.val, hp⟩)) = u ⟨p.val, hp⟩ := by
              rw [← sub_mul]
              have h1 : (a : k) - (1 + 1) * (p.val : k) - (a : k) = -((1 + 1) * (p.val : k)) := by
                rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (a : k), add_assoc, add_neg_cancel, add_zero]
              rw [h1, ← mul_assoc, mul_inv_cancel₀ hdenom, one_mul]
            rw [hcoef, sub_self]
        · simp only [dif_neg hp, mul_zero, sub_self]
      funext p; have hp := congrFun hdiff p; dsimp only [vSub, vAdd] at hp ⊢
      calc M.opH w p = (M.opH w p - vSmul ((a : Nat) : k) w p) + vSmul ((a : Nat) : k) w p := (sub_add_cancel _ _).symm
        _ = vSmul ((a : Nat) : k) w p + vSmul c (S.ι.toFun (emb0 (vBasis ⟨0, by omega⟩))) p := by rw [hp, add_comm]
    -- Show Msl2.opE w = 0
    have hEw : Msl2.opE w = fun _ => 0 := by
      have hK_Ew : M.opK (M.opE2 w) = vSmul ζ (M.opE2 w) := by rw [M.rel_KE2, hKw, M.linE2.2]
      have hpi_Ew : S.π.toFun (M.opE2 w) = fun _ => 0 := by
        rw [S.π.commE2, hπw]; dsimp only [steinbergMod]; rw [hemb0_E, sl2IrrepE_basis, dif_neg (by dsimp only; omega)]
        funext p; dsimp only [emb0]; split <;> rfl
      rcases hK_ι_emb0 _ hK_Ew hpi_Ew with ⟨z, hz⟩
      have hHEw : M.opH (M.opE2 w) = vAdd (M.opE2 (M.opH w)) (vSmul (1 + 1) (M.opE2 w)) := by
        have h := M.rel_HE2 w; funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
        calc M.opH (M.opE2 w) p = (M.opH (M.opE2 w) p - M.opE2 (M.opH w) p) + M.opE2 (M.opH w) p := (sub_add_cancel _ _).symm
          _ = M.opE2 (M.opH w) p + (1 + 1) * M.opE2 w p := by rw [hp, add_comm]
      rw [hHw, M.linE2.1, M.linE2.2, M.linE2.2, ← S.ι.commE2] at hHEw; dsimp only [steinbergMod] at hHEw
      rw [hemb0_E, sl2IrrepE_basis,
          dif_neg (by dsimp only; omega)] at hHEw
      have hemb0_0 : emb0 (fun _ => (0 : k)) = fun _ => 0 := by funext p; dsimp only [emb0]; split <;> rfl
      rw [hemb0_0, lin_zero S.ι.lin, vSmul_zero, vAdd_zero, ← hz, ← S.ι.commH] at hHEw
      dsimp only [steinbergMod] at hHEw
      rw [hemb0_H, ← S.ι.lin.2, ← S.ι.lin.2, ← S.ι.lin.1] at hHEw
      have hHz := S.ι_inj _ _ hHEw
      have hz0 : z = fun _ => 0 := by
        funext r
        have hr := congrFun hHz ⟨r.val, by omega⟩
        dsimp only [emb0, sl2IrrepH, vAdd, vSmul] at hr; simp only [dif_pos r.isLt] at hr
        have hsub : (-((1 + 1 : k) * ((r.val + 1 : Nat) : k))) * z r = 0 := by
          rw [natCast_succ, mul_add, mul_one, neg_add', add_mul]
          have h1 : (((a : k) - (1 + 1) * (r.val : k)) * z r) - ((a : k) * z r + (1 + 1) * z r) = 0 := by
            rw [hr, sub_self]
          rw [← h1]
          generalize (a : k) = A; generalize (r.val : k) = R; generalize (z r) = Z; generalize (1 + 1 : k) = t
          simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add', mul_assoc]
          calc -(t * (R * Z)) + -(t * Z)
              = (A * Z + -(A * Z)) + (-(t * (R * Z)) + -(t * Z)) := by rw [add_neg_cancel, zero_add]
            _ = A * Z + -(t * (R * Z)) + (-(A * Z) + -(t * Z)) := by ac_rfl
        rcases mul_eq_zero' hsub with hcoef | hzr
        · exact absurd hcoef (neg_ne_zero' (mul_ne_zero' (two_ne_zero hchar) (hchar r.val)))
        · exact hzr
      change M.opE2 w = _; rw [← hz, hz0, hemb0_0, lin_zero S.ι.lin]
    -- Inductive H and E formulas for iterOp Msl2.opF j w (same as sl2_ses_splits!)
    have hHF_comm : ∀ x, Msl2.opH (Msl2.opF x) = vAdd (Msl2.opF (Msl2.opH x)) (vSmul (-(1 + 1)) (Msl2.opF x)) := by
      intro x; have h := Msl2.rel_HF x; funext p; have hp := congrFun h p; dsimp only [vSub, vAdd, vSmul] at hp ⊢
      calc Msl2.opH (Msl2.opF x) p = (Msl2.opH (Msl2.opF x) p - Msl2.opF (Msl2.opH x) p) + Msl2.opF (Msl2.opH x) p := (sub_add_cancel _ _).symm
        _ = Msl2.opF (Msl2.opH x) p + -(1 + 1) * Msl2.opF x p := by rw [hp, add_comm]
    have hEF_comm : ∀ x, Msl2.opE (Msl2.opF x) = vAdd (Msl2.opF (Msl2.opE x)) (Msl2.opH x) := by
      intro x; have h := Msl2.rel_EF x; funext p; have hp := congrFun h p; dsimp only [vSub, vAdd] at hp ⊢
      calc Msl2.opE (Msl2.opF x) p = (Msl2.opE (Msl2.opF x) p - Msl2.opF (Msl2.opE x) p) + Msl2.opF (Msl2.opE x) p := (sub_add_cancel _ _).symm
        _ = Msl2.opF (Msl2.opE x) p + Msl2.opH x p := by rw [hp, add_comm]
    have hιF_iter : ∀ j u, S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) j u)) = iterOp Msl2.opF j (S.ι.toFun (emb0 u)) := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro u; dsimp only [iterOp]; rw [← ih u, ← hemb0_F]; exact ιsl2.commF _
    have hK_Fiter : ∀ j, M.opK (iterOp Msl2.opF j w) = vSmul ζ (iterOp Msl2.opF j w) := by
      intro j; induction j with
      | zero => exact hKw
      | succ j ih =>
        dsimp only [iterOp, Msl2]; rw [M.linK.2, M.rel_KF2, ih, M.linF2.2, vSmul_smul, vSmul_smul, mul_comm (-1) ζ]
    have hH_iter : ∀ j,
        Msl2.opH (iterOp Msl2.opF j w) =
          vAdd (vSmul (((a : Nat) : k) - (1 + 1) * ((j : Nat) : k)) (iterOp Msl2.opF j w))
               (vSmul c (S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩))))) := by
      intro j; induction j with
      | zero => dsimp only [iterOp]; rw [Nat.cast_zero, mul_zero, sub_zero']; exact hHw
      | succ j ih =>
        dsimp only [iterOp]; rw [hHF_comm, ih, Msl2.linF.1, Msl2.linF.2, Msl2.linF.2]
        have hFι : Msl2.opF (S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩)))) =
            S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩))) := by
          rw [hιF_iter, hιF_iter]; rfl
        rw [hFι]; funext p; dsimp only [vAdd, vSmul]
        rw [natCast_succ j, mul_add (1 + 1 : k), mul_one]; simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add']; ac_rfl
    have hE_iter : ∀ j,
        Msl2.opE (iterOp Msl2.opF (j + 1) w) =
          vAdd (vSmul (((j + 1 : Nat) : k) * (((a : Nat) : k) - (j : Nat))) (iterOp Msl2.opF j w))
               (vSmul (((j + 1 : Nat) : k) * c) (S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩))))) := by
      intro j; induction j with
      | zero =>
        dsimp only [iterOp]; rw [hEF_comm, hEw, lin_zero Msl2.linF, zero_vAdd]; dsimp only [Msl2]
        rw [hHw, Nat.cast_zero, sub_zero', Nat.cast_one, one_mul, one_mul]
      | succ j ih =>
        change Msl2.opE (Msl2.opF (iterOp Msl2.opF (j + 1) w)) = _
        rw [hEF_comm, ih, Msl2.linF.1, Msl2.linF.2, Msl2.linF.2, hH_iter (j + 1)]
        have hFι : Msl2.opF (S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) j (vBasis ⟨0, by omega⟩)))) =
            S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩))) := by
          rw [hιF_iter, hιF_iter]; rfl
        rw [hFι]; funext p; dsimp only [vAdd, vSmul]
        have hcoef1 : ((j + 1 : Nat) : k) * ((a : k) - (j : k)) + ((a : k) - (1 + 1) * ((j + 1 : Nat) : k)) =
            ((j + 1 + 1 : Nat) : k) * ((a : k) - ((j + 1 : Nat) : k)) := by
          rw [natCast_succ (j + 1), natCast_succ j]
          generalize (a : k) = A; generalize (j : k) = J
          simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg, neg_add', one_mul, mul_one]; ac_rfl
        have hcoef2 : ((j + 1 : Nat) : k) * c + c = ((j + 1 + 1 : Nat) : k) * c := by
          rw [natCast_succ (j + 1), add_mul, one_mul]
        calc ((j + 1 : Nat) : k) * ((a : k) - (j : k)) * iterOp Msl2.opF (j + 1) w p +
              ((j + 1 : Nat) : k) * c * S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩))) p +
              (((a : k) - (1 + 1) * ((j + 1 : Nat) : k)) * iterOp Msl2.opF (j + 1) w p +
                c * S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩))) p)
            = (((j + 1 : Nat) : k) * ((a : k) - (j : k)) + ((a : k) - (1 + 1) * ((j + 1 : Nat) : k))) *
                iterOp Msl2.opF (j + 1) w p +
              (((j + 1 : Nat) : k) * c + c) *
                S.ι.toFun (emb0 (iterOp (sl2IrrepF k a) (j + 1) (vBasis ⟨0, by omega⟩))) p := by simp only [add_mul]; ac_rfl
          _ = _ := by rw [hcoef1, hcoef2]
    have hπF_iter : ∀ j u, S.π.toFun (iterOp Msl2.opF j u) = iterOp (steinbergSl2Mod hζ a).opF j (S.π.toFun u) := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih => intro u; dsimp only [iterOp]; change πsl2.toFun (Msl2.opF _) = _; rw [πsl2.commF]; change (steinbergSl2Mod hζ a).opF (S.π.toFun _) = _; rw [ih]
    have hemb0_Fiter : ∀ j u, iterOp (steinbergSl2Mod hζ a).opF j (emb0 u) = emb0 (iterOp (sl2IrrepF k a) j u) := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih => intro u; dsimp only [iterOp]; rw [ih, hemb0_F]
    have hemb0_0 : emb0 (fun _ => (0 : k)) = fun _ => 0 := by funext p; dsimp only [emb0]; split <;> rfl
    have hFa1 : iterOp Msl2.opF (a + 1) w = fun _ => 0 := by
      have hpi0 : S.π.toFun (iterOp Msl2.opF (a + 1) w) = fun _ => 0 := by
        rw [hπF_iter, hπw, hemb0_Fiter, sl2IrrepF_iter_zero, hemb0_0]
      rcases hK_ι_emb0 _ (hK_Fiter (a + 1)) hpi0 with ⟨y, hy⟩
      have hHy := hH_iter (a + 1)
      dsimp only [Msl2] at hHy; rw [sl2IrrepF_iter_zero, hemb0_0, lin_zero S.ι.lin, vSmul_zero, vAdd_zero, ← hy, ← S.ι.commH] at hHy
      dsimp only [steinbergMod] at hHy; rw [hemb0_H, ← S.ι.lin.2] at hHy
      have hHy' := S.ι_inj _ _ hHy
      have hy0 : y = fun _ => 0 := by
        funext r
        have hr := congrFun hHy' ⟨r.val, by omega⟩
        dsimp only [emb0, sl2IrrepH, vSmul] at hr; simp only [dif_pos r.isLt] at hr
        have hsub : ((1 + 1 : k) * ((a + 1 - r.val : Nat) : k)) * y r = 0 := by
          have h1 : (((a : k) - (1 + 1) * (r.val : k)) - ((a : k) - (1 + 1) * ((a + 1 : Nat) : k))) * y r = 0 := by
            rw [sub_mul, hr, sub_self]
          rw [← h1]; congr 1
          rw [natCast_sub' (by omega : r.val ≤ a + 1), mul_sub]
          simp only [sub_eq_add_neg, neg_add', neg_neg']
          calc (1 + 1 : k) * ((a + 1 : Nat) : k) + -((1 + 1) * (r.val : k))
              = ((a : k) + -((a : k))) + ((1 + 1) * ((a + 1 : Nat) : k) + -((1 + 1) * (r.val : k))) := by rw [add_neg_cancel, zero_add]
            _ = (a : k) + -((1 + 1) * (r.val : k)) + (-((a : k)) + (1 + 1) * ((a + 1 : Nat) : k)) := by ac_rfl
        rcases mul_eq_zero' hsub with hcoef | hyr
        · exact absurd hcoef (mul_ne_zero' (two_ne_zero hchar) (natCast_ne_zero hchar (by omega)))
        · exact hyr
      rw [← hy, hy0, hemb0_0, lin_zero S.ι.lin]
    have hc0 : c = 0 := by
      have hE0 := hE_iter a
      rw [hFa1, lin_zero Msl2.linE, sub_self, mul_zero, zero_vSmul, zero_vAdd,
          sl2IrrepF_iter_basis0 a a (by omega)] at hE0
      have hemb0_smul : ∀ d u, emb0 (vSmul d u) = vSmul d (emb0 u) := fun d u => by
        funext p; dsimp only [emb0, vSmul]; by_cases h : p.val < a + 1
        · simp only [dif_pos h]
        · simp only [dif_neg h, mul_zero]
      rw [hemb0_smul, S.ι.lin.2, vSmul_smul, ← S.ι.lin.2] at hE0
      have h0 : S.ι.toFun (fun _ => 0) = S.ι.toFun (vSmul (((a + 1 : Nat) : k) * c * ((natFact a : Nat) : k)) (emb0 (vBasis ⟨a, by omega⟩))) := by
        rw [lin_zero S.ι.lin]; exact hE0
      have h1 := S.ι_inj _ _ h0
      have h2 := congrFun h1 ⟨a, by omega⟩
      dsimp only [vSmul, emb0, vBasis] at h2
      rw [dif_pos (by omega), if_pos rfl, mul_one] at h2
      rcases mul_eq_zero' h2.symm with hac | hfact
      · rcases mul_eq_zero' hac with ha1 | hc
        · exact absurd ha1 (hchar a)
        · exact hc
      · exact absurd hfact (natFact_cast_ne_zero hchar a)
    -- Construct s0 : V(a) → M_+ and extend to s(v) = s0(v_+) + F(s0(v_-))
    let basisImg : Fin (a + 1) → Fin m → k :=
      fun r => vSmul (((natFact r.val : Nat) : k)⁻¹) (iterOp Msl2.opF r.val w)
    let s0 : (Fin (a + 1) → k) → (Fin m → k) :=
      fun u => vFinSum (fun r => vSmul (u r) (basisImg r))
    have hs0Lin : IsKLinear s0 := lin_vBasis_comb basisImg
    have hs0Basis : ∀ r : Fin (a + 1), s0 (vBasis r) = basisImg r := lin_vBasis_comb_basis basisImg
    have hs0_K : ∀ u, M.opK (s0 u) = vSmul ζ (s0 u) := by
      apply lin_ext_basis (comp_lin hs0Lin M.linK) (smul_lin ζ hs0Lin)
      intro r; rw [hs0Basis r]; dsimp only [basisImg]; rw [M.linK.2, hK_Fiter, vSmul_smul, vSmul_smul, mul_comm]
    have hs0_E2 : ∀ u, s0 (sl2IrrepE k a u) = M.opE2 (s0 u) := by
      apply lin_ext_basis (comp_lin (sl2IrrepE_lin a) hs0Lin) (comp_lin hs0Lin M.linE2)
      intro r; rw [sl2IrrepE_basis, hs0Basis r]; dsimp only [basisImg]
      by_cases hr : 0 < r.val
      · rw [dif_pos hr, hs0Lin.2, hs0Basis ⟨r.val - 1, by omega⟩, M.linE2.2]; dsimp only [basisImg]
        have hr_eq : r.val = (r.val - 1) + 1 := by omega
        have hEr := hE_iter (r.val - 1)
        rw [hc0, mul_zero, zero_vSmul, vAdd_zero, ← hr_eq] at hEr
        change _ = vSmul _ (Msl2.opE (iterOp Msl2.opF r.val w))
        rw [hEr, vSmul_smul, vSmul_smul]; congr 1
        have hfactN : natFact r.val = r.val * natFact (r.val - 1) := by
          cases hrv : r.val with | zero => omega | succ n => dsimp only [natFact]; rw [Nat.succ_sub_one]
        have hfact : ((natFact r.val : Nat) : k) = ((r.val : Nat) : k) * ((natFact (r.val - 1) : Nat) : k) := by
          rw [hfactN, natCast_mul']
        have hsub : ((a - r.val + 1 : Nat) : k) = ((a : Nat) : k) - ((r.val - 1 : Nat) : k) := by
          have : a - r.val + 1 = a - (r.val - 1) := by omega
          rw [this, natCast_sub' (by omega)]
        rw [← hsub]
        have hne1 : ((natFact (r.val - 1) : Nat) : k) ≠ 0 := natFact_cast_ne_zero hchar _
        have hne2 : ((r.val : Nat) : k) ≠ 0 := natCast_ne_zero hchar hr
        have hinv : (((natFact r.val : Nat) : k))⁻¹ = ((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹ := by
          have h1 : (((natFact r.val : Nat) : k)) * (((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹) = 1 := by
            rw [hfact]
            calc ((r.val : k) * (natFact (r.val - 1) : k)) * ((r.val : k)⁻¹ * (natFact (r.val - 1) : k)⁻¹)
                = ((r.val : k) * (r.val : k)⁻¹) * ((natFact (r.val - 1) : k) * (natFact (r.val - 1) : k)⁻¹) := by ac_rfl
              _ = 1 * 1 := by rw [mul_inv_cancel₀ hne2, mul_inv_cancel₀ hne1]
              _ = 1 := one_mul 1
          calc (((natFact r.val : Nat) : k))⁻¹ = _ * 1 := (mul_one _).symm
            _ = _ * ((((natFact r.val : Nat) : k)) * (((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹)) := by rw [h1]
            _ = _ := by rw [← mul_assoc, inv_mul_cancel₀' (natFact_cast_ne_zero hchar r.val), one_mul]
        rw [hinv]
        calc ((a - r.val + 1 : Nat) : k) * ((natFact (r.val - 1) : Nat) : k)⁻¹
            = 1 * (((a - r.val + 1 : Nat) : k) * ((natFact (r.val - 1) : Nat) : k)⁻¹) := (one_mul _).symm
          _ = (((r.val : Nat) : k)⁻¹ * ((r.val : Nat) : k)) * (((a - r.val + 1 : Nat) : k) * ((natFact (r.val - 1) : Nat) : k)⁻¹) := by
              rw [inv_mul_cancel₀' hne2]
          _ = (((r.val : Nat) : k)⁻¹ * ((natFact (r.val - 1) : Nat) : k)⁻¹) * (((r.val : Nat) : k) * ((a - r.val + 1 : Nat) : k)) := by ac_rfl
      · rw [dif_neg hr, lin_zero hs0Lin]; have hr0 : r.val = 0 := by omega
        rw [hr0]; dsimp only [iterOp]; rw [M.linE2.2]; change (fun _ => 0) = vSmul _ (Msl2.opE w); rw [hEw, vSmul_zero]
    have hs0_F2 : ∀ u, s0 (vSmul (-1) (sl2IrrepF k a u)) = M.opF2 (s0 u) := by
      have h1 : ∀ u, s0 (sl2IrrepF k a u) = Msl2.opF (s0 u) := by
        apply lin_ext_basis (comp_lin (sl2IrrepF_lin a) hs0Lin) (comp_lin hs0Lin Msl2.linF)
        intro r; rw [sl2IrrepF_basis, hs0Basis r]; dsimp only [basisImg]
        by_cases hr : r.val + 1 < a + 1
        · rw [dif_pos hr, hs0Lin.2, hs0Basis ⟨r.val + 1, hr⟩, Msl2.linF.2]; dsimp only [basisImg, iterOp]
          rw [vSmul_smul]; congr 1; dsimp only [natFact]; rw [natCast_mul']
          have hne1 : ((r.val + 1 : Nat) : k) ≠ 0 := hchar r.val
          have hne2 : ((natFact r.val : Nat) : k) ≠ 0 := natFact_cast_ne_zero hchar r.val
          have hinv : (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k))⁻¹ =
              ((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹ := by
            have hh : (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k)) *
                (((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹) = 1 := by
              calc (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k)) * (((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹)
                  = (((r.val + 1 : Nat) : k) * ((r.val + 1 : Nat) : k)⁻¹) * (((natFact r.val : Nat) : k) * ((natFact r.val : Nat) : k)⁻¹) := by ac_rfl
                _ = 1 * 1 := by rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2]
                _ = 1 := one_mul 1
            calc (((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k))⁻¹ = _ * 1 := (mul_one _).symm
              _ = _ * ((((r.val + 1 : Nat) : k) * ((natFact r.val : Nat) : k)) * (((r.val + 1 : Nat) : k)⁻¹ * ((natFact r.val : Nat) : k)⁻¹)) := by rw [hh]
              _ = _ := by rw [← mul_assoc, inv_mul_cancel₀' (mul_ne_zero' hne1 hne2), one_mul]
          rw [hinv, ← mul_assoc, mul_inv_cancel₀ hne1, one_mul]
        · rw [dif_neg hr, lin_zero hs0Lin]; have hra : r.val = a := by omega
          rw [hra, Msl2.linF.2]; change (fun _ => 0) = vSmul _ (iterOp Msl2.opF (a + 1) w)
          rw [hFa1, vSmul_zero]
      intro u; rw [hs0Lin.2, h1 u]; dsimp only [Msl2]; rw [vSmul_smul, neg_mul_neg, one_mul, one_vSmul]
    have hs0_H : ∀ u, s0 (sl2IrrepH k a u) = M.opH (s0 u) := by
      apply lin_ext_basis (comp_lin (sl2IrrepH_lin a) hs0Lin) (comp_lin hs0Lin M.linH)
      intro r; rw [sl2IrrepH_basis, hs0Lin.2, hs0Basis r]; dsimp only [basisImg]
      rw [M.linH.2]; change _ = vSmul _ (Msl2.opH (iterOp Msl2.opF r.val w))
      rw [hH_iter r.val, hc0, zero_vSmul, vAdd_zero, vSmul_smul, vSmul_smul, mul_comm]
    have hs0_pi : ∀ u, S.π.toFun (s0 u) = emb0 u := by
      have hemb0_lin : IsKLinear emb0 :=
        ⟨fun u v => by
            funext p; dsimp only [emb0, vAdd]
            by_cases h : p.val < a + 1
            · simp only [dif_pos h]
            · simp only [dif_neg h, add_zero],
         fun c u => by
            funext p; dsimp only [emb0, vSmul]
            by_cases h : p.val < a + 1
            · simp only [dif_pos h]
            · simp only [dif_neg h, mul_zero]⟩
      apply lin_ext_basis (comp_lin hs0Lin S.π.lin) hemb0_lin
      intro r; rw [hs0Basis r]; dsimp only [basisImg]
      rw [S.π.lin.2, hπF_iter, hπw, hemb0_Fiter, sl2IrrepF_iter_basis0 a r.val r.isLt]
      have hemb0_smul : ∀ d u, emb0 (vSmul d u) = vSmul d (emb0 u) := fun d u => by
        funext p; dsimp only [emb0, vSmul]; by_cases h : p.val < a + 1
        · simp only [dif_pos h]
        · simp only [dif_neg h, mul_zero]
      rw [hemb0_smul, vSmul_smul, inv_mul_cancel₀' (natFact_cast_ne_zero hchar r.val), one_vSmul]
    -- Full splitting s(v) = s0(v_+) + M.opF (s0(v_-))
    let sFun : (Fin (2 * (a + 1)) → k) → (Fin m → k) :=
      fun v => vAdd (s0 (fun r => v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => v ⟨a + 1 + r.val, by omega⟩)))
    have hsLin : IsKLinear sFun :=
      ⟨fun u v => by
          dsimp only [sFun]
          change vAdd (s0 (vAdd _ _)) (M.opF (s0 (vAdd _ _))) = _
          rw [hs0Lin.1, hs0Lin.1, M.linF.1]; funext p; dsimp only [vAdd]; ac_rfl,
       fun d v => by
          dsimp only [sFun]
          change vAdd (s0 (vSmul d _)) (M.opF (s0 (vSmul d _))) = _
          rw [hs0Lin.2, hs0Lin.2, M.linF.2, vSmul_add]⟩
    refine ⟨{
      toFun := sFun, lin := hsLin
      commE := fun v => by
        dsimp only [sFun]; rw [M.linE.1, hE_of_K _ (hs0_K _), zero_vAdd, hEF_of_K _ (hs0_K _)]
        have h0 : (fun r : Fin (a + 1) => stOpE a v ⟨r.val, by omega⟩) = (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
          funext r; dsimp only [stOpE]; rw [dif_pos r.isLt]
        have h1 : (fun r : Fin (a + 1) => stOpE a v ⟨a + 1 + r.val, by omega⟩) = fun _ => 0 := by
          funext r; dsimp only [stOpE]; rw [dif_neg (by omega)]
        change vAdd (s0 (fun r => stOpE a v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => stOpE a v ⟨a + 1 + r.val, by omega⟩))) = _
        rw [h0, h1, lin_zero hs0Lin, lin_zero M.linF, vAdd_zero]
      commF := fun v => by
        dsimp only [sFun]; rw [M.linF.1, M.rel_F_sq, vAdd_zero]
        have h0 : (fun r : Fin (a + 1) => stOpF a v ⟨r.val, by omega⟩) = fun _ => 0 := by
          funext r; dsimp only [stOpF]; rw [dif_neg (by omega)]
        have h1 : (fun r : Fin (a + 1) => stOpF a v ⟨a + 1 + r.val, by omega⟩) = (fun r => v ⟨r.val, by omega⟩) := by
          funext r; dsimp only [stOpF]; rw [dif_pos (by omega)]; exact congrArg v (Fin.ext (by dsimp only; omega))
        change vAdd (s0 (fun r => stOpF a v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => stOpF a v ⟨a + 1 + r.val, by omega⟩))) = _
        rw [h0, h1, lin_zero hs0Lin, zero_vAdd]
      commE2 := fun v => by
        dsimp only [sFun]; rw [M.linE2.1, hE2F]
        have h0 : (fun r : Fin (a + 1) => stOpE2 a v ⟨r.val, by omega⟩) = sl2IrrepE k a (fun r => v ⟨r.val, by omega⟩) := by
          funext r; dsimp only [stOpE2]; rw [dif_pos r.isLt]
        have h1 : (fun r : Fin (a + 1) => stOpE2 a v ⟨a + 1 + r.val, by omega⟩) = sl2IrrepE k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
          funext r; dsimp only [stOpE2]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
        change vAdd (s0 (fun r => stOpE2 a v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => stOpE2 a v ⟨a + 1 + r.val, by omega⟩))) = _
        rw [h0, h1, hs0_E2, hs0_E2]
      commF2 := fun v => by
        dsimp only [sFun]; rw [M.linF2.1, M.rel_F2F]
        have h0 : (fun r : Fin (a + 1) => stOpF2 a v ⟨r.val, by omega⟩) = vSmul (-1) (sl2IrrepF k a (fun r => v ⟨r.val, by omega⟩)) := by
          funext r; dsimp only [stOpF2, vSmul]; rw [dif_pos r.isLt, neg_one_mul]
        have h1 : (fun r : Fin (a + 1) => stOpF2 a v ⟨a + 1 + r.val, by omega⟩) = vSmul (-1) (sl2IrrepF k a (fun r => v ⟨a + 1 + r.val, by omega⟩)) := by
          funext r; dsimp only [stOpF2, vSmul]; rw [dif_neg (by omega), neg_one_mul]; congr 2; exact Fin.ext (by dsimp only; omega)
        change vAdd (s0 (fun r => stOpF2 a v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => stOpF2 a v ⟨a + 1 + r.val, by omega⟩))) = _
        rw [h0, h1, hs0_F2, hs0_F2]
      commK := fun v => by
        dsimp only [sFun]; rw [M.linK.1, hs0_K, M.rel_KF, hs0_K, M.linF.2, vSmul_smul, neg_one_mul]
        have h0 : (fun r : Fin (a + 1) => stOpK ζ a v ⟨r.val, by omega⟩) = vSmul ζ (fun r => v ⟨r.val, by omega⟩) := by
          funext r; dsimp only [stOpK, vSmul]; rw [if_pos r.isLt]
        have h1 : (fun r : Fin (a + 1) => stOpK ζ a v ⟨a + 1 + r.val, by omega⟩) = vSmul (-ζ) (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
          funext r; dsimp only [stOpK, vSmul]; rw [if_neg (by omega)]
        change vAdd (s0 (fun r => stOpK ζ a v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => stOpK ζ a v ⟨a + 1 + r.val, by omega⟩))) = _
        rw [h0, h1, hs0Lin.2, hs0Lin.2, M.linF.2]
      commKinv := fun v => by
        dsimp only [sFun]; rw [hKinv, M.linK.1, hs0_K, M.rel_KF, hs0_K, M.linF.2, vSmul_smul, neg_one_mul,
            vSmul_add, vSmul_smul, vSmul_smul, neg_one_mul, neg_one_mul, neg_neg']
        have h0 : (fun r : Fin (a + 1) => stOpKinv ζ a v ⟨r.val, by omega⟩) = vSmul (-ζ) (fun r => v ⟨r.val, by omega⟩) := by
          funext r; dsimp only [stOpKinv, vSmul]; rw [if_pos r.isLt]
        have h1 : (fun r : Fin (a + 1) => stOpKinv ζ a v ⟨a + 1 + r.val, by omega⟩) = vSmul ζ (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
          funext r; dsimp only [stOpKinv, vSmul]; rw [if_neg (by omega)]
        change vAdd (s0 (fun r => stOpKinv ζ a v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => stOpKinv ζ a v ⟨a + 1 + r.val, by omega⟩))) = _
        rw [h0, h1, hs0Lin.2, hs0Lin.2, M.linF.2]
      commH := fun v => by
        dsimp only [sFun]; rw [M.linH.1, hHF]
        have h0 : (fun r : Fin (a + 1) => stOpH a v ⟨r.val, by omega⟩) = sl2IrrepH k a (fun r => v ⟨r.val, by omega⟩) := by
          funext r; dsimp only [stOpH]; rw [dif_pos r.isLt]
        have h1 : (fun r : Fin (a + 1) => stOpH a v ⟨a + 1 + r.val, by omega⟩) = sl2IrrepH k a (fun r => v ⟨a + 1 + r.val, by omega⟩) := by
          funext r; dsimp only [stOpH]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
        change vAdd (s0 (fun r => stOpH a v ⟨r.val, by omega⟩)) (M.opF (s0 (fun r => stOpH a v ⟨a + 1 + r.val, by omega⟩))) = _
        rw [h0, h1, hs0_H, hs0_H] }, fun v => by
      dsimp only [sFun]; rw [S.π.lin.1, hs0_pi, S.π.commF, hs0_pi]
      funext p; change vAdd (emb0 (fun r => v ⟨r.val, by omega⟩)) (stOpF a (emb0 (fun r => v ⟨a + 1 + r.val, by omega⟩))) p = v p
      dsimp only [vAdd, emb0, stOpF]
      by_cases hp : p.val < a + 1
      · rw [dif_pos hp, dif_neg (by omega), add_zero]
      · rw [dif_neg hp, dif_pos (by omega), dif_pos (by omega), zero_add]
        exact congrArg v (Fin.ext (by dsimp only; omega))⟩

/-- Complete proof of the main theorem. -/
private theorem main_proof : type_of% @OMA.S_mo_409595.main := by
  intro k _ hchar ζ hζ
  refine ⟨fun a => sl2IrrepMod (k := k) a,
          fun a => frobPullbackMod (k := k) ζ a,
          fun a => steinbergMod hζ a,
          fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
          fun a => frobPullbackMod_spec ζ a,
          fun a => steinbergMod_spec hζ a,
          fun a => frobPullback_irred hchar ζ a,
          fun a => steinberg_irred hchar hζ a,
          fun _ _ hne => frobPullback_noniso hchar ζ hne,
          fun _ _ hne => steinberg_noniso hchar hζ hne,
          fun a b => frobPullback_noniso_steinberg hchar hζ a b,
          fun a b f => frobPullback_hom_to_sl2 a b f,
          fun a b g => sl2_hom_to_frobPullback hchar a b g,
          fun a lam => weylExt_exists hchar ζ a lam,
          fun a lam => dualWeylExt_exists hchar ζ a lam,
          fun _ _ _ M S h1 h2 => frob_ses_splits_of_far hchar M S h1 h2,
          fun _ _ M S => frob_ses_weyl_classify hchar M S,
          fun _ _ M S => frob_ses_dualWeyl_classify hchar M S,
          fun _ _ _ M S => steinberg_ses_splits hchar hζ M S,
          fun _ _ _ M S => steinberg_frob_ses_splits hchar hζ M S,
          fun _ _ _ M S => frob_steinberg_ses_splits hchar hζ M S⟩

end SteinbergSemisimplicityAndMain

end OMA.P_mo_409595

theorem OMA.solution : type_of% @OMA.S_mo_409595.main :=
  OMA.P_mo_409595.main_proof

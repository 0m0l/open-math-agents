import OMAStatements.S_mo_285146

namespace OMA.S_mo_285146

noncomputable section

-- Only the two trivial idempotents are allowed. Nontriviality is separate in L1.
def Connected (S : Type) [CommRing S] : Prop :=
  ∀ z : S, z * z = z → z = 0 ∨ z = 1

-- Cutting by one coordinate idempotent preserves the whole image.
theorem L1 {S : Type} [CommRing S] [Nontrivial S] (hc : Connected S)
    {n : ℕ} {D : Fin n → Type} [∀ i, CommRing (D i)]
    (f : (∀ i, D i) →+* S) (hf : Function.Surjective f) :
    ∃ i, ∃ g : D i →+* S, Function.Surjective g ∧ ∀ x, g (x i) = f x := by
  classical
  let e : ∀ i, D i → (∀ j, D j) := fun i a j => if h : i = j then h ▸ a else 0
  have same (i) (a : D i) : e i a i = a := by simp [e]
  have off (i j) (a : D i) (h : j ≠ i) : e i a j = 0 := by simp [e, Ne.symm h]
  have cut (i) (x : ∀ j, D j) : e i 1 * x = e i (x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [same]
    · simp [off i j _ h]
  have sum : ∑ i, e i 1 = 1 := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact same j 1
    · intro i _ h
      exact off _ _ _ (Ne.symm h)
    · simp
  obtain ⟨i, hi⟩ : ∃ i, f (e i 1) ≠ 0 := by
    by_contra! hz
    apply one_ne_zero (α := S)
    rw [← f.map_one, ← sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => hz i
  have he : f (e i 1) = 1 :=
    (hc _ (by rw [← map_mul, cut, same])).resolve_left hi
  let g : D i →+* S :=
    { toFun := fun a => f (e i a)
      map_zero' := by
        have hz : e i 0 = 0 := by
          funext j
          by_cases h : j = i
          · subst j
            exact same i 0
          · exact off i j _ h
        rw [hz, map_zero]
      map_one' := he
      map_add' := by
        intro a b
        rw [← map_add]
        congr 1
        funext j
        by_cases h : j = i
        · subst j
          simp [same]
        · simp [off i j _ h]
      map_mul' := by
        intro a b
        rw [← map_mul]
        congr 1
        funext j
        by_cases h : j = i
        · subst j
          simp [same]
        · simp [off i j _ h] }
  have hg (x : ∀ j, D j) : g (x i) = f x := by
    change f (e i (x i)) = _
    rw [← cut, map_mul, he, one_mul]
  refine ⟨i, g, ?_, hg⟩
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x i, hg x⟩

theorem L2 {D S : Type} [CommRing D] [IsDomain D] [CommRing S]
    (g : D →+* S) (h : (2 : S) ≠ 0) :
    Function.Injective (fun x : D => 2 * x) := by
  have hD : (2 : D) ≠ 0 := by
    intro hz
    apply h
    simpa only [map_ofNat, map_zero] using congrArg g hz
  exact fun _ _ he => mul_left_cancel₀ hD he

def NoLift (A : Type) [CommRing A] : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B],
    Function.Injective (fun x : B => 2 * x) →
    ∀ π : B →+* A, ¬Function.Surjective π

theorem L3 {S A : Type} [CommRing S] [CharZero S] [IsNoetherianRing S]
    [CommRing A] (hc : Connected S) (p : S →+* A)
    (hp : Function.Surjective p) (hA : NoLift A) :
    ¬ (type_of% @main) := by
  intro hm
  obtain ⟨n, D, cD, dD, noethD, f, hf⟩ := hm S
  obtain ⟨i, g, hg, -⟩ := L1 hc f hf
  exact hA (D i) (L2 g (by norm_num)) (p.comp g) (hp.comp hg)

-- A pullback of domains over a nonzero ring has only trivial idempotents.
section Pullback

variable {U V K : Type} [CommRing U] [CommRing V] [CommRing K]
  (u : U →+* K) (v : V →+* K)

def glue : Subring (U × V) where
  carrier := {x | u x.1 = v x.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change u (x.1 + y.1) = v (x.2 + y.2)
    rw [map_add, map_add, show u x.1 = v x.2 from hx, show u y.1 = v y.2 from hy]
  mul_mem' := by
    intro x y hx hy
    change u (x.1 * y.1) = v (x.2 * y.2)
    rw [map_mul, map_mul, show u x.1 = v x.2 from hx, show u y.1 = v y.2 from hy]
  neg_mem' := by
    intro x hx
    change u (-x.1) = v (-x.2)
    rw [map_neg, map_neg, show u x.1 = v x.2 from hx]

def leftMap : glue u v →+* U := (RingHom.fst U V).comp (glue u v).subtype
def rightMap : glue u v →+* V := (RingHom.snd U V).comp (glue u v).subtype

theorem L4 (hv : Function.Surjective v) : Function.Surjective (leftMap u v) := by
  intro x
  obtain ⟨y, hy⟩ := hv (u x)
  exact ⟨⟨(x,y), hy.symm⟩, rfl⟩

theorem L5 (hu : Function.Surjective u) : Function.Surjective (rightMap u v) := by
  intro y
  obtain ⟨x, hx⟩ := hu (v y)
  exact ⟨⟨(x,y), hx⟩, rfl⟩

theorem L6 [CharZero V] : CharZero (glue u v) where
  cast_injective m n h := by
    have e := congrArg (rightMap u v) h
    simpa using e

theorem L7 [IsDomain U] [IsDomain V] : IsReduced (glue u v) := by
  constructor
  intro x hx
  exact Subtype.ext (Prod.ext (hx.map (leftMap u v)).eq_zero (hx.map (rightMap u v)).eq_zero)

theorem L8 [IsDomain U] [IsDomain V] [Nontrivial K] : Connected (glue u v) := by
  intro x hx
  have eqn {T : Type} [CommRing T] [IsDomain T] (p : glue u v →+* T) :
      p x = 0 ∨ p x = 1 := by
    have he : p x * (p x - 1) = 0 := by rw [mul_sub, ← map_mul, hx, mul_one, sub_self]
    exact (mul_eq_zero.mp he).imp_right sub_eq_zero.mp
  have hk : u (leftMap u v x) = v (rightMap u v x) := x.property
  rcases eqn (leftMap u v) with a | a <;> rcases eqn (rightMap u v) with b | b
  · exact Or.inl (Subtype.ext (Prod.ext a b))
  · simp [a, b] at hk
  · simp [a, b] at hk
  · exact Or.inr (Subtype.ext (Prod.ext a b))

end Pullback

-- Lift a finite family spanning the image ideal of a surjection.
theorem L9 {S U : Type} [CommRing S] [CommRing U] [IsNoetherianRing U]
    (f : S →+* U) (hf : Function.Surjective f) (I : Ideal S) :
    ∃ J : Ideal S, J.FG ∧ J ≤ I ∧ ∀ x ∈ I, ∃ y ∈ J, f y = f x := by
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp (I.map f).fg_of_isNoetherianRing
  change Ideal.span s = I.map f at he
  have sub : s ⊆ f '' (I : Set S) := by
    intro x hx
    apply (Ideal.mem_map_iff_of_surjective f hf).mp
    rw [← he]
    exact Ideal.subset_span hx
  obtain ⟨t, ht, hfin, ht'⟩ := hs.exists_subset_finite_image_eq sub
  refine ⟨Ideal.span t, Submodule.fg_span hfin, Ideal.span_le.mpr ht, ?_⟩
  intro x hx
  apply (Ideal.mem_map_iff_of_surjective f hf).mp
  rw [Ideal.map_span, ht', he]
  exact Ideal.mem_map_of_mem f hx

theorem L10 {U V K : Type} [CommRing U] [CommRing V] [CommRing K]
    [IsNoetherianRing U] [IsNoetherianRing V]
    (u : U →+* K) (v : V →+* K) (hu : Function.Surjective u) (hv : Function.Surjective v) :
    IsNoetherianRing (glue u v) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  let f := leftMap u v
  let g := rightMap u v
  obtain ⟨J, hJ, hJI, hJ'⟩ := L9 f (L4 u v hv) I
  obtain ⟨M, hM, hMI, hM'⟩ := L9 g (L5 u v hu) (I ⊓ RingHom.ker f)
  suffices I = J ⊔ M by rw [this]; exact Submodule.FG.sup hJ hM
  refine le_antisymm ?_ (sup_le hJI (hMI.trans inf_le_left))
  intro x hx
  obtain ⟨y, hy, ey⟩ := hJ' x hx
  have hd : x - y ∈ I ⊓ RingHom.ker f :=
    ⟨I.sub_mem hx (hJI hy), RingHom.mem_ker.mpr (by rw [map_sub, ey, sub_self])⟩
  obtain ⟨z, hz, ez⟩ := hM' (x - y) hd
  have hz' : z = x - y := Subtype.ext (Prod.ext
    ((RingHom.mem_ker.mp (hMI hz).2).trans (RingHom.mem_ker.mp hd.2).symm) ez)
  rw [hz'] at hz
  exact Submodule.mem_sup.mpr ⟨y, hy, x-y, hz, by abel⟩

section Bound

variable {B L : Type} [CommRing B] [IsNoetherianRing B] [CommRing L] [IsDomain L]

-- Apply Artin–Rees to 2B, then cancel 2.
theorem L11 (I : Ideal B) (hi : Function.Injective (fun z : B => 2 * z)) :
    ∃ c : ℕ, 0 < c ∧ ∀ z : B, 2 * z ∈ I ^ c → z ∈ I := by
  let P : Ideal B := Ideal.span {2}
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul P
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  intro z hz
  have eq := hk (k + 1) (Nat.le_succ k)
  change I ^ (k+1) * ⊤ ⊓ P = I ^ (k+1-k) * (I ^ k * ⊤ ⊓ P) at eq
  rw [Nat.add_sub_cancel_left, pow_one, Ideal.mul_top, Ideal.mul_top] at eq
  have hm : 2 * z ∈ I ^ (k+1) ⊓ P :=
    ⟨hz, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  rw [eq] at hm
  have hm' : 2 * z ∈ P * I := by
    rw [mul_comm]
    have hs : I * (I ^ k ⊓ P) ≤ I * P := Ideal.mul_le.mpr fun _ ha _ hb => Ideal.mul_mem_mul ha hb.2
    exact hs hm
  obtain ⟨w, hw, he⟩ := Ideal.mem_span_singleton_mul.mp hm'
  rwa [← hi he]

def divIdeal (J : Ideal B) (b : B) : Ideal B where
  carrier := {x | b * x ∈ J}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change b * (x + y) ∈ J
    rw [mul_add]
    exact J.add_mem hx hy
  smul_mem' := by
    intro r x hx
    change b * (r * x) ∈ J
    rw [mul_left_comm]
    exact J.mul_mem_left r hx

-- Choose a maximal colon (J : b) with nonzero image of b. Multiplication by t
-- enlarges the colon, so maximality makes b work for every such t.
theorem L12 (π : B →+* L) (J : Ideal B) :
    ∃ b : B, π b ≠ 0 ∧ ∀ t x : B, π t ≠ 0 → t * x ∈ J → b * x ∈ J := by
  let s := {K : Ideal B | ∃ b, π b ≠ 0 ∧ K = divIdeal J b}
  have wf : WellFounded (fun x y : Ideal B => x > y) := isNoetherian_iff.mp inferInstance
  obtain ⟨_, ⟨b, hb, rfl⟩, hmax⟩ := wf.has_min s ⟨_, 1, by simp, rfl⟩
  refine ⟨b, hb, ?_⟩
  intro t x ht hx
  have le : divIdeal J b ≤ divIdeal J (t*b) := by
    intro y hy
    change t * b * y ∈ J
    rw [mul_assoc]
    exact J.mul_mem_left t hy
  have rev : divIdeal J (t*b) ≤ divIdeal J b := by
    by_contra hn
    exact hmax _ ⟨t*b, by rw [map_mul]; exact mul_ne_zero ht hb, rfl⟩ (lt_of_le_not_ge le hn)
  apply rev
  change t * b * x ∈ J
  rw [mul_comm t, mul_assoc]
  exact J.mul_mem_left b hx

-- The exponent and the nonzero multiplier are independent of the later choice of t.
theorem L13 (π : B →+* L) (hi : Function.Injective (fun z : B => 2 * z)) :
    ∃ c : ℕ, 0 < c ∧ ∃ a : L, a ≠ 0 ∧ ∀ t y : B,
      π t ≠ 0 → 2 * y ∈ (RingHom.ker π) ^ c ⊔ Ideal.span {t} → π t ∣ a * π y := by
  let I := RingHom.ker π
  obtain ⟨c, hc, hc'⟩ := L11 I hi
  let J : Ideal B := I ^ c ⊔ Ideal.span {2}
  obtain ⟨b, hb, hb'⟩ := L12 π J
  refine ⟨c, hc, π b, hb, ?_⟩
  intro t y ht hy
  obtain ⟨i, hi', z, hz, eq⟩ := Submodule.mem_sup.mp hy
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have tv : t * v ∈ J := by
    rw [show t * v = 2 * y - i from by rw [← eq]; abel]
    exact J.sub_mem (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
      (Submodule.mem_sup_left hi')
  obtain ⟨j, hj, z, hz, eq'⟩ := Submodule.mem_sup.mp (hb' t v ht tv)
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have he : 2 * (b * y - t * w) ∈ I ^ c := by
    rw [show 2 * (b * y - t * w) = b * i + t * j from by linear_combination -b * eq - t * eq']
    exact (I ^ c).add_mem ((I ^ c).mul_mem_left _ hi') ((I ^ c).mul_mem_left _ hj)
  have h0 := RingHom.mem_ker.mp (hc' _ he)
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  exact ⟨π w, h0⟩

end Bound

section Obstruction

variable {B L : Type} [CommRing B] [CommRing L]

-- The half of the mixed terms can be computed recursively without dividing in B.
def cross (n : ℕ) (u v w : B) : B :=
  u ^ (2^n) * v ^ (2^n) + u ^ (2^n) * w ^ (2^n) + v ^ (2^n) * w ^ (2^n)

def half (n : ℕ) (u v w : B) : B :=
  match n with
  | 0 => 0
  | m+1 => cross m u v w +
    2 * half m u v w * (u ^ (2^m) + v ^ (2^m) + w ^ (2^m) + half m u v w)

theorem L14 (n : ℕ) (u v w : B) :
    (u + v + w) ^ (2^n) =
    u ^ (2^n) + v ^ (2^n) + w ^ (2^n) + 2 * half n u v w := by
  induction n with
  | zero => simp [half]
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul u, pow_mul v, pow_mul w, ih, half, cross]
    ring

theorem L15 [CharP L 2] (p : B →+* L) (n : ℕ) (u v w : B) :
    p (half (n+1) u v w) = cross n (p u) (p v) (p w) := by
  have hz : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
  simp only [half, cross, map_add, map_mul, map_pow, map_ofNat, hz, zero_mul, add_zero]

theorem L16 (I J : Ideal B) (m : ℕ) : (I ⊔ J) ^ m ≤ I ^ m ⊔ J := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (ih ha)
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hb
    rw [add_mul, mul_add]
    exact (I ^ m * I ⊔ J).add_mem
      ((I ^ m * I ⊔ J).add_mem (Submodule.mem_sup_left (Ideal.mul_mem_mul hx hz))
        (Submodule.mem_sup_right (J.mul_mem_left _ hw)))
      (Submodule.mem_sup_right (J.mul_mem_right _ hy))

def Q (n : ℕ) : ℕ := 2 ^ (n+1)
abbrev Cell (n : ℕ) := Fin 3 × Fin (Q n)
def row {n : ℕ} (x : Cell n → B) (i : Fin 3) : B := ∏ j, x (i,j)
def sumRow {n : ℕ} (x : Cell n → B) := row x 0 + row x 1 + row x 2
def witness (n : ℕ) (x : Cell n → B) := cross n (row x 0) (row x 1) (row x 2)

theorem L17 {n : ℕ} (p : B →+* L) (x : Cell n → B) (i : Fin 3) :
    p (row x i) = row (fun j => p (x j)) i := by simp [row, map_prod]

-- There are Q n factors in each row, giving the full ideal power.
theorem L18 {n : ℕ} (x : Cell n → B) (I : Ideal B)
    (h : ∀ j, x j ^ Q n ∈ I) (i : Fin 3) : row x i ^ Q n ∈ I ^ Q n := by
  classical
  have aux (s : Finset (Fin (Q n))) :
      (∏ j ∈ s, x (i,j) ^ Q n) ∈ I ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
      exact Ideal.mul_mem_mul (h _) ih
  unfold row
  rw [← Finset.prod_pow]
  simpa using aux Finset.univ

theorem L19 {n : ℕ} (x : Cell n → B) (I : Ideal B)
    (hs : sumRow x ∈ I) (hx : ∀ j, x j ^ Q n ∈ I) :
    2 * half (n+1) (row x 0) (row x 1) (row x 2) ∈ I ^ Q n := by
  have hm := Ideal.pow_mem_pow hs (Q n)
  change (row x 0 + row x 1 + row x 2) ^ (2^(n+1)) ∈ I ^ Q n at hm
  rw [L14] at hm
  exact ((I ^ Q n).add_mem_iff_right
    ((I ^ Q n).add_mem ((I ^ Q n).add_mem (L18 x I hx 0) (L18 x I hx 1))
      (L18 x I hx 2))).mp hm

theorem L20 [CharP L 2] {n : ℕ} (π : B →+* L) (sur : Function.Surjective π)
    (t : L) (x : Cell n → L) (hs : sumRow x = 0) (hx : ∀ j, t ∣ x j ^ Q n) :
    ∃ T Y : B, π T = t ∧ π Y = witness n x ∧
      2 * Y ∈ (RingHom.ker π) ^ Q n ⊔ Ideal.span {T} := by
  obtain ⟨T,rfl⟩ := sur t
  choose z hz using fun j => sur (x j)
  have hr (i) : π (row z i) = row x i := by rw [L17, funext hz]
  let I := RingHom.ker π
  let J : Ideal B := Ideal.span {T}
  have sm : sumRow z ∈ I ⊔ J := by
    apply Submodule.mem_sup_left
    apply RingHom.mem_ker.mpr
    simpa only [sumRow, map_add, hr] using hs
  have xm (j) : z j ^ Q n ∈ I ⊔ J := by
    obtain ⟨a,ha⟩ := hx j
    obtain ⟨b,rfl⟩ := sur a
    refine Submodule.mem_sup.mpr ⟨z j ^ Q n - T*b, RingHom.mem_ker.mpr ?_,
      T*b, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), sub_add_cancel _ _⟩
    rw [map_sub, map_pow, hz, ha, map_mul, sub_self]
  refine ⟨T, half (n+1) (row z 0) (row z 1) (row z 2), rfl, ?_,
    L16 I J (Q n) (L19 z _ sm xm)⟩
  rw [L15, hr, hr, hr]
  rfl

-- A family of witnesses with these properties rules out every proposed lift.
theorem L21 [IsDomain L] [CharP L 2]
    (t : ℕ → L) (x : ∀ n, Cell n → L)
    (ht : ∀ n, t n ≠ 0) (hs : ∀ n, sumRow (x n) = 0)
    (hx : ∀ n j, t n ∣ x n j ^ Q n)
    (hw : ∀ c : ℕ, ∀ a : L, a ≠ 0 → ∃ n, c ≤ Q n ∧ ¬ t n ∣ a * witness n (x n)) :
    NoLift L := by
  intro B _ _ hi π sur
  obtain ⟨c, -, a, ha, h⟩ := L13 π hi
  obtain ⟨n, hn, bad⟩ := hw c a ha
  obtain ⟨T, Y, hT, hY, hm⟩ := L20 π sur (t n) (x n) (hs n) (hx n)
  have le : RingHom.ker π ^ Q n ⊔ Ideal.span {T} ≤
      RingHom.ker π ^ c ⊔ Ideal.span {T} := sup_le_sup_right (Ideal.pow_le_pow_right hn) _
  have hd := h T Y (hT.symm ▸ ht n) (le hm)
  rw [hT,hY] at hd
  exact bad hd

end Obstruction

open MvPolynomial

-- Block n has width 2^(n+1). The entry in row 2, column 0 is dependent.
-- All other entries and the parameter t form the independent variables.
abbrev k := ZMod 2

local instance qpos (n : ℕ) : NeZero (Q n) := ⟨by unfold Q; positivity⟩
def dep (n : ℕ) : Cell n := (2,0)
abbrev Free (n : ℕ) := Option {j : Cell n // j ≠ dep n}
abbrev Var := Σ n, Free n
abbrev Other (n : ℕ) := {v : Var // v.1 ≠ n}
abbrev Poly (ι : Type) := MvPolynomial ι k
abbrev Rat (ι : Type) := FractionRing (Poly ι)
abbrev Ω := Rat Var
abbrev K (n : ℕ) := Rat (Other n)

def ind {ι : Type} (i : ι) : Rat ι := algebraMap (Poly ι) (Rat ι) (X i)
def away (n : ℕ) (i : Var) : K n := if h : i.1 ≠ n then ind ⟨i,h⟩ else 0

-- The three kinds of generators are t, x and y, with t y = x^(Q n).
abbrev Gen := Σ n : ℕ, Option (Cell n ⊕ Cell n)
abbrev P := Poly Gen
def tg (n : ℕ) : Gen := ⟨n, none⟩
def xg (n : ℕ) (j : Cell n) : Gen := ⟨n, some (.inl j)⟩
def yg (n : ℕ) (j : Cell n) : Gen := ⟨n, some (.inr j)⟩

section Values

variable {F : Type} [Field F] (z : Var → F)

def raw (n : ℕ) (j : Cell n) : F :=
  if h : j ≠ dep n then z ⟨n, some ⟨j,h⟩⟩ else 1

def valX (n : ℕ) (j : Cell n) : F :=
  if j = dep n then (row (raw z n) 0 + row (raw z n) 1) / row (raw z n) 2
  else raw z n j

def value (g : Gen) : F :=
  match g.2 with
  | none => z ⟨g.1, none⟩
  | some (.inl j) => valX z g.1 j
  | some (.inr j) => valX z g.1 j ^ Q g.1 / z ⟨g.1, none⟩

end Values

-- Specialization sets t and the y variables to zero while keeping the x variables
-- modulo the row sum and their Q n-th powers.
abbrev Block (n : ℕ) := MvPolynomial (Cell n) (K n)
def rel (n : ℕ) : Ideal (Block n) :=
  Ideal.span {sumRow (n := n) X} ⊔ Ideal.span (Set.range fun j : Cell n => (X j : Block n) ^ Q n)
abbrev E (n : ℕ) := Block n ⧸ rel n
def ex (n : ℕ) (j : Cell n) : E n := Ideal.Quotient.mk (rel n) (X j)
def ec (n : ℕ) : K n →+* E n := (Ideal.Quotient.mk (rel n)).comp C

theorem L22 (n : ℕ) : rel n ≤ RingHom.ker (constantCoeff : Block n →+* K n) := by
  apply sup_le
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [sumRow, row, map_prod, NeZero.ne (Q n)]
  · rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp [NeZero.ne (Q n)]

def aug (n : ℕ) : E n →+* K n :=
  Ideal.Quotient.lift _ constantCoeff fun _ hx => RingHom.mem_ker.mp (L22 n hx)

def specVal (n : ℕ) (g : Gen) : E n :=
  if h : g.1 = n then
    match g.2 with
    | some (.inl j) => ex n (h ▸ j)
    | _ => 0
  else ec n (value (away n) g)

def generic : P →+* Ω := eval₂Hom (algebraMap k Ω) (value ind)
def spec (n : ℕ) : P →+* E n :=
  eval₂Hom ((ec n).comp (algebraMap k (K n))) (specVal n)

-- The graph presentation keeps the specialization maps explicit.
def graphMap : P →+* Ω × (∀ n, E n) := generic.prod (RingHom.pi spec)
def relations : Ideal P := RingHom.ker graphMap
abbrev H := P ⧸ relations
def toH : P →+* H := Ideal.Quotient.mk relations

def geom : H →+* Ω :=
  Ideal.Quotient.lift relations generic fun _ h =>
    congrArg Prod.fst (RingHom.mem_ker.mp h)
def sp (n : ℕ) : H →+* E n :=
  Ideal.Quotient.lift relations (spec n) fun _ h =>
    congrFun (congrArg Prod.snd (RingHom.mem_ker.mp h)) n

-- Localize at elements which are nonzero generically and units in every block.
def den : Submonoid H where
  carrier := {a | geom a ≠ 0 ∧ ∀ n, IsUnit (sp n a)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    exact ⟨by rw [map_mul]; exact mul_ne_zero ha.1 hb.1,
      fun n => by rw [map_mul]; exact (ha.2 n).mul (hb.2 n)⟩

abbrev A := Localization den
def toA : P →+* A := (algebraMap H A).comp toH
def t (n : ℕ) := toA (X (tg n))
def x (n : ℕ) (j : Cell n) := toA (X (xg n j))
def rho (n : ℕ) : A →+* E n :=
  IsLocalization.lift (S := A) (M := den) (P := E n) (g := sp n) (fun s => s.property.2 n)
def eps (n : ℕ) : A →+* K n := (aug n).comp (rho n)

-- Use the same outside variables for the integer localization and the residue field.
abbrev ZP := MvPolynomial (Other 0) ℤ
def red : ZP →+* Poly (Other 0) := MvPolynomial.map (Int.castRingHom k)
def oddDen : Submonoid ZP := (nonZeroDivisors (Poly (Other 0))).comap red
abbrev C0 := Localization oddDen
def redFrac : ZP →+* K 0 := (algebraMap (Poly (Other 0)) (K 0)).comp red

theorem L23 (s : oddDen) : IsUnit (redFrac s) := by
  rw [isUnit_iff_ne_zero]
  have h : red s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  exact fun he => h (IsFractionRing.injective (Poly (Other 0)) (K 0) (he.trans (map_zero _).symm))

def residue : C0 →+* K 0 := IsLocalization.lift (M := oddDen) (g := redFrac) L23
abbrev R := glue (U := A) (V := C0) (K := K 0) (eps 0) residue

theorem L24 : oddDen ≤ nonZeroDivisors ZP := by
  intro a ha
  rw [mem_nonZeroDivisors_iff_ne_zero]
  have h : red a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  exact fun he => h (by rw [he, map_zero])

theorem L25 : IsDomain C0 := IsLocalization.isDomain_of_le_nonZeroDivisors _ L24
theorem L26 : CharZero C0 :=
  charZero_of_injective_algebraMap (IsLocalization.injective C0 L24)

theorem L27 : Function.Surjective residue := by
  have s : Function.Surjective red :=
    MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _)
  intro z
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (Poly (Other 0)) z
  obtain ⟨a, rfl⟩ := s p
  obtain ⟨b, rfl⟩ := s q
  let d : oddDen := ⟨b, hq⟩
  refine ⟨IsLocalization.mk' C0 a d, ?_⟩
  apply (IsLocalization.lift_mk'_spec L23 _ _ _).mpr
  change redFrac a = redFrac d * (redFrac a / redFrac d)
  rw [mul_div_cancel₀ _ (L23 d).ne_zero]

-- Divide out a maximal power of two by induction on one nonzero coefficient.
theorem L28a (a : ZP) (ha : a ≠ 0) :
    ∃ m : ℕ, ∃ b : ZP, a = 2 ^ m * b ∧ b ∈ oddDen := by
  obtain ⟨d,hd⟩ : ∃ d, coeff d a ≠ 0 := by
    by_contra! hh
    exact ha (MvPolynomial.ext _ _ fun d => by rw [hh, coeff_zero])
  clear ha
  induction h : (coeff d a).natAbs using Nat.strong_induction_on generalizing a with
  | h m ih =>
    by_cases he : red a = 0
    · have dv : C (2 : ℤ) ∣ a := by
        apply (C_dvd_iff_dvd_coeff _ _).mpr
        intro i
        have he' := congrArg (coeff i) he
        rw [red, coeff_map, coeff_zero, Int.coe_castRingHom] at he'
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he'
      obtain ⟨b,rfl⟩ := dv
      rw [coeff_C_mul] at hd h
      have hn := right_ne_zero_of_mul hd
      have lt : (coeff d b).natAbs < m := by
        rw [← h, Int.natAbs_mul]
        have hp : 0 < (coeff d b).natAbs := Int.natAbs_pos.mpr hn
        norm_num
        omega
      obtain ⟨r,c,eq,hc⟩ := ih _ lt b hn rfl
      refine ⟨r+1,c,?_,hc⟩
      rw [map_ofNat, eq, pow_succ', mul_assoc]
    · exact ⟨0, a, by simp, mem_nonZeroDivisors_iff_ne_zero.mpr he⟩

theorem L28b (a : C0) (ha : a ≠ 0) :
    ∃ m : ℕ, ∀ I : Ideal C0, a ∈ I ↔ (2 : C0)^m ∈ I := by
  obtain ⟨⟨p,d⟩,h⟩ := IsLocalization.surj oddDen a
  change a * algebraMap ZP C0 d = algebraMap ZP C0 p at h
  have u := IsLocalization.map_units C0 d
  have hp : p ≠ 0 := by
    intro hz
    apply ha
    apply u.mul_right_cancel
    rw [h,hz,map_zero,zero_mul]
  obtain ⟨m,b,eq,hb⟩ := L28a p hp
  rw [eq,map_mul,map_pow,map_ofNat] at h
  have v : IsUnit (algebraMap ZP C0 b) := IsLocalization.map_units C0 (⟨b,hb⟩ : oddDen)
  have aux (I : Ideal C0) (x y : C0) (hy : IsUnit y) : x ∈ I ↔ x*y ∈ I := by
    refine ⟨fun hx => I.mul_mem_right _ hx, fun hx => ?_⟩
    obtain ⟨z,hz⟩ := hy.exists_right_inv
    have hh := I.mul_mem_right z hx
    rwa [mul_assoc,hz,mul_one] at hh
  exact ⟨m,fun I => by rw [aux I a _ u, h, ← aux I _ _ v]⟩

theorem L28 : IsNoetherianRing C0 := by
  classical
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  by_cases h : ∃ m : ℕ, (2 : C0)^m ∈ I
  · let m := Nat.find h
    have hm : (2 : C0)^m ∈ I := Nat.find_spec h
    have he : I = Ideal.span {(2 : C0)^m} := by
      refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      intro a ha
      by_cases hz : a = 0
      · rw [hz]; exact Ideal.zero_mem _
      obtain ⟨n,hn⟩ := L28b a hz
      apply (hn _).mpr
      exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (Nat.find_min' h ((hn I).mp ha)))
    rw [he]
    exact Submodule.fg_span (Set.finite_singleton _)
  · have he : I = ⊥ := by
      apply eq_bot_iff.mpr
      intro a ha
      change a = 0
      by_contra hz
      obtain ⟨n,hn⟩ := L28b a hz
      exact h ⟨n, (hn I).mp ha⟩
    rw [he]
    exact Submodule.fg_bot

-- Checks on the rational functions before descent to the quotient.
theorem L35a {ι : Type} (i : ι) : ind i ≠ 0 := by
  intro h
  exact X_ne_zero (R := k) i (IsFractionRing.injective (Poly ι) (Rat ι)
    (h.trans (map_zero _).symm))

theorem L36a (n : ℕ) : sumRow (valX ind n : Cell n → Ω) = 0 := by
  let w : Cell n → Ω := raw ind n
  let z := (row w 0 + row w 1) / row w 2
  have nw (j) : w j ≠ 0 := by
    unfold w raw
    split
    · apply L35a
    · exact one_ne_zero
  have nz : row w 2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nw _
  have a (i : Fin 3) (hi : i ≠ 2) : row (valX ind n) i = row w i := by
    apply Finset.prod_congr rfl
    intro j _
    simp [valX, dep, hi, w]
  have b : row (valX ind n) 2 = row w 2 * z := by
    have eq (j : Fin (Q n)) :
        valX ind n (2,j) = w (2,j) * (if j = 0 then z else 1) := by
      by_cases h : j = 0
      · subst j
        have hw : w (2,0) = 1 := by simp [w,raw,dep]
        rw [hw,one_mul,if_pos rfl]
        exact if_pos rfl
      · simp [valX,dep,h,w]
    unfold row
    simp_rw [eq]
    rw [Finset.prod_mul_distrib]
    simp
  unfold sumRow
  rw [a 0 (by decide), a 1 (by decide), b]
  unfold z
  rw [mul_div_cancel₀ _ nz]
  exact CharTwo.add_self_eq_zero _

def includePoly (n : ℕ) : Poly (Other n) →+* Ω :=
  (algebraMap (Poly Var) Ω).comp (rename (Subtype.val : Other n → Var)).toRingHom

theorem L40a (n : ℕ) : Function.Injective (includePoly n) :=
  (IsFractionRing.injective (Poly Var) Ω).comp
    (rename_injective (R := k) _ Subtype.val_injective)

def embed (n : ℕ) : K n →+* Ω := IsFractionRing.lift (g := includePoly n) (L40a n)

theorem L40b (n : ℕ) (i : Var) (hi : i.1 ≠ n) : embed n (away n i) = ind i := by
  rw [away,dif_pos hi,embed,ind,IsFractionRing.lift_algebraMap]
  change algebraMap (Poly Var) Ω ((rename Subtype.val) (X (⟨i,hi⟩ : Other n))) = _
  rw [rename_X]
  rfl

theorem L40c {F G : Type} [Field F] [Field G] (f : F →+* G) (z : Var → F) (y : Var → G)
    (g : Gen) (h : ∀ j, f (z ⟨g.1,j⟩) = y ⟨g.1,j⟩) :
    f (value z g) = value y g := by
  have w (j) : f (raw z g.1 j) = raw y g.1 j := by
    unfold raw
    split
    · exact h _
    · exact map_one _
  have e (j) : f (valX z g.1 j) = valX y g.1 j := by
    unfold valX
    split
    · simp only [map_div₀,map_add,row,map_prod,w]
    · exact w _
  unfold value
  split
  · apply h
  · apply e
  · rw [map_div₀,map_pow,e,h]

section Specialize

-- Work with a formal t and every x of the chosen block, over the other blocks.
abbrev WX (n : ℕ) := Option (Cell n)
abbrev W (n : ℕ) := MvPolynomial (WX n) (K n)
def wx (n : ℕ) (j : Cell n) : W n := X (some j)
def wt (n : ℕ) : W n := X none
def ws (n : ℕ) : W n := sumRow (wx n)
def wh (n : ℕ) : W n := ∏ j ∈ Finset.univ.erase 0, wx n (2,j)
def wu (n : ℕ) : W n →+* Ω :=
  eval₂Hom (embed n) (fun i => match i with
    | none => ind (ι := Var) ⟨n,none⟩
    | some j => valX ind n j)
local instance instESemiring (n : ℕ) : Semiring (E n) :=
  (inferInstance : CommSemiring (E n)).toSemiring
def wv (n : ℕ) : W n →+* Polynomial (E n) :=
  eval₂Hom (R := K n) (S₁ := Polynomial (E n)) ((Polynomial.C (R := E n)).comp (ec n)) (fun i => match i with
    | none => Polynomial.X
    | some j => Polynomial.C (ex n j))

theorem L29a (n : ℕ) (j : Cell n) :
    wu n (wx n j) = valX ind n j ∧ wv n (wx n j) = Polynomial.C (ex n j) := by
  simp [wu,wv,wx,eval₂Hom_X']

theorem L29b (n : ℕ) : wu n (ws n) = 0 ∧ wv n (ws n) = 0 := by
  have eu (j) := (L29a n j).1
  have ev (j) := (L29a n j).2
  have h : Ideal.Quotient.mk (rel n) (sumRow (n := n) X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
  constructor
  · simp only [ws,sumRow,row,map_add,map_prod,eu]
    exact L36a n
  · have hh := congrArg Polynomial.C h
    simp only [ws,sumRow,row,map_add,map_prod,ev,ex,map_zero] at hh ⊢
    exact hh

-- Reinterpret polynomial numerators, retaining the block as formal variables.
def revVar (n : ℕ) (i : Var) : W n :=
  if h : i.1 = n then
    match i.2 with
    | none => wt n
    | some j => wx n (h ▸ j.val)
  else C (away n i)

def back (n : ℕ) : Poly Var →+* W n :=
  eval₂Hom (C.comp (algebraMap k (K n))) (revVar n)

theorem L29c (n : ℕ) (a : Poly (Other n)) :
    back n (rename Subtype.val a) = C (algebraMap (Poly (Other n)) (K n) a) := by
  let f : Poly (Other n) →+* W n := (back n).comp (rename Subtype.val).toRingHom
  have e : f = C.comp (algebraMap (Poly (Other n)) (K n)) := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro i
    change back n (rename Subtype.val (X i)) = C (algebraMap _ _ (X i))
    rw [rename_X,back,eval₂Hom_X',revVar,dif_neg i.property,away,dif_pos i.property]
    rfl
  exact DFunLike.congr_fun e a

-- These are exactly the denominator identities needed on the independent variables.
def regular (n : ℕ) (p : W n) : Prop :=
  ∃ d : Poly (Other n), d ≠ 0 ∧ ∃ b : Poly Var,
    includePoly n d * wu n p = algebraMap (Poly Var) Ω b ∧
    C (algebraMap (Poly (Other n)) (K n) d) * p = back n b

theorem L29d (n : ℕ) (a : K n) : regular n (C a) := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Poly (Other n)) a
  have hn : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hd : algebraMap (Poly (Other n)) (K n) q ≠ 0 :=
    fun h => hn (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  refine ⟨q,hn,rename Subtype.val p,?_,?_⟩
  · rw [wu,eval₂Hom_C]
    change includePoly n q * _ = includePoly n p
    have e (x) : includePoly n x = embed n (algebraMap (Poly (Other n)) (K n) x) :=
      (IsFractionRing.lift_algebraMap (g := includePoly n) (K := K n) (L40a n) x).symm
    rw [e q,e p,← map_mul,mul_div_cancel₀ _ hd]
  · rw [L29c,← map_mul, mul_div_cancel₀ _ hd]

theorem L29e (n : ℕ) (p q : W n) (hp : regular n p) (hq : regular n q) :
    regular n (p+q) ∧ regular n (p*q) := by
  obtain ⟨a,ha,b,hu,hb⟩ := hp
  obtain ⟨d,hd,e,hv,he⟩ := hq
  let r : Poly (Other n) → Poly Var := fun x => rename Subtype.val x
  have ea (x) : algebraMap (Poly Var) Ω (r x) = includePoly n x := rfl
  have eb (x) : back n (r x) = C (algebraMap (Poly (Other n)) (K n) x) := L29c _ _
  constructor
  · refine ⟨a*d, mul_ne_zero ha hd, r d*b + r a*e,?_,?_⟩
    · rw [map_mul,map_add,map_add,map_mul,map_mul,ea,ea,← hu,← hv]
      ring
    · rw [map_mul,map_mul,map_add,map_mul,map_mul,eb,eb,← hb,← he]
      ring
  · refine ⟨a*d,mul_ne_zero ha hd,b*e,?_,?_⟩
    · rw [map_mul,map_mul,map_mul,← hu,← hv]
      ring
    · rw [map_mul,map_mul,map_mul,← hb,← he]
      ring

def regRing (n : ℕ) : Subring (W n) where
  carrier := {p | regular n p}
  zero_mem' := by change regular n 0; simpa using L29d n 0
  one_mem' := by change regular n 1; simpa using L29d n 1
  add_mem' := fun {p q} hp hq => (L29e n p q hp hq).1
  mul_mem' := fun {p q} hp hq => (L29e n p q hp hq).2
  neg_mem' := by
    intro p hp
    change regular n (-p)
    have e : C (-1 : K n) * p = -p := by rw [map_neg,map_one]; ring
    exact e ▸ (L29e n (C (-1)) p (L29d n _) hp).2

theorem L29f (n : ℕ) (j : WX n) (h : j ≠ some (dep n)) : (X j : W n) ∈ regRing n := by
  change regular n (X j)
  cases j with
  | none =>
    refine ⟨1,one_ne_zero,X (⟨n,none⟩ : Var),?_,?_⟩
    · rw [map_one,one_mul,wu,eval₂Hom_X']
      rfl
    · rw [map_one,map_one,one_mul,back,eval₂Hom_X']
      simp [revVar,wt]
  | some j =>
    have hj : j ≠ dep n := fun e => h (congrArg some e)
    refine ⟨1,one_ne_zero,X (⟨n,some ⟨j,hj⟩⟩ : Var),?_,?_⟩
    · rw [map_one,one_mul]
      change wu n (wx n j) = _
      rw [(L29a n j).1,valX,if_neg hj,raw,dif_pos hj]
      rfl
    · rw [map_one,map_one,one_mul,back,eval₂Hom_X']
      simp [revVar,wx]

theorem L29g (n : ℕ) (p : W n) (hp : p ∈ regRing n) (hz : wu n p = 0) : p = 0 := by
  obtain ⟨d,hd,b,h,h'⟩ := (show regular n p from hp)
  rw [hz,mul_zero] at h
  have hb : b = 0 := IsFractionRing.injective (Poly Var) Ω (h.symm.trans (map_zero _).symm)
  rw [hb,map_zero] at h'
  refine (mul_eq_zero.mp h').resolve_left ?_
  intro he
  have hh : algebraMap (Poly (Other n)) (K n) d = 0 :=
    C_injective _ _ (he.trans (map_zero _).symm)
  exact hd (IsFractionRing.injective _ _ (hh.trans (map_zero _).symm))

theorem L29h (n : ℕ) : wh n ∈ regRing n := by
  unfold wh
  apply Subring.prod_mem
  intro j hj
  apply L29f
  simp [dep,(Finset.mem_erase.mp hj).1]

-- Eliminate the dependent entry after multiplication by a power of its denominator.
theorem L29i (n : ℕ) (p : W n) :
    ∃ r : ℕ, ∃ q ∈ regRing n, ws n ∣ wh n ^ r * p - q := by
  have letter (i : WX n) : ∃ q ∈ regRing n, ws n ∣ wh n * X i - q := by
    by_cases h : i = some (dep n)
    · subst i
      have good (l : Fin 3) (hl : l ≠ 2) : row (wx n) l ∈ regRing n := by
        unfold row
        apply Subring.prod_mem
        intro j _
        apply L29f
        simp [dep,hl]
      refine ⟨-(row (wx n) 0 + row (wx n) 1), (regRing n).neg_mem
        ((regRing n).add_mem (good _ (by decide)) (good _ (by decide))),?_⟩
      have e : wh n * X (some (dep n)) = row (wx n) 2 :=
        Finset.prod_erase_mul _ (fun j => wx n (2,j)) (Finset.mem_univ 0)
      rw [e,sub_neg_eq_add,add_comm]
      exact dvd_refl (ws n)
    · refine ⟨wh n * X i,(regRing n).mul_mem (L29h n) (L29f n i h),?_⟩
      rw [sub_self]; exact dvd_zero _
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,C c,L29d n c,by rw [pow_zero,one_mul,sub_self];exact dvd_zero _⟩
  | add p q hp hq =>
    obtain ⟨r,a,ha,ea⟩ := hp
    obtain ⟨s,b,hb,eb⟩ := hq
    refine ⟨r+s,wh n ^ s * a + wh n ^ r * b,
      (regRing n).add_mem ((regRing n).mul_mem ((regRing n).pow_mem (L29h n) s) ha)
        ((regRing n).mul_mem ((regRing n).pow_mem (L29h n) r) hb),?_⟩
    rw [show wh n ^ (r+s) * (p+q) - (wh n^s*a + wh n^r*b) =
      wh n^s * (wh n^r*p-a) + wh n^r * (wh n^s*q-b) from by rw [pow_add];ring]
    exact dvd_add (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right eb _)
  | mul_X p i hp =>
    obtain ⟨r,a,ha,ea⟩ := hp
    obtain ⟨b,hb,eb⟩ := letter i
    refine ⟨r+1,a*b,(regRing n).mul_mem ha hb,?_⟩
    rw [show wh n ^ (r+1) * (p * X i) - a*b =
      (wh n^r*p-a) * (wh n * X i) + a * (wh n * X i - b) from by rw [pow_succ];ring]
    exact dvd_add (dvd_mul_of_dvd_left ea _) (dvd_mul_of_dvd_right eb _)

-- Setting a third-row entry to zero does not kill the defining equation.
theorem L29j (n : ℕ) (j : Fin (Q n)) : ¬ wx n (2,j) ∣ ws n := by
  let e : W n →+* K n := eval (fun i : WX n => match i with
    | none => 0
    | some a => if a.1 = 0 then 1 else 0)
  have e0 : e (wx n (2,j)) = 0 := by simp [wx,e]
  have e1 : e (ws n) = 1 := by
    simp [ws,sumRow,row,e,wx,map_prod,NeZero.ne (Q n)]
  intro h
  have he := map_dvd e h
  rw [e0,e1,zero_dvd_iff] at he
  exact one_ne_zero he

-- Successively cancel the variable factors of the denominator modulo the row sum.
theorem L29k (n : ℕ) (p : W n) (h : ws n ∣ wh n * p) : ws n ∣ p := by
  have aux (s : Finset (Fin (Q n))) (b : W n) :
      ws n ∣ (∏ j ∈ s, wx n (2,j)) * b → ws n ∣ b := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,mul_assoc]
      rintro ⟨v,hv⟩
      have d : wx n (2,j) ∣ ws n * v := ⟨_,hv.symm⟩
      have pr : Prime (wx n (2,j)) := X_prime
      obtain ⟨w,rfl⟩ := (pr.dvd_or_dvd d).resolve_left (L29j n j)
      apply ih
      exact ⟨w,mul_left_cancel₀ pr.ne_zero (hv.trans (mul_left_comm _ _ _))⟩
  exact aux _ _ h

theorem L29l (n : ℕ) (p : W n) (h : wu n p = 0) : wv n p = 0 := by
  obtain ⟨r,q,hq,hd⟩ := L29i n p
  have he := map_dvd (wu n) hd
  rw [(L29b n).1,zero_dvd_iff,map_sub,map_mul,h,mul_zero,zero_sub,neg_eq_zero] at he
  rw [L29g n q hq he,sub_zero] at hd
  have hp : ws n ∣ p := by
    clear hq he
    induction r with
    | zero => simpa using hd
    | succ r ih =>
      rw [pow_succ',mul_assoc] at hd
      exact ih (L29k n _ hd)
  have hz := map_dvd (wv n) hp
  rwa [(L29b n).2,zero_dvd_iff] at hz

-- Homogenize in t. A regular polynomial after cancellation has a value at t = 0.
abbrev PE (n : ℕ) := Polynomial (E n)
def atZero (n : ℕ) : PE n →+* E n := Polynomial.evalRingHom 0

theorem L29m (n : ℕ) : wu n (wt n) = ind (ι := Var) ⟨n,none⟩ ∧
    wv n (wt n) = Polynomial.X := by
  simp [wt,wu,wv,eval₂Hom_X']

-- After clearing r powers of t, the image in the polynomial ring is divisible
-- by X^r. The quotient b evaluated at zero must give the prescribed specialization.
def transports (n : ℕ) (p : P) : Prop :=
  ∃ r : ℕ, ∃ a : W n, ∃ b : PE n,
    wu n a = wu n (wt n) ^ r * generic p ∧ wv n a = Polynomial.X ^ r * b ∧
      atZero n b = spec n p

theorem L29n (n : ℕ) (p : P) (a : W n)
    (h : wu n a = generic p) (e : atZero n (wv n a) = spec n p) : transports n p :=
  ⟨0,a,wv n a,by rw [pow_zero,one_mul,h],by rw [pow_zero,one_mul],e⟩

theorem L29o (n : ℕ) (p q : P) (hp : transports n p) (hq : transports n q) :
    transports n (p+q) ∧ transports n (p*q) := by
  obtain ⟨r,a,b,ua,va,ea⟩ := hp
  obtain ⟨s,c,d,uc,vc,ec'⟩ := hq
  constructor
  · refine ⟨r+s,wt n ^ s * a + wt n ^ r * c,b+d,?_,?_,?_⟩
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,ua,uc,map_add,pow_add]
      ring
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,va,vc,(L29m n).2,pow_add]
      ring
    · rw [map_add,ea,ec',map_add]
  · refine ⟨r+s,a*c,b*d,?_,?_,?_⟩
    · rw [map_mul,ua,uc,map_mul,pow_add]
      ring
    · rw [map_mul,va,vc,pow_add]
      ring
    · rw [map_mul,ea,ec',map_mul]

theorem L29p (n : ℕ) (p : P) (a : K n) (ha : generic p = embed n a)
    (hb : spec n p = ec n a) : transports n p := by
  apply L29n n p (C a)
  · rw [wu,eval₂Hom_C,ha]
  · rw [wv,eval₂Hom_C,RingHom.comp_apply,hb]
    simp [atZero]

theorem L29q (n : ℕ) (g : Gen) : transports n (X g) := by
  by_cases h : g.1 = n
  · rcases g with ⟨l,j⟩
    change l = n at h
    subst l
    cases j with
    | none =>
      refine L29n n _ (wt n) ?_ ?_
      · rw [(L29m n).1,generic,eval₂Hom_X']
        rfl
      · rw [(L29m n).2,spec,eval₂Hom_X']
        simp [atZero,specVal]
    | some j =>
      cases j with
      | inl j =>
        refine L29n n _ (wx n j) ?_ ?_
        · rw [(L29a n j).1,generic,eval₂Hom_X']
          rfl
        · rw [(L29a n j).2,spec,eval₂Hom_X']
          simp [atZero,specVal]
      | inr j =>
        refine ⟨1,wx n j ^ Q n,0,?_,?_,?_⟩
        · rw [map_pow,(L29a n j).1,(L29m n).1,pow_one,generic,eval₂Hom_X']
          exact (mul_div_cancel₀ _ (L35a (ι := Var) ⟨n,none⟩)).symm
        · have hq : ex n j ^ Q n = 0 := by
            rw [ex,← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (Submodule.mem_sup_right (Ideal.subset_span ⟨j,rfl⟩))
          rw [map_pow,(L29a n j).2,← map_pow,hq,map_zero,mul_zero]
        · rw [map_zero,spec,eval₂Hom_X']
          simp [specVal]
  · apply L29p n _ (value (away n) g)
    · rw [generic,eval₂Hom_X']
      exact (L40c (embed n) (away n) ind g fun _ => L40b n _ h).symm
    · rw [spec,eval₂Hom_X',specVal,dif_neg h]

theorem L29r (n : ℕ) (p : P) : transports n p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    apply L29p n _ (algebraMap k (K n) a)
    · rw [generic,eval₂Hom_C]
      exact DFunLike.congr_fun (RingHom.ext_zmod (algebraMap k Ω)
        ((embed n).comp (algebraMap k (K n)))) _
    · rw [spec,eval₂Hom_C]
      rfl
  | add p q hp hq => exact (L29o n p q hp hq).1
  | mul_X p g hp => exact (L29o n p _ hp (L29q n g)).2

-- All generic relations specialize, including relations involving the y variables.
theorem L29 (n : ℕ) : RingHom.ker generic ≤ RingHom.ker (spec n) := by
  intro p hp
  obtain ⟨r,a,b,hu,hv,he⟩ := L29r n p
  rw [RingHom.mem_ker] at hp ⊢
  rw [hp,mul_zero] at hu
  rw [L29l n a hu] at hv
  have hz : b = 0 := by
    ext d
    rw [← Polynomial.coeff_X_pow_mul b r d,← hv,Polynomial.coeff_zero,Polynomial.coeff_zero]
  rw [← he,hz,map_zero]

end Specialize

-- The first projection of the graph is faithful by L29.
theorem L30 : Function.Injective geom := by
  intro a b hab
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
  change generic p = generic q at hab
  have he : p-q ∈ RingHom.ker generic := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  apply RingHom.mem_ker.mpr
  exact Prod.ext (RingHom.mem_ker.mp he) (funext fun n => RingHom.mem_ker.mp (L29 n he))

theorem L31 : IsDomain H := Function.Injective.isDomain geom L30

theorem L32 : den ≤ nonZeroDivisors H := by
  let := L31
  intro a ha
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact fun he => ha.1 (by rw [he, map_zero])

theorem L33 : IsDomain A := by
  let := L31
  exact IsLocalization.isDomain_of_le_nonZeroDivisors A L32

theorem L34 : CharP A 2 := by
  let := L33
  exact CharP.of_ringHom_of_ne_zero (toA.comp C : k →+* A) 2 (by decide)

theorem L35 (n : ℕ) : t n ≠ 0 := by
  intro hz
  have h := IsLocalization.injective A L32
    (show algebraMap H A (toH (X (tg n))) = algebraMap H A 0 from
      hz.trans (map_zero _).symm)
  have he := congrArg geom h
  rw [map_zero] at he
  change generic (X (tg n)) = 0 at he
  rw [generic, eval₂Hom_X'] at he
  exact X_ne_zero (R := k) (σ := Var) ⟨n,none⟩
    (IsFractionRing.injective (Poly Var) Ω (he.trans (map_zero _).symm))

theorem L36b (p : P) (h : generic p = 0) : toA p = 0 := by
  have he : toH p = 0 := L30 (show geom (toH p) = geom 0 from h.trans (map_zero _).symm)
  exact (congrArg (algebraMap H A) he).trans (map_zero _)

theorem L36 (n : ℕ) : sumRow (x n) = 0 := by
  let z (j : Cell n) : P := X (xg n j)
  have e : generic (sumRow z) = 0 := by
    have he : (fun j => generic (z j)) = valX ind n := by
      funext j
      rw [show z j = X (xg n j) from rfl, generic, eval₂Hom_X']
      rfl
    simp only [sumRow,map_add,L17,he]
    exact L36a n
  have h := L36b _ e
  simp only [sumRow,map_add,row,map_prod] at h
  exact h

theorem L37 (n : ℕ) (j : Cell n) : t n ∣ x n j ^ Q n := by
  have h : generic (X (xg n j) ^ Q n - X (tg n) * X (yg n j)) = 0 := by
    rw [map_sub, map_pow, map_mul, generic, eval₂Hom_X', eval₂Hom_X', eval₂Hom_X']
    change valX ind n j ^ Q n - ind (ι := Var) ⟨n,none⟩ *
      (valX ind n j ^ Q n / ind (ι := Var) ⟨n,none⟩) = 0
    rw [mul_div_cancel₀ _ (L35a _), sub_self]
  have e := L36b _ h
  rw [map_sub, map_pow, map_mul, sub_eq_zero] at e
  exact ⟨toA (X (yg n j)), e⟩

theorem L38 (n : ℕ) : rho n (t n) = 0 ∧ ∀ j, rho n (x n j) = ex n j := by
  have ev (g : Gen) : rho n (toA (X g)) = specVal n g := by
    unfold rho toA
    rw [RingHom.comp_apply, IsLocalization.lift_eq]
    change spec n (X g) = _
    rw [spec, eval₂Hom_X']
  exact ⟨(ev (tg n)).trans (by simp [specVal,tg]),
    fun j => (ev (xg n j)).trans (by simp [specVal,xg])⟩

-- A coefficient argument using smaller truncations in the first two rows.

-- Multiply by the row sum to the power Q n - 1. After truncation the result
-- is a single monomial, even if the original polynomial had three terms.
theorem L39a {F : Type} [CommRing F] [CharP F 2] (n : ℕ) (u v w : F)
    (hu : u ^ (2^n + 1) = 0) (hv : v ^ (2^n + 1) = 0) (hw : w ^ Q n = 0)
    (hd : u+v+w ∣ cross n u v w) :
    u ^ (2^n) * v ^ (2^n) * w ^ (Q n - 1) = 0 := by
  let h : ℕ := 2^n
  have hp : 0 < h := by unfold h; positivity
  have hq : Q n = h+h := by rw [Q,pow_succ,mul_two]
  have le : h+1 ≤ Q n := by omega
  have nu : u ^ Q n = 0 := pow_eq_zero_of_le le hu
  have nv : v ^ Q n = 0 := pow_eq_zero_of_le le hv
  let s := u+v+w
  have ns : s ^ Q n = 0 := by
    unfold s Q
    rw [add_pow_char_pow, add_pow_char_pow]
    change u ^ Q n + v ^ Q n + w ^ Q n = 0
    rw [nu,nv,hw,zero_add,zero_add]
  have e1 : cross n u v w * s ^ h = u^h * v^h * w^h := by
    have e : s ^ h = u^h + v^h + w^h := by
      unfold s h
      rw [add_pow_char_pow,add_pow_char_pow]
    have u2 : (u ^ h)^2 = 0 := by rw [sq, ← pow_add, ← hq, nu]
    have v2 : (v ^ h)^2 = 0 := by rw [sq, ← pow_add, ← hq, nv]
    have w2 : (w ^ h)^2 = 0 := by rw [sq, ← pow_add, ← hq, hw]
    rw [e]
    change (u^h*v^h + u^h*w^h + v^h*w^h) * _ = _
    have he : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    linear_combination (v^h+w^h)*u2 + (u^h+w^h)*v2 + (u^h+v^h)*w2 + (u^h*v^h*w^h)*he
  have e2 : cross n u v w * s ^ (Q n - 1) = 0 := by
    obtain ⟨z,hz⟩ := hd
    rw [hz]
    change s * z * s ^ (Q n - 1) = 0
    rw [mul_comm s z, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), ns, mul_zero]
  let p := u^h * v^h * w^h
  have pp : p * (s - w) = 0 := by
    have du : u ^ h * u = 0 := by rw [← pow_succ]; exact hu
    have dv : v ^ h * v = 0 := by rw [← pow_succ]; exact hv
    unfold p s
    linear_combination (v^h*w^h)*du + (u^h*w^h)*dv
  have eq : p * s ^ (h-1) = p * w ^ (h-1) := by
    obtain ⟨b,hb⟩ := sub_dvd_pow_sub_pow s w (h-1)
    rw [← sub_eq_zero, ← mul_sub, hb, ← mul_assoc, pp, zero_mul]
  rw [show Q n - 1 = h+(h-1) by omega, pow_add, ← mul_assoc, e1] at e2
  change p * s ^ (h-1) = 0 at e2
  rw [eq] at e2
  rw [show Q n - 1 = h+(h-1) by omega, pow_add, ← mul_assoc]
  exact e2

theorem L39b {ι F : Type} [Fintype ι] [Field F] (d : ι → ℕ) :
    (∏ i, (X i : MvPolynomial ι F) ^ d i) ∉
      Ideal.span (Set.range fun i => (X i : MvPolynomial ι F) ^ (d i + 1)) := by
  classical
  let m := Finsupp.equivFunOnFinite.symm d
  have md (i) : m i = d i := by
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply d) i
  have eq : (∏ i, (X i : MvPolynomial ι F) ^ d i) = monomial m 1 := by
    rw [← prod_X_pow_eq_monomial]
    simp_rw [← md]
    exact (Finset.prod_subset (Finset.subset_univ m.support)
      (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])).symm
  rw [eq]
  intro he
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial ι F)).mp he
  have aux (i) : coeff m (c i * X i ^ (d i + 1)) = 0 := by
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    rw [if_neg]
    rw [Finsupp.single_le_iff, md]
    omega
  have hz := congrArg (coeff m) hc
  simp [smul_eq_mul, coeff_sum, aux, coeff_monomial] at hz

theorem L39 (n : ℕ) : witness n (ex n) ≠ 0 := by
  let d (j : Cell n) : ℕ := if j.1 = 2 then Q n - 1 else 2^n
  let J : Ideal (Block n) :=
    Ideal.span (Set.range fun j : Cell n => (X j : Block n) ^ (d j + 1))
  let f := Ideal.Quotient.mk J
  let z (j) := f (X j)
  have hlt (j : Cell n) : d j + 1 ≤ Q n := by
    have hp : 0 < 2^n := by positivity
    have hq : Q n = 2^n * 2 := pow_succ 2 n
    unfold d
    split <;> omega
  have kill (j : Cell n) : z j ^ (d j + 1) = 0 := by
    unfold z
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
  have killRow (i : Fin 3) : row z i ^ (d (i,0) + 1) = 0 := by
    unfold row
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_zero (f := fun j : Fin (Q n) => z (i,j) ^ (d (i,0)+1))
      (Finset.mem_univ (0 : Fin (Q n))) (kill (i,0))
  have qpos' : 0 < Q n := Nat.pos_of_ne_zero (NeZero.ne _)
  have kw : row z 2 ^ Q n = 0 := by
    simpa [d,Nat.sub_add_cancel qpos'] using killRow 2
  let y : Cell n → Block n := X
  intro hn
  have Hmem : witness n y ∈ rel n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [witness,cross,map_add,map_mul,map_pow,row,map_prod]
    exact hn
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp Hmem
  have hz : f b = 0 := by
    have le : Ideal.span (Set.range fun j : Cell n => (X j : Block n) ^ Q n) ≤ J := by
      rw [Ideal.span_le]
      rintro _ ⟨j,rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_pow]
      exact pow_eq_zero_of_le (hlt j) (kill j)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (le hb)
  have hd : sumRow z ∣ witness n z := by
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp ha
    rw [hr] at he
    have e := congrArg f he
    rw [map_add, hz, add_zero,map_mul] at e
    refine ⟨f r,?_⟩
    simp only [sumRow,witness,cross,map_add,map_mul,map_pow,row,map_prod] at e
    exact e.symm
  have ne : f (∏ i, X i ^ d i) ≠ 0 :=
    fun h => L39b (F := K n) d (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let : Nontrivial (Block n ⧸ J) := ⟨_,_,ne⟩
  let : CharP (Block n ⧸ J) 2 := CharP.of_ringHom_of_ne_zero (f.comp C : K n →+* _) 2 (by decide)
  have res := L39a n (row z 0) (row z 1) (row z 2) (killRow 0) (killRow 1) kw hd
  apply L39b (F := K n) d
  change _ ∈ J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_prod, Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [map_pow,d,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_true, Finset.prod_pow]
  exact res

-- Every polynomial in the generators eventually uses only outside blocks.
theorem L40d (p : P) : ∃ m : ℕ, ∀ n ≥ m, ∃ a : K n,
    embed n a = generic p ∧ spec n p = ec n a := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun n _ => ⟨algebraMap k (K n) c,?_,?_⟩⟩
    · rw [generic,eval₂Hom_C]
      exact DFunLike.congr_fun (RingHom.ext_zmod ((embed n).comp (algebraMap k (K n)))
        (algebraMap k Ω)) c
    · rw [spec,eval₂Hom_C]
      rfl
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨l,hl⟩ := hq
    refine ⟨max m l,?_⟩
    intro n hn
    obtain ⟨a,ha,ha'⟩ := hm n (by omega)
    obtain ⟨b,hb,hb'⟩ := hl n (by omega)
    exact ⟨a+b,by rw [map_add,map_add,ha,hb],by rw [map_add,map_add,ha',hb']⟩
  | mul_X p g hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨max m (g.1+1),?_⟩
    intro n hn
    obtain ⟨a,ha,ha'⟩ := hm n (by omega)
    have hg : g.1 ≠ n := by omega
    refine ⟨a * value (away n) g,?_,?_⟩
    · rw [map_mul,map_mul,ha,generic,eval₂Hom_X']
      exact congrArg _ (L40c (embed n) (away n) ind g (fun _ => L40b n _ hg))
    · rw [map_mul,map_mul,ha',spec,eval₂Hom_X',specVal,dif_neg hg]

theorem L40e (n : ℕ) (a : H) : rho n (algebraMap H A a) = sp n a := by
  unfold rho
  rw [IsLocalization.lift_eq]

theorem L40f (a : H) (ha : a ≠ 0) : ∃ m : ℕ, ∀ n ≥ m, IsUnit (sp n a) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨m,hm⟩ := L40d p
  refine ⟨m,?_⟩
  intro n hn
  obtain ⟨b,hb,hb'⟩ := hm n hn
  have ne : b ≠ 0 := by
    intro h
    apply ha
    apply L30
    rw [map_zero]
    change generic p = 0
    rw [← hb,h,map_zero]
  change IsUnit (spec n p)
  rw [hb']
  exact (isUnit_iff_ne_zero.mpr ne).map _

theorem L40 (a : A) (ha : a ≠ 0) : ∃ m : ℕ, ∀ n ≥ m, IsUnit (rho n a) := by
  obtain ⟨⟨p,d⟩,h⟩ := IsLocalization.surj den a
  change a * algebraMap H A d = algebraMap H A p at h
  have hp : p ≠ 0 := by
    intro hz
    apply ha
    apply (IsLocalization.map_units A d).mul_right_cancel
    rw [h,hz,map_zero,zero_mul]
  obtain ⟨m,hm⟩ := L40f p hp
  refine ⟨m,?_⟩
  intro n hn
  apply isUnit_of_mul_isUnit_left (y := rho n (algebraMap H A d))
  rw [← map_mul,h,L40e]
  exact hm n hn

theorem L41 (c : ℕ) (a : A) (ha : a ≠ 0) :
    ∃ n, c ≤ Q n ∧ ¬ t n ∣ a * witness n (x n) := by
  obtain ⟨m, hm⟩ := L40 a ha
  let n := max m c
  have hn : c ≤ Q n := (le_max_right m c).trans
    ((Nat.lt_succ_self n).le.trans (Nat.lt_two_pow_self (n := n+1)).le)
  refine ⟨n, hn, ?_⟩
  rintro ⟨b,hb⟩
  have he := congrArg (rho n) hb
  obtain ⟨ht,hx⟩ := L38 n
  rw [map_mul, map_mul, ht, zero_mul] at he
  apply L39 n
  apply (hm n (le_max_left _ _)).mul_left_cancel
  rw [mul_zero, ← he]
  congr 1
  simp only [witness,cross,map_add,map_mul,map_pow,row,map_prod,hx]

theorem L42 : NoLift A := by
  let := L33
  let := L34
  exact L21 t x L35 L36 L37 L41

-- Erasing a block is an endomorphism of H. Commuting two such erasures
-- lets us combine denominators without a cancellation at any block.
def resH (n : ℕ) : H →+* K n := (aug n).comp (sp n)

theorem L43a (n : ℕ) (b : E n) : IsUnit b ↔ aug n b ≠ 0 := by
  refine ⟨fun h => (h.map (aug n)).ne_zero, fun h => ?_⟩
  have e : b ^ Q n = ec n (aug n b) ^ Q n := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    let f := Ideal.Quotient.mk (rel n)
    have hz (j : Cell n) : f (X j) ^ Q n = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.mem_sup_right (Ideal.subset_span ⟨j,rfl⟩))
    change f p ^ Q n = ec n (constantCoeff p) ^ Q n
    have : Nontrivial (E n) := (aug n).domain_nontrivial
    have : CharP (E n) 2 := CharP.of_ringHom_of_ne_zero (ec n) 2 (by decide)
    clear h
    induction p using MvPolynomial.induction_on with
    | C c => rw [constantCoeff_C]; rfl
    | add p q hp hq =>
      rw [map_add,map_add,map_add]
      have eq (u v : E n) : (u + v)^Q n = u^Q n + v^Q n := add_pow_char_pow u v 2 (n+1)
      rw [eq,eq,hp,hq]
    | mul_X p j hp =>
      have eq (u v : E n) : (u*v)^Q n = u^Q n * v^Q n := mul_pow u v (Q n)
      rw [map_mul,eq,hz,mul_zero,map_mul,constantCoeff_X,mul_zero,map_zero,
        zero_pow (NeZero.ne _)]
  have u : IsUnit (b ^ Q n) := by
    rw [e]
    exact ((isUnit_iff_ne_zero.mpr h).map _).pow _
  have eq : b ^ Q n = b * b ^ (Q n - 1) := by
    rw [← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne _))]
  rw [eq] at u
  exact isUnit_of_mul_isUnit_left u

def zap (n : ℕ) : P →+* P :=
  eval₂Hom C (fun g : Gen => if g.1 = n then 0 else X g)

theorem L43b (n : ℕ) : generic.comp (zap n) = (embed n).comp ((resH n).comp toH) := by
  refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  intro g
  change generic (zap n (X g)) = embed n (aug n (spec n (X g)))
  rw [zap,eval₂Hom_X',spec,eval₂Hom_X',specVal]
  by_cases h : g.1 = n
  · rw [if_pos h,dif_pos h,map_zero]
    cases g with
    | mk l j =>
      change l = n at h
      subst l
      cases j with
      | none => simp
      | some j =>
        cases j with
        | inl j => simp [aug,ex,Ideal.Quotient.lift_mk]
        | inr j => simp
  · rw [if_neg h,dif_neg h,generic,eval₂Hom_X']
    have e (z : K n) : aug n (ec n z) = z := by
      change constantCoeff (C z : Block n) = z
      rw [constantCoeff_C]
    rw [e]
    exact (L40c (embed n) (away n) ind g fun j => L40b n _ h).symm

def cut (n : ℕ) : H →+* H :=
  Ideal.Quotient.lift relations (toH.comp (zap n)) (by
    intro p hp
    apply L30
    rw [map_zero]
    change (generic.comp (zap n)) p = 0
    rw [L43b,RingHom.comp_apply,RingHom.comp_apply,
      show toH p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero,map_zero])

theorem L43c (n : ℕ) (a : H) : geom (cut n a) = embed n (resH n a) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun (L43b n) p

theorem L43d (n : ℕ) (a : H) : IsUnit (sp n a) ↔ cut n a ≠ 0 := by
  rw [L43a]
  change resH n a ≠ 0 ↔ _
  constructor
  · intro h e
    apply h
    apply (embed n).injective
    rw [← L43c,e,map_zero,map_zero]
  · intro h e
    apply h
    apply L30
    rw [L43c,e,map_zero,map_zero]

def genH (g : Gen) : H := toH (X g)

theorem L43e (n : ℕ) (g : Gen) : cut n (genH g) = if g.1 = n then 0 else genH g := by
  change toH (zap n (X g)) = _
  rw [zap,eval₂Hom_X']
  split <;> simp [genH]

theorem L43f (n m : ℕ) (a : H) : cut n (cut m a) = cut m (cut n a) := by
  have eq : (cut n).comp ((cut m).comp toH) = (cut m).comp ((cut n).comp toH) := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro g
    change cut n (cut m (genH g)) = cut m (cut n (genH g))
    rw [L43e m,L43e n g]
    split <;> split <;> simp_all only [map_zero,L43e, ↓reduceIte]
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun eq p

theorem L43g (a : H) : ∃ m : ℕ, ∀ n ≥ m, cut n a = a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change ∃ m : ℕ, ∀ n ≥ m, cut n (toH p) = toH p
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun n _ => ?_⟩
    exact DFunLike.congr_fun (RingHom.ext_zmod ((cut n).comp (toH.comp C)) (toH.comp C)) c
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨l,hl⟩ := hq
    refine ⟨max m l,?_⟩
    intro n hn
    rw [map_add,map_add,hm n (by omega),hl n (by omega)]
  | mul_X p g hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨max m (g.1+1),?_⟩
    intro n hn
    rw [map_mul,map_mul,hm n (by omega)]
    change _ * cut n (genH g) = _
    rw [L43e,if_neg (by omega : g.1 ≠ n)]
    rfl

theorem L43h (n : ℕ) : genH (tg n) ≠ 0 := by
  intro h
  apply L35 n
  exact (congrArg (algebraMap H A) h).trans (map_zero _)

-- At the fresh block n the sum reduces to a. At any other block, a zero
-- would force both a and b to vanish there by erasing n as well.
theorem L43i (n : ℕ) (a b : H) (ha : cut n a = a) (hna : a ≠ 0)
    (hab : ∀ i, cut i a ≠ 0 ∨ cut i b ≠ 0) : a + genH (tg n) * b ∈ den := by
  have e (i) : cut i (genH (tg n)) = if n = i then 0 else genH (tg n) := L43e _ _
  have hn : cut n (a + genH (tg n) * b) = a := by rw [map_add,map_mul,e,if_pos rfl,zero_mul,add_zero,ha]
  have := L31
  constructor
  · intro h
    have hz := L30 (h.trans (map_zero geom).symm)
    apply hna
    rw [← hn,hz,map_zero]
  intro i
  rw [L43d]
  intro h
  have hz : cut i a = 0 := by rw [← hn,L43f,h,map_zero]
  by_cases hi : n = i
  · subst i
    exact hna (ha.symm.trans hz)
  rw [map_add,hz,zero_add,map_mul,e,if_neg hi] at h
  exact mul_ne_zero (L43h n) ((hab i).resolve_left (not_not.mpr hz)) h

def freeGen (i : Var) : Gen :=
  match i.2 with
  | none => tg i.1
  | some j => xg i.1 j.1

def liftFree (n : ℕ) : Poly (Other n) →+* H :=
  toH.comp (rename (fun j : Other n => freeGen j.1)).toRingHom

theorem L43j (n : ℕ) (p : Poly (Other n)) :
    resH n (liftFree n p) = algebraMap (Poly (Other n)) (K n) p ∧
    cut n (liftFree n p) = liftFree n p := by
  have eg : geom.comp (liftFree n) = includePoly n := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro j
    change generic (rename (fun i : Other n => freeGen i.1) (X j)) =
      algebraMap (Poly Var) Ω (rename Subtype.val (X j))
    rw [rename_X, rename_X,generic,eval₂Hom_X']
    rcases j with ⟨⟨m,_|⟨i,hi⟩⟩,h⟩
    · rfl
    · change valX ind m i = ind (ι := Var) ⟨m,some ⟨i,hi⟩⟩
      rw [valX,if_neg hi,raw,dif_pos hi]
  have e : (cut n).comp (liftFree n) = liftFree n := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro j
    change cut n (toH (rename (fun i : Other n => freeGen i.1) (X j))) =
      toH (rename (fun i : Other n => freeGen i.1) (X j))
    rw [rename_X]
    have h : (freeGen j.1).1 ≠ n := by
      rcases j with ⟨⟨m,_|i⟩,h⟩ <;> exact h
    exact (L43e _ _).trans (if_neg h)
  have hp : cut n (liftFree n p) = liftFree n p := DFunLike.congr_fun e p
  refine ⟨(embed n).injective ?_,hp⟩
  rw [← L43c,hp,embed,IsFractionRing.lift_algebraMap]
  exact DFunLike.congr_fun eg p

theorem L43k (n : ℕ) (a : H) : eps n (algebraMap H A a) = resH n a := by
  rw [eps,RingHom.comp_apply,L40e]
  rfl

theorem L43 : Function.Surjective (eps 0) := by
  intro z
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Poly (Other 0)) z
  let b := liftFree 0 q
  have hn : algebraMap (Poly (Other 0)) (K 0) q ≠ 0 :=
    fun e => mem_nonZeroDivisors_iff_ne_zero.mp hq (IsFractionRing.injective _ _ (e.trans (map_zero _).symm))
  have hb : b ≠ 0 := fun e => hn ((L43j 0 q).1.symm.trans (by change resH 0 b = 0; rw [e,map_zero]))
  have hs := L43i 0 b 1 (L43j 0 q).2 hb (fun _ => Or.inr (by rw [map_one]; have := L31; exact one_ne_zero))
  let d : den := ⟨_,hs⟩
  have he : eps 0 (algebraMap H A d) = algebraMap (Poly (Other 0)) (K 0) q := by
    rw [L43k]
    apply (embed 0).injective
    rw [← L43c]
    change geom (cut 0 (b + genH (tg 0) * 1)) = _
    rw [map_add,map_mul,L43e,if_pos (show (tg 0).1 = 0 from rfl),zero_mul,add_zero,L43c]
    exact congrArg (embed 0) (L43j 0 q).1
  refine ⟨IsLocalization.mk' A (liftFree 0 p) d, ?_⟩
  apply mul_right_cancel₀ hn
  rw [div_mul_cancel₀ _ hn,← he,← map_mul,IsLocalization.mk'_spec,L43k,(L43j 0 p).1]

-- Local finite generation over the fraction field of the fixed subring.
def fixed (n : ℕ) : Subring H := (cut n).eqLocus (RingHom.id H)
def outside (n : ℕ) : Submonoid H :=
  (nonZeroDivisors (fixed n)).map (fixed n).subtype
abbrev Chart (n : ℕ) := Localization (outside n)
abbrev Letter (n : ℕ) := Option (Cell n ⊕ Cell n)

theorem L44a (n : ℕ) : ∀ a ∈ outside n, cut n a ≠ 0 := by
  have := L31
  rintro _ ⟨a,ha,rfl⟩
  have eq : cut n a = a := a.property
  exact fun h => mem_nonZeroDivisors_iff_ne_zero.mp ha (Subtype.ext (eq.symm.trans h))

theorem L44b (n : ℕ) : IsNoetherianRing (Chart n) := by
  have := L31
  let D := fixed n
  let M := outside n
  let F := FractionRing D
  let i := algebraMap H (Chart n)
  let f := i.comp D.subtype
  have hu (s : nonZeroDivisors D) : IsUnit (f s) :=
    IsLocalization.map_units (Chart n) (⟨s.1, s.1, s.2,rfl⟩ : M)
  let j : F →+* Chart n := IsLocalization.lift (M := nonZeroDivisors D) (S := F) (P := Chart n) (g := f) hu
  have hj (s : D) : j (algebraMap D F s) = i s := IsLocalization.lift_eq hu s
  let ev : MvPolynomial (Letter n) F →+* Chart n :=
    eval₂Hom j (fun g => i (genH ⟨n,g⟩))
  have c (r : F) : ev (C r) = j r := eval₂Hom_C _ _ _
  have base (a : H) (ha : cut n a = a) : i a ∈ ev.range := by
    let b : D := ⟨a,ha⟩
    exact ⟨C (algebraMap D F b), (c _).trans (hj b)⟩
  have gmem (g : Gen) : i (genH g) ∈ ev.range := by
    by_cases h : g.1 = n
    · rcases g with ⟨l,g⟩
      change l = n at h
      subst l
      exact ⟨X g, eval₂Hom_X' _ _ g⟩
    · exact base _ ((L43e n g).trans (if_neg h))
  have all (a : H) : i a ∈ ev.range := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    change i (toH p) ∈ ev.range
    induction p using MvPolynomial.induction_on with
    | C r =>
      apply base
      exact DFunLike.congr_fun (RingHom.ext_zmod ((cut n).comp (toH.comp C)) (toH.comp C)) r
    | add p q hp hq =>
      rw [map_add,map_add]
      exact ev.range.add_mem hp hq
    | mul_X p g hp =>
      rw [map_mul,map_mul]
      exact ev.range.mul_mem hp (gmem g)
  have sur : Function.Surjective ev := by
    intro a
    obtain ⟨⟨b,d⟩,h⟩ := IsLocalization.surj M a
    change a * i d = i b at h
    obtain ⟨s,hs,he⟩ := d.property
    change (s : H) = d.val at he
    have hn : algebraMap D F s ≠ 0 :=
      fun e => mem_nonZeroDivisors_iff_ne_zero.mp hs (IsFractionRing.injective D F (e.trans (map_zero _).symm))
    have hd : i d * j (algebraMap D F s)⁻¹ = 1 := by
      rw [← he, ← hj, ← map_mul, mul_inv_cancel₀ hn,map_one]
    obtain ⟨p,hp⟩ := all b
    exact ⟨p * C (algebraMap D F s)⁻¹, by rw [map_mul, hp,c,← h,mul_assoc,hd,mul_one]⟩
  exact isNoetherianRing_of_surjective _ _ ev sur

theorem L44c (n : ℕ) (I : Ideal H) :
    ∃ J : Ideal H, J.FG ∧ J ≤ I ∧ ∀ y ∈ I, ∃ s : H, cut n s ≠ 0 ∧ s * y ∈ J := by
  have := L44b n
  have := L31
  let f := algebraMap H (Chart n)
  let S : Set (Ideal (Chart n)) := {K | ∃ J : Ideal H, J.FG ∧ J ≤ I ∧ K = J.map f}
  have wf : WellFounded (fun x y : Ideal (Chart n) => x > y) := isNoetherian_iff.mp inferInstance
  obtain ⟨_, ⟨J,hJ,hJI,rfl⟩,hmax⟩ :=
    wf.has_min S ⟨_,⊥,Submodule.fg_bot,bot_le,rfl⟩
  refine ⟨J,hJ,hJI,?_⟩
  intro y hy
  let L := J ⊔ Ideal.span {y}
  have le : L.map f ≤ J.map f := by
    by_contra h
    exact hmax _ ⟨L, Submodule.FG.sup hJ (Submodule.fg_span (Set.finite_singleton y)),
      sup_le hJI ((Ideal.span_singleton_le_iff_mem I).mpr hy), rfl⟩
      (lt_of_le_not_ge (Ideal.map_mono le_sup_left) h)
  have hm : f y ∈ J.map f := le (Ideal.mem_map_of_mem f
    (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton y))))
  obtain ⟨⟨v,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff (outside n) (Chart n)).mp hm
  have sub : outside n ≤ nonZeroDivisors H := by
    intro a ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun e => L44a n a ha (by rw [e,map_zero])
  refine ⟨s,L44a n _ s.2,?_⟩
  have eq : (s : H) * y = v := by
    apply IsLocalization.injective (Chart n) sub
    rw [mul_comm (s : H) y, map_mul]
    exact he
  exact eq.symm ▸ v.property

-- Combine finitely many local generating sets and clear denominators simultaneously.
theorem L44d (I : Ideal H) (m : ℕ) :
    ∃ J : Ideal H, J.FG ∧ J ≤ I ∧
    ∀ y ∈ I, ∃ b : H, b * y ∈ J ∧ ∀ n < m, cut n b ≠ 0 := by
  have := L31
  induction m with
  | zero =>
    exact ⟨⊥,Submodule.fg_bot,bot_le,fun y _ => ⟨0,by simp,by simp⟩⟩
  | succ m ih =>
    obtain ⟨J,hJ,hJI,hJ'⟩ := ih
    obtain ⟨L,hL,hLI,hL'⟩ := L44c m I
    refine ⟨J ⊔ L,Submodule.FG.sup hJ hL,sup_le hJI hLI,?_⟩
    intro y hy
    obtain ⟨b,hb,hb'⟩ := hJ' y hy
    obtain ⟨s,hs,hs'⟩ := hL' y hy
    by_cases hz : cut m b = 0
    · let w := ∏ i ∈ Finset.range m, genH (tg i)
      have hm : cut m w ≠ 0 := by
        unfold w
        rw [map_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        have e : (tg i).1 ≠ m := (Finset.mem_range.mp hi).ne
        rw [L43e,if_neg e]
        exact L43h i
      refine ⟨b + w*s,?_,?_⟩
      · rw [add_mul,mul_assoc]
        exact Submodule.mem_sup.mpr ⟨_,hb,_,L.mul_mem_left w hs',rfl⟩
      intro i hi
      rw [map_add,map_mul]
      by_cases he : i = m
      · subst i
        rw [hz,zero_add]
        exact mul_ne_zero hm hs
      have him : i < m := by omega
      have hw : cut i w = 0 := by
        unfold w
        rw [map_prod]
        exact Finset.prod_eq_zero (f := fun j => cut i (genH (tg j)))
          (Finset.mem_range.mpr him) ((L43e i (tg i)).trans (if_pos rfl))
      rw [hw,zero_mul,add_zero]
      exact hb' i him
    · refine ⟨b,Submodule.mem_sup_left hb,?_⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · exact hb' i h
      · exact hz

-- A single nonzero element of the ideal handles all sufficiently large blocks.
theorem L44e (I : Ideal H) :
    ∃ J : Ideal H, J.FG ∧ J ≤ I ∧ ∀ y ∈ I, ∃ s : den, (s : H) * y ∈ J := by
  by_cases he : ∃ a ∈ I, a ≠ 0
  · obtain ⟨a,ha,hne⟩ := he
    obtain ⟨m,hm⟩ := L43g a
    obtain ⟨J,hJ,hJI,hJ'⟩ := L44d I m
    refine ⟨Ideal.span {a} ⊔ J,Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton a)) hJ,
      sup_le ((Ideal.span_singleton_le_iff_mem I).mpr ha) hJI,?_⟩
    intro y hy
    obtain ⟨b,hb,hb'⟩ := hJ' y hy
    have hs : ∀ i, cut i a ≠ 0 ∨ cut i b ≠ 0 := by
      intro i
      rcases lt_or_ge i m with h|h
      · exact Or.inr (hb' i h)
      · exact Or.inl (by rw [hm i h]; exact hne)
    refine ⟨⟨_,L43i m a b (hm m le_rfl) hne hs⟩,?_⟩
    change (a + genH (tg m) * b) * y ∈ _
    rw [add_mul,mul_assoc]
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),_,
      J.mul_mem_left _ hb,rfl⟩
  · push Not at he
    exact ⟨⊥,Submodule.fg_bot,bot_le,fun y hy => ⟨1,by rw [he y hy];simp⟩⟩

theorem L44 : IsNoetherianRing A := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro K'
  let f := algebraMap H A
  let I := K'.comap f
  obtain ⟨J,hJ,hJI,hJ'⟩ := L44e I
  have eq : K' = J.map f := by
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr hJI)
    intro x hx
    obtain ⟨⟨b,d⟩,h⟩ := IsLocalization.surj den x
    change x * f d = f b at h
    have hb : b ∈ I := by
      change f b ∈ K'
      rw [← h, mul_comm x]
      exact K'.mul_mem_left _ hx
    obtain ⟨s,hs⟩ := hJ' b hb
    have mem := Ideal.mem_map_of_mem f hs
    rw [map_mul,← h, mul_comm x, ← mul_assoc, ← map_mul] at mem
    have hu : IsUnit (f ((s : H) * d)) := IsLocalization.map_units A (s*d)
    obtain ⟨w,hw⟩ := hu.exists_left_inv
    have he := (J.map f).mul_mem_left w mem
    rwa [← mul_assoc,hw,one_mul] at he
  obtain ⟨S,hS,h⟩ := Submodule.fg_def.mp hJ
  change Ideal.span S = J at h
  rw [eq,← h,Ideal.map_span]
  exact Submodule.fg_span (hS.image f)

-- Assemble the connected counterexample and its quotient map.
theorem L45 : IsNoetherianRing R := by
  let := L28
  let := L44
  exact L10 (U := A) (V := C0) (K := K 0) (eps 0) residue L43 L27

theorem L46 : CharZero R := by
  let := L26
  exact L6 (U := A) (V := C0) (K := K 0) (eps 0) residue

theorem L47 : IsReduced R := by
  let := L25
  let := L33
  exact L7 (U := A) (V := C0) (K := K 0) (eps 0) residue

theorem L48 : Connected R := by
  let := L25
  let := L33
  exact L8 (U := A) (V := C0) (K := K 0) (eps 0) residue

set_option maxHeartbeats 1200000 in
theorem L49 : Function.Surjective
    (leftMap (U := A) (V := C0) (K := K 0) (eps 0) residue) :=
  L4 (U := A) (V := C0) (K := K 0) (eps 0) residue L27

set_option maxHeartbeats 1200000 in
theorem not_main : ¬ (type_of% @main) := by
  let := L45
  let := L46
  exact L3 (S := R) (A := A) L48 _ L49 L42

end

end OMA.S_mo_285146
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285146.main) := OMA.S_mo_285146.not_main

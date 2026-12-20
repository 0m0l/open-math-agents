import OMAStatements.S_mo_311911

namespace OMA.P_mo_311911

open OMA.S_mo_311911

private abbrev F := ZMod 2

section Invariant

variable {A B : DGA F}

private theorem add_self_eq_zero (x : A.V) : x + x = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun a : F => a • x) h

private theorem neg_eq_self (x : A.V) : -x = x :=
  neg_eq_of_add_eq_zero_right (add_self_eq_zero x)

private theorem sign_eq_self (i : ℤ) (x : A.V) : sign i x = x := by
  simp [sign, neg_eq_self (A := A)]

private theorem homog_add {i : ℤ} {x y : A.V} (hx : Homogeneous A i x)
    (hy : Homogeneous A i y) : Homogeneous A i (x + y) := by
  unfold Homogeneous at *
  rw [map_add, hx, hy]

private theorem homog_mul {i j : ℤ} {x y : A.V} (hx : Homogeneous A i x)
    (hy : Homogeneous A j y) : Homogeneous A (i+j) (A.mul x y) :=
  A.mul_deg i j x y hx hy

private theorem mul_add_left (x y z : A.V) :
    A.mul (x + y) z = A.mul x z + A.mul y z := by
  rw [map_add, LinearMap.add_apply]

private theorem diff_mul {i : ℤ} {x y : A.V} (hx : Homogeneous A i x) :
    A.d (A.mul x y) = A.mul (A.d x) y + A.mul x (A.d y) := by
  rw [A.leibniz i x y hx, sign_eq_self]

private theorem comm_of (hA : GradedComm A) {i j : ℤ} {x y : A.V}
    (hx : Homogeneous A i x) (hy : Homogeneous A j y) : A.mul x y = A.mul y x := by
  simpa only [sign_eq_self] using hA i j x y hx hy

private theorem square_add {i : ℤ} (hA : GradedComm A) {x y : A.V}
    (hx : Homogeneous A i x) (hy : Homogeneous A i y) :
    A.mul (x+y) (x+y) = A.mul x x + A.mul y y := by
  simp only [map_add, LinearMap.add_apply, comm_of hA hx hy]
  rw [add_assoc (A.mul x x), ← add_assoc (A.mul y x), add_self_eq_zero, zero_add]

private theorem square_mul {i j : ℤ} (hA : GradedComm A) {x y : A.V}
    (hx : Homogeneous A i x) (hy : Homogeneous A j y) :
    A.mul (A.mul x y) (A.mul x y) = A.mul (A.mul x x) (A.mul y y) := by
  rw [A.assoc x y, ← A.assoc y x, comm_of hA hy hx, A.assoc x y, ← A.assoc x x]

private theorem square_cycle {i : ℤ} (hA : GradedComm A) {x : A.V}
    (hx : Homogeneous A i x) : Cycle A (i+i) (A.mul x x) := by
  refine ⟨homog_mul hx hx, ?_⟩
  rw [diff_mul hx, comm_of hA (A.d_deg i x hx) hx, add_self_eq_zero]

private theorem boundary_cycle {i : ℤ} {x : A.V} (hx : Boundary A i x) :
    Cycle A i x := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨by simpa [Homogeneous] using A.d_deg (i - 1) u hu, A.d_sq u⟩

private theorem boundary_add {i : ℤ} {x y : A.V} (hx : Boundary A i x)
    (hy : Boundary A i y) : Boundary A i (x+y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u+v, homog_add hu hv, map_add _ _ _⟩

private theorem cycle_add {i : ℤ} {x y : A.V} (hx : Cycle A i x) (hy : Cycle A i y) :
    Cycle A i (x+y) :=
  ⟨homog_add hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩

private theorem mul_boundary (_hA : GradedComm A) {i j : ℤ} {x y : A.V}
    (hx : Cycle A i x) (hy : Boundary A j y) : Boundary A (i+j) (A.mul x y) := by
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨A.mul x v, ?_, ?_⟩
  · simpa [Int.add_sub_assoc] using homog_mul hx.1 hv
  · rw [diff_mul hx.1, hx.2, map_zero, LinearMap.zero_apply, zero_add]

private theorem boundary_mul (hA : GradedComm A) {i j : ℤ} {x y : A.V}
    (hx : Boundary A i x) (hy : Cycle A j y) : Boundary A (i+j) (A.mul x y) := by
  rw [comm_of hA (boundary_cycle hx).1 hy.1, add_comm i j]
  exact mul_boundary hA hy hx

private theorem map_cycle (f : Mor A B) {i : ℤ} {x : A.V} (hx : Cycle A i x) :
    Cycle B i (f.map x) :=
  ⟨f.map_deg i x hx.1, by rw [← f.map_d, hx.2, map_zero]⟩

private theorem map_boundary (f : Mor A B) {i : ℤ} {x : A.V} (hx : Boundary A i x) :
    Boundary B i (f.map x) := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨f.map u, f.map_deg _ _ hu, (f.map_d u).symm⟩

private def Vanishing (A : DGA F) : Prop := ∀ x, Cycle A 3 x → Boundary A 3 x

private theorem vanishing_iff (f : Mor A B) (hf : Quasi f) :
    Vanishing A ↔ Vanishing B := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, he⟩ := hf.1 3 y hy
    have hs := boundary_add he (map_boundary f (h x hx))
    simpa only [sub_add_cancel] using hs
  · intro h x hx
    exact hf.2 3 x hx (h _ (map_cycle f hx))

private def Witness (A : DGA F) : Prop :=
  ∃ a b t, Cycle A 2 a ∧ Cycle A 2 b ∧ Homogeneous A 3 t ∧
    Boundary A 4 (A.mul a a) ∧ Boundary A 4 (A.mul b b) ∧
    A.d t = A.mul a b ∧ ¬ Boundary A 6 (A.mul t t)

/-- Changing the representatives of the two input classes changes the square
of a primitive by a boundary. Here the squares of both input classes vanish. -/
private theorem adjust (hA : GradedComm A) {a b p q t : A.V}
    (ha : Cycle A 2 a) (hb : Cycle A 2 b)
    (hp : Homogeneous A 1 p) (hq : Homogeneous A 1 q)
    (hta : Homogeneous A 3 t) (ht : A.d t = A.mul (a + A.d p) (b + A.d q))
    (ha₂ : Boundary A 4 (A.mul a a)) (hb₂ : Boundary A 4 (A.mul b b)) :
    ∃ t', Homogeneous A 3 t' ∧ A.d t' = A.mul a b ∧
      Boundary A 6 (A.mul t t + A.mul t' t') := by
  have hp' : Homogeneous A 2 (A.d p) := A.d_deg 1 p hp
  have hq' : Homogeneous A 2 (A.d q) := A.d_deg 1 q hq
  have hdq : Cycle A 2 (A.d q) := ⟨hq', A.d_sq q⟩
  let r := A.mul p b
  let s := A.mul a q
  let u := A.mul p (A.d q)
  have hr : Homogeneous A 3 r := homog_mul hp hb.1
  have hs : Homogeneous A 3 s := homog_mul ha.1 hq
  have hu : Homogeneous A 3 u := homog_mul hp hq'
  have dr : A.d r = A.mul (A.d p) b := by
    dsimp [r]
    rw [diff_mul hp, hb.2, map_zero, add_zero]
  have ds : A.d s = A.mul a (A.d q) := by
    dsimp [s]
    rw [diff_mul ha.1, ha.2, map_zero, LinearMap.zero_apply, zero_add]
  have du : A.d u = A.mul (A.d p) (A.d q) := by
    dsimp [u]
    rw [diff_mul hp, A.d_sq, map_zero, add_zero]
  have hq₂ : Boundary A 4 (A.mul (A.d q) (A.d q)) :=
    mul_boundary hA (j := 2) hdq ⟨q, hq, rfl⟩
  have br : Boundary A 6 (A.mul r r) := by
    dsimp [r]
    rw [square_mul hA hp hb.1]
    exact mul_boundary hA (square_cycle hA hp) hb₂
  have bs : Boundary A 6 (A.mul s s) := by
    dsimp [s]
    rw [square_mul hA ha.1 hq]
    exact boundary_mul hA ha₂ (square_cycle hA hq)
  have bu : Boundary A 6 (A.mul u u) := by
    dsimp [u]
    rw [square_mul hA hp hq']
    exact mul_boundary hA (square_cycle hA hp) hq₂
  refine ⟨t + (r + (s + u)), homog_add hta (homog_add hr (homog_add hs hu)), ?_, ?_⟩
  · rw [map_add, ht, mul_add_left, map_add, map_add, map_add, dr, map_add, ds, du]
    calc
      _ = A.mul a b +
            ((A.mul (A.d p) b + (A.mul a (A.d q) + A.mul (A.d p) (A.d q))) +
             (A.mul (A.d p) b + (A.mul a (A.d q) + A.mul (A.d p) (A.d q)))) := by abel
      _ = A.mul a b := by rw [add_self_eq_zero, add_zero]
  · rw [square_add hA hta (homog_add hr (homog_add hs hu)),
        square_add hA hr (homog_add hs hu), square_add hA hs hu,
        ← add_assoc, add_self_eq_zero, zero_add]
    exact boundary_add br (boundary_add bs bu)

private theorem witness_iff (hA : GradedComm A) (hB : GradedComm B)
    (f : Mor A B) (hf : Quasi f) (hv : Vanishing B) :
    Witness A ↔ Witness B := by
  constructor
  · rintro ⟨a,b,t,ha,hb,ht,haa,hbb,hab,hn⟩
    refine ⟨f.map a, f.map b, f.map t, map_cycle f ha, map_cycle f hb,
      f.map_deg 3 t ht, ?_, ?_, ?_, ?_⟩
    · rw [← f.map_mul]
      exact map_boundary f haa
    · rw [← f.map_mul]
      exact map_boundary f hbb
    · rw [← f.map_d, hab, f.map_mul]
    · rw [← f.map_mul]
      exact fun h => hn (hf.2 6 _ (square_cycle hA ht) h)
  · rintro ⟨a,b,t,ha,hb,ht,haa,hbb,hab,hn⟩
    obtain ⟨a',ha',⟨p,hp,ep⟩⟩ := hf.1 2 a ha
    obtain ⟨b',hb',⟨q,hq,eq⟩⟩ := hf.1 2 b hb
    have ea : a = f.map a' + B.d p := by rw [ep]; abel
    have eb : b = f.map b' + B.d q := by rw [eq]; abel
    have dp : Cycle B 2 (B.d p) := ⟨B.d_deg 1 p hp, B.d_sq p⟩
    have dq : Cycle B 2 (B.d q) := ⟨B.d_deg 1 q hq, B.d_sq q⟩
    have dp₂ : Boundary B 4 (B.mul (B.d p) (B.d p)) :=
      mul_boundary hB (j := 2) dp ⟨p,hp,rfl⟩
    have dq₂ : Boundary B 4 (B.mul (B.d q) (B.d q)) :=
      mul_boundary hB (j := 2) dq ⟨q,hq,rfl⟩
    have add_cancel (x y : B.V) : x+y+y=x := by
      rw [add_assoc, add_self_eq_zero, add_zero]
    have ma₂ : Boundary B 4 (B.mul (f.map a') (f.map a')) := by
      rw [ea, square_add hB (f.map_deg 2 a' ha'.1) dp.1] at haa
      simpa only [add_cancel] using boundary_add haa dp₂
    have mb₂ : Boundary B 4 (B.mul (f.map b') (f.map b')) := by
      rw [eb, square_add hB (f.map_deg 2 b' hb'.1) dq.1] at hbb
      simpa only [add_cancel] using boundary_add hbb dq₂
    have a₂ : Boundary A 4 (A.mul a' a') :=
      hf.2 4 _ (square_cycle hA ha'.1) (by rw [f.map_mul]; exact ma₂)
    have b₂ : Boundary A 4 (A.mul b' b') :=
      hf.2 4 _ (square_cycle hA hb'.1) (by rw [f.map_mul]; exact mb₂)
    obtain ⟨v, hvdeg, dv, htv⟩ :=
      adjust hB (map_cycle f ha') (map_cycle f hb') hp hq ht
        (by rw [hab, ea, eb]) ma₂ mb₂
    have hab' : Boundary A 4 (A.mul a' b') := by
      refine hf.2 4 _ ⟨homog_mul ha'.1 hb'.1, ?_⟩ ?_
      · rw [diff_mul ha'.1, ha'.2, hb'.2, map_zero, LinearMap.zero_apply, map_zero, add_zero]
      · exact ⟨v, hvdeg, dv.trans (f.map_mul a' b').symm⟩
    obtain ⟨w, hw, dw⟩ := hab'
    refine ⟨a', b', w, ha', hb', hw, a₂, b₂, dw, fun h => hn ?_⟩
    have hz : Cycle B 3 (v + f.map w) := by
      refine ⟨homog_add hvdeg (f.map_deg _ _ hw), ?_⟩
      rw [map_add, dv, ← f.map_d, dw, f.map_mul, add_self_eq_zero]
    have hbz : Boundary B 6 (B.mul (v + f.map w) (v + f.map w)) :=
      mul_boundary hB hz (hv _ hz)
    rw [square_add hB hvdeg (f.map_deg _ _ hw)] at hbz
    have hbw := map_boundary f h
    rw [f.map_mul] at hbw
    have hbv : Boundary B 6 (B.mul v v) :=
      by simpa only [add_cancel] using boundary_add hbz hbw
    simpa only [add_cancel] using boundary_add htv hbv

private def Obstruction (A : DGA F) : Prop := Vanishing A ∧ Witness A

private theorem obstruction_iff (hA : GradedComm A) (hB : GradedComm B)
    (f : Mor A B) (hf : Quasi f) : Obstruction A ↔ Obstruction B := by
  unfold Obstruction
  have h := vanishing_iff f hf
  exact ⟨fun ⟨ha,hw⟩ => ⟨h.mp ha, (witness_iff hA hB f hf (h.mp ha)).mp hw⟩,
    fun ⟨hb,hw⟩ => ⟨h.mpr hb, (witness_iff hA hB f hf hb).mpr hw⟩⟩

private theorem comm_endpoint {A B : DGA F} (h : Zigzag GradedComm A B) :
    GradedComm B := by
  cases h with
  | refl h => exact h
  | forward _ h _ => exact h
  | backward _ h _ => exact h

private theorem zigzag_preserves {A B : DGA F} (h : Zigzag GradedComm A B) :
    Obstruction A ↔ Obstruction B := by
  induction h with
  | refl => exact Iff.rfl
  | forward h hc hf ih =>
    obtain ⟨f, hf⟩ := hf
    exact ih.trans (obstruction_iff (comm_endpoint h) hc f hf)
  | backward h hc hf ih =>
    obtain ⟨f, hf⟩ := hf
    exact ih.trans (obstruction_iff hc (comm_endpoint h) f hf).symm

end Invariant

section Models

/- Coordinates represent 1, x, y, t, xy, xt, z, xz, s, xs, u, xu.
The differential sends t to xy, s to u, and xs to xu.
In the middle algebra t y = u, t(xy) = (xt)y = xu, and t² = xs.
In the two commutative algebras these products are zero except that
one endpoint has t² = xz. -/
private abbrev Vec := Fin 12 → F

private def unitVec : Vec := ![1,0,0,0,0,0,0,0,0,0,0,0]

private def degrees : Fin 12 → ℤ := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 4
  | 7 => 6
  | 8 => 4
  | 9 => 6
  | 10 => 5
  | _ => 7

private def productTable {T : Type} [Add T] [SMul F T] (m b : F)
    (p : Fin 12 → Fin 12 → T) (k : Fin 12) : T :=
  match k.val with
  | 0 => p 0 0
  | 1 => p 0 1 + p 1 0
  | 2 => p 0 2 + p 2 0
  | 3 => p 0 3 + p 3 0
  | 4 => p 0 4 + p 4 0 + (p 1 2 + p 2 1)
  | 5 => p 0 5 + p 5 0 + (p 1 3 + p 3 1)
  | 6 => p 0 6 + p 6 0
  | 7 => p 0 7 + p 7 0 + (p 1 6 + p 6 1) + b • (p 3 3)
  | 8 => p 0 8 + p 8 0
  | 9 => p 0 9 + p 9 0 + (p 1 8 + p 8 1) + m • (p 3 3)
  | 10 => p 0 10 + p 10 0 + m • (p 3 2)
  | _ => p 0 11 + p 11 0 + (p 1 10 + p 10 1) + m • (p 5 2 + p 3 4)

private def rawMul (m b : F) (v w : Vec) : Vec :=
  productTable m b (fun i j => v i * w j)

private def coordinateProduct (i j : Fin 12) : Vec →ₗ[F] Vec →ₗ[F] F :=
  (LinearMap.mul F F).compl₁₂ (LinearMap.proj i) (LinearMap.proj j)

private def combineCoordinates (p : Fin 12 → Vec →ₗ[F] Vec →ₗ[F] F) :
    Vec →ₗ[F] Vec →ₗ[F] Vec where
  toFun v := LinearMap.pi (fun k => p k v)
  map_add' := by
    intro v v'
    apply LinearMap.ext
    intro w
    funext k
    simp [LinearMap.pi_apply]
  map_smul' := by
    intro a v
    apply LinearMap.ext
    intro w
    funext k
    simp [LinearMap.pi_apply]

private def productMap (m b : F) : Vec →ₗ[F] Vec →ₗ[F] Vec :=
  combineCoordinates (productTable m b coordinateProduct)

@[simp] private theorem product_apply (m b : F) (v w : Vec) :
    productMap m b v w = rawMul m b v w := by
  funext k
  fin_cases k <;> rfl

private def mask (i j : ℤ) (x : F) : F := if i = j then x else 0

private def projection (i : ℤ) : Vec →ₗ[F] Vec where
  toFun v k := mask i (degrees k) (v k)
  map_add' v w := by
    funext k
    by_cases h : i = degrees k <;> simp [mask, h]
  map_smul' c v := by
    funext k
    by_cases h : i = degrees k <;> simp [mask, h]

@[simp] private theorem projection_apply (i : ℤ) (v : Vec) (k : Fin 12) :
    projection i v k = mask i (degrees k) (v k) := rfl

private def rawDiff (v : Vec) : Vec := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => v 3
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => v 8
  | _ => v 9

private def differential : Vec →ₗ[F] Vec where
  toFun := rawDiff
  map_add' := by
    intro v w
    funext k
    fin_cases k <;> simp [rawDiff, Pi.add_apply]
  map_smul' := by
    intro a v
    funext k
    fin_cases k <;> simp [rawDiff, Pi.smul_apply]

@[simp] private theorem diff_apply (v : Vec) : differential v = rawDiff v := rfl

private theorem scalar_cancel (x : F) : x + x = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  simpa only [add_mul, one_mul, zero_mul] using congrArg (fun a : F => a*x) h

set_option maxHeartbeats 400000 in
private theorem model_assoc (m b : F) (v w z : Vec) :
    productMap m b (productMap m b v w) z = productMap m b v (productMap m b w z) := by
  funext k
  fin_cases k <;>
    simp only [product_apply, rawMul, productTable, smul_eq_mul, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod] <;> ring

set_option maxHeartbeats 400000 in
private theorem model_leibniz (m b : F) (v w : Vec) :
    differential (productMap m b v w) =
      productMap m b (differential v) w + productMap m b v (differential w) := by
  funext k
  fin_cases k <;>
    simp only [product_apply, diff_apply, rawMul, productTable, smul_eq_mul, rawDiff,
      Pi.add_apply, Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;> ring

private theorem mask_add (i j : ℤ) (a b : F) :
    mask i j (a+b) = mask i j a + mask i j b := by
  by_cases h : i = j <;> simp [mask, h]

private theorem mask_smul (i j : ℤ) (c a : F) :
    mask i j (c*a) = c * mask i j a := by
  by_cases h : i = j <;> simp [mask, h]

private theorem mask_product (i j a b c : ℤ) (x y : F) (h : a+b=c) :
    mask (i+j) c (mask i a x * mask j b y) = mask i a x * mask j b y := by
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [mask, ha, hb, h]

set_option maxHeartbeats 400000 in
private theorem model_mul_deg (m b : F) (i j : ℤ) (v w : Vec)
    (hv : projection i v = v) (hw : projection j w = w) :
    projection (i+j) (productMap m b v w) = productMap m b v w := by
  suffices h : projection (i+j) (productMap m b (projection i v) (projection j w)) =
      productMap m b (projection i v) (projection j w) by simpa only [hv, hw] using h
  funext k
  fin_cases k <;> simp only [projection_apply, product_apply, rawMul, productTable, smul_eq_mul,
    degrees, Fin.coe_ofNat_eq_mod, Nat.reduceMod, mask_add, mask_smul _ _ m, mask_smul _ _ b,
    (fun x y => mask_product i j 0 0 0 x y (by decide)),
    (fun x y => mask_product i j 0 2 2 x y (by decide)),
    (fun x y => mask_product i j 0 3 3 x y (by decide)),
    (fun x y => mask_product i j 0 4 4 x y (by decide)),
    (fun x y => mask_product i j 0 5 5 x y (by decide)),
    (fun x y => mask_product i j 0 6 6 x y (by decide)),
    (fun x y => mask_product i j 0 7 7 x y (by decide)),
    (fun x y => mask_product i j 2 0 2 x y (by decide)),
    (fun x y => mask_product i j 3 0 3 x y (by decide)),
    (fun x y => mask_product i j 4 0 4 x y (by decide)),
    (fun x y => mask_product i j 5 0 5 x y (by decide)),
    (fun x y => mask_product i j 6 0 6 x y (by decide)),
    (fun x y => mask_product i j 7 0 7 x y (by decide)),
    (fun x y => mask_product i j 2 2 4 x y (by decide)),
    (fun x y => mask_product i j 2 3 5 x y (by decide)),
    (fun x y => mask_product i j 3 2 5 x y (by decide)),
    (fun x y => mask_product i j 2 4 6 x y (by decide)),
    (fun x y => mask_product i j 4 2 6 x y (by decide)),
    (fun x y => mask_product i j 3 3 6 x y (by decide)),
    (fun x y => mask_product i j 2 5 7 x y (by decide)),
    (fun x y => mask_product i j 5 2 7 x y (by decide)),
    (fun x y => mask_product i j 3 4 7 x y (by decide))]

private theorem model_diff_deg (i : ℤ) (v : Vec) (hv : projection i v = v) :
    projection (i+1) (differential v) = differential v := by
  suffices h : projection (i+1) (differential (projection i v)) =
      differential (projection i v) by simpa only [hv] using h
  funext k
  fin_cases k <;> simp [rawDiff, degrees, mask] <;>
    (intro hn he; exfalso; omega)

set_option maxHeartbeats 400000 in
private abbrev model (m b : F) : DGA F where
  V := Vec
  one := unitVec
  mul := productMap m b
  one_mul v := by
    funext k
    fin_cases k <;> simp [rawMul, productTable, smul_eq_mul, unitVec, Matrix.cons_val]
  mul_one v := by
    funext k
    fin_cases k <;> simp [rawMul, productTable, smul_eq_mul, unitVec, Matrix.cons_val]
  assoc := model_assoc m b
  proj := projection
  proj_proj i j v := by
    funext k
    by_cases he : i = j
    · subst i
      by_cases h : j = degrees k <;> simp [mask, h]
    · by_cases h : j = degrees k
      · have hn : i ≠ degrees k := fun he' => he (he'.trans h.symm)
        simp [mask, h, hn]
      · simp [mask, h, he]
  decompose v := by
    refine ⟨{0,2,3,4,5,6,7}, ?_⟩
    funext k
    rw [Finset.sum_apply]
    fin_cases k <;> norm_num [degrees, mask, Matrix.cons_val, Finset.sum_insert]
  one_deg := by
    funext k
    fin_cases k <;> norm_num [degrees, unitVec, mask, Matrix.cons_val]
  mul_deg := model_mul_deg m b
  d := differential
  d_deg := model_diff_deg
  d_sq v := by
    funext k
    fin_cases k <;> simp [rawDiff]
  leibniz i v w _ := by
    have hneg (x : Vec) : -x = x := by
      funext k
      exact neg_eq_of_add_eq_zero_right (scalar_cancel (x k))
    simpa [sign, hneg] using model_leibniz m b v w

private theorem endpoint_comm (b : F) : GradedComm (model 0 b) := by
  intro i j v w hv hw
  rw [sign_eq_self]
  change productMap 0 b v w = productMap 0 b w v
  funext k
  fin_cases k <;> simp [rawMul, productTable, smul_eq_mul] <;> ring

/-- The two maps kill the extra coordinates, with s sent to either zero or z. -/
private def rawCollapse (b : F) (v : Vec) : Vec := fun k =>
  match k.val with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => v 4
  | 5 => v 5
  | 6 => v 6+b*v 8
  | 7 => v 7+b*v 9
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | _ => 0

private def collapse (b : F) : Vec →ₗ[F] Vec where
  toFun := rawCollapse b
  map_add' := by
    intro v w
    funext k
    fin_cases k <;> simp [rawCollapse, Pi.add_apply] <;> ring
  map_smul' := by
    intro a v
    funext k
    fin_cases k <;> simp [rawCollapse, Pi.smul_apply, smul_eq_mul] <;> ring

@[simp] private theorem collapse_apply (b : F) (v : Vec) :
    collapse b v = rawCollapse b v := rfl

private theorem collapse_proj (b : F) (i : ℤ) (v : Vec) :
    projection i (collapse b v) = collapse b (projection i v) := by
  funext k
  fin_cases k <;> simp [rawCollapse, degrees, mask] <;> split_ifs <;> simp

private theorem collapse_diff (b : F) (v : Vec) :
    collapse b (differential v) = differential (collapse b v) := by
  funext k
  fin_cases k <;> simp [rawCollapse, rawDiff]

set_option maxHeartbeats 400000 in
private def modelMap (b : F) : Mor (model 1 0) (model 0 b) where
  map := collapse b
  map_one := by
    change collapse b unitVec = unitVec
    funext k
    fin_cases k <;> simp [rawCollapse, unitVec, Matrix.cons_val]
  map_mul v w := by
    change collapse b (productMap 1 0 v w) = productMap 0 b (collapse b v) (collapse b w)
    funext k
    fin_cases k <;> simp [rawCollapse, rawMul, productTable, smul_eq_mul] <;> ring
  map_deg i v hv := by
    change projection i v = v at hv
    change projection i (collapse b v) = collapse b v
    rw [collapse_proj, hv]
  map_d := collapse_diff b

private def contract (v : Vec) : Vec := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => v 10
  | 9 => v 11
  | 10 => 0
  | _ => 0

private theorem contract_deg (i : ℤ) (v : Vec) (hv : projection i v = v) :
    projection (i-1) (contract v) = contract v := by
  suffices h : projection (i-1) (contract (projection i v)) =
      contract (projection i v) by simpa only [hv] using h
  funext k
  fin_cases k <;> simp [contract, degrees, mask] <;>
    (intro hn he; exfalso; omega)

private theorem cycle_coords (v : Vec) (hv : differential v = 0) :
    v 3 = 0 ∧ v 8 = 0 ∧ v 9 = 0 :=
  ⟨congrFun hv 4, congrFun hv 10, congrFun hv 11⟩

private theorem diff_contract (b : F) (v : Vec) (hv : differential v = 0) :
    differential (contract v) = v - collapse b v := by
  obtain ⟨h3,h8,h9⟩ := cycle_coords v hv
  funext k
  fin_cases k <;> simp [rawDiff, contract, rawCollapse, h3, h8, h9, Pi.sub_apply]

private theorem collapse_comp (b : F) (v : Vec) :
    collapse b (collapse 0 v) = collapse 0 v := by
  funext k
  fin_cases k <;> simp [rawCollapse]

private theorem collapse_retract (b : F) (v : Vec) :
    collapse 0 (collapse b v) = collapse b v := by
  funext k
  fin_cases k <;> simp [rawCollapse]

private theorem model_quasi (b : F) : Quasi (modelMap b) := by
  constructor
  · intro i v hv
    obtain ⟨hg,hd⟩ := hv
    change projection i v = v at hg
    change differential v = 0 at hd
    refine ⟨collapse 0 v, ⟨?_, ?_⟩, contract v, ?_, ?_⟩
    · change projection i (collapse 0 v) = collapse 0 v
      rw [collapse_proj, hg]
    · change differential (collapse 0 v) = 0
      rw [← collapse_diff, hd, map_zero]
    · exact contract_deg i v hg
    · change differential (contract v) = v - collapse b (collapse 0 v)
      rw [collapse_comp]
      exact diff_contract 0 v hd
  · intro i v hv hb
    obtain ⟨u, hg, hd⟩ := hb
    obtain ⟨hvg,hvd⟩ := hv
    change projection i v = v at hvg
    change differential v = 0 at hvd
    change projection (i-1) u = u at hg
    change differential u = collapse b v at hd
    refine ⟨contract v + collapse 0 u, ?_, ?_⟩
    · change projection (i-1) (contract v + collapse 0 u) = _
      rw [map_add, contract_deg i v hvg, collapse_proj, hg]
    · change differential (contract v + collapse 0 u) = v
      rw [map_add, diff_contract b v hvd, ← collapse_diff, hd, collapse_retract, sub_add_cancel]

private def vecX : Vec := ![0,1,0,0,0,0,0,0,0,0,0,0]
private def vecY : Vec := ![0,0,1,0,0,0,0,0,0,0,0,0]
private def vecT : Vec := ![0,0,0,1,0,0,0,0,0,0,0,0]

private theorem endpoint_vanishing (b : F) : Vanishing (model 0 b) := by
  intro v hv
  obtain ⟨hg,hd⟩ := hv
  change projection 3 v = v at hg
  change differential v = 0 at hd
  have h3 := (cycle_coords v hd).1
  have hzero : v = 0 := by
    rw [← hg]
    funext k
    change projection 3 v k = (0 : F)
    fin_cases k <;> norm_num [degrees, mask] <;> exact h3
  subst v
  refine ⟨0, ?_, ?_⟩
  · exact map_zero (projection (3-1))
  · exact map_zero differential

private theorem endpoint_no_witness : ¬ Witness (model 0 0) := by
  rintro ⟨a,b,t,ha,hb,ht,haa,hbb,hd,hn⟩
  change projection 3 t = t at ht
  apply hn
  refine ⟨0, map_zero (projection (6-1)), ?_⟩
  change differential 0 = productMap 0 0 t t
  rw [map_zero, ← ht]
  funext k
  fin_cases k <;> simp [rawMul, productTable, smul_eq_mul, degrees, mask]

private theorem endpoint_witness : Witness (model 0 1) := by
  refine ⟨vecX,vecY,vecT,⟨?_, ?_⟩,⟨?_, ?_⟩,?_,
    ⟨0, map_zero (projection (4-1)), ?_⟩,⟨0, map_zero (projection (4-1)), ?_⟩,?_,?_⟩
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · rintro ⟨u,hu,e⟩
    change differential u = productMap 0 1 vecT vecT at e
    have h : (0 : F) = 1 := congrFun e 7
    exact zero_ne_one h

end Models

end OMA.P_mo_311911

open OMA.S_mo_311911 OMA.P_mo_311911 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311911.main) := by
  intro h
  have hf : Zigzag (fun _ => True) (model 0 0) (model 0 1) := by
    refine Zigzag.forward (B := model 1 0) (.backward (.refl trivial) trivial ?_) trivial ?_
    · exact ⟨modelMap 0, model_quasi 0⟩
    · exact ⟨modelMap 1, model_quasi 1⟩
  have hc := h F _ _ (endpoint_comm 0) (endpoint_comm 1) hf
  have ho := (zigzag_preserves hc).mpr ⟨endpoint_vanishing 1, endpoint_witness⟩
  exact endpoint_no_witness ho.2

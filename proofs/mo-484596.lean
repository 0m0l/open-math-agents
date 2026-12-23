import OMAStatements.S_mo_484596
import Mathlib

open scoped BigOperators

namespace OMA.Mo484596

private def sz (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  Nat.rec 0 (fun k a => a + f k) n

private def sn (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k a => a + f k) n

@[simp] private theorem sz_range (n : ℕ) (f : ℕ → ℤ) :
    sz n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sz]
  | succ n ih => exact (congrArg (· + f n) ih).trans (Finset.sum_range_succ f n).symm

@[simp] private theorem sn_range (n : ℕ) (f : ℕ → ℕ) :
    sn n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sn]
  | succ n ih => exact (congrArg (· + f n) ih).trans (Finset.sum_range_succ f n).symm

private theorem sz_succ (n : ℕ) (f : ℕ → ℤ) : sz (n + 1) f = sz n f + f n := rfl

private def lap (n : ℕ) (adj : ℕ → ℕ → ℕ) (f : ℕ → ℤ) (v : ℕ) : ℤ :=
  sz n (fun u => (adj v u : ℤ) * (f v - f u))

private def walk (n : ℕ) (adj : ℕ → ℕ → ℕ) (u : ℕ) (w : List ℕ) (v : ℕ) : Prop :=
  List.rec (fun a => a < n ∧ a = v)
    (fun x _ ih a => a < n ∧ 0 < adj a x ∧ ih x) w u

private def kn (u v : ℕ) := if u = v then 0 else 1

private def cn (n u v : ℕ) :=
  if (u + 1) % n = v ∨ (v + 1) % n = u then 1 else 0

private theorem graph (n : ℕ) (adj : ℕ → ℕ → ℕ)
    (sym : ∀ u v, u < n → v < n → adj u v = adj v u) :
    (∀ f, sz n (lap n adj f) = 0) ∧
    (∀ f g, sz n (fun v => f v * lap n adj g v) =
      sz n (fun v => g v * lap n adj f v)) ∧
    (∀ f, 2 * sz n (fun v => f v * lap n adj f v) =
      sz n (fun u => sz n (fun v => (adj u v : ℤ) * (f u - f v) * (f u - f v))) ∧
      0 ≤ sz n (fun v => f v * lap n adj f v)) ∧
    ((∀ u v, u < n → v < n → ∃ w, walk n adj u w v) →
      ∀ f, (∀ v, v < n → lap n adj f v = 0) →
      ∀ u v, u < n → v < n → f u = f v) := by
  let R := Finset.range n
  let S (F : ℕ → ℕ → ℤ) := ∑ u ∈ R, ∑ v ∈ R, F u v
  have congrS {F G : ℕ → ℕ → ℤ} (h : ∀ u v, u < n → v < n → F u v = G u v) :
      S F = S G := by
    exact Finset.sum_congr rfl fun u hu =>
      Finset.sum_congr rfl fun v hv => h u v (Finset.mem_range.mp hu) (Finset.mem_range.mp hv)
  have flip (F : ℕ → ℕ → ℤ) : S (fun u v => F v u) = S F := Finset.sum_comm
  have addS (F G : ℕ → ℕ → ℤ) :
      S (fun u v => F u v + G u v) = S F + S G := by
    simp only [S, Finset.sum_add_distrib]
  let L (f : ℕ → ℤ) (u v : ℕ) := (adj u v : ℤ) * (f u - f v)
  have lflip (f : ℕ → ℤ) (u v : ℕ) (hu : u < n) (hv : v < n) :
      L f v u = - L f u v := by
    dsimp [L]
    rw [sym v u hv hu]
    ring
  have deg (f : ℕ → ℤ) : sz n (lap n adj f) = 0 := by
    change sz n (fun u => sz n (L f u)) = 0
    simp only [sz_range]
    change S (L f) = 0
    have hh := (flip (L f)).symm.trans (congrS (lflip f))
    simp only [S, Finset.sum_neg_distrib] at hh
    change S (L f) = - S (L f) at hh
    omega
  have expand (f g : ℕ → ℤ) :
      sz n (fun u => f u * lap n adj g u) = S (fun u v => f u * L g u v) := by
    simp only [lap, sz_range, Finset.mul_sum]
    rfl
  have cross (f g : ℕ → ℤ) :
      sz n (fun u => f u * lap n adj g u) + sz n (fun u => f u * lap n adj g u) =
      S (fun u v => (adj u v : ℤ) * (f u - f v) * (g u - g v)) := by
    rw [expand]
    conv_lhs =>
      arg 2
      rw [← flip (fun u v => f u * L g u v)]
    rw [← addS]
    apply congrS
    intro u v hu hv
    rw [lflip g u v hu hv]
    dsimp [L]
    ring
  have energy (f : ℕ → ℤ) :
      2 * sz n (fun v => f v * lap n adj f v) =
        sz n (fun u => sz n (fun v => (adj u v : ℤ) * (f u - f v) * (f u - f v))) := by
    simpa only [two_mul, sz_range] using cross f f
  have nonneg (f : ℕ → ℤ) (u v : ℕ) :
      0 ≤ (adj u v : ℤ) * (f u - f v) * (f u - f v) := by
    rw [mul_assoc, ← sq]
    positivity
  refine ⟨deg, ?_, ?_, ?_⟩
  · intro f g
    have h := cross f g
    have h' := cross g f
    have eqR : S (fun u v => (adj u v : ℤ) * (f u - f v) * (g u - g v)) =
        S (fun u v => (adj u v : ℤ) * (g u - g v) * (f u - f v)) := by
      apply congrS
      intros
      ring
    omega
  · intro f
    have h : 0 ≤ S (fun u v => (adj u v : ℤ) * (f u - f v) * (f u - f v)) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => nonneg f u v
    have e : 2 * sz n (fun v => f v * lap n adj f v) =
      S (fun u v => (adj u v : ℤ) * (f u - f v) * (f u - f v)) := by
      simpa only [S, R, sz_range] using energy f
    exact ⟨energy f, by omega⟩
  · intro connected f hf
    have e := energy f
    have hzero : (∑ u ∈ R, ∑ v ∈ R, (adj u v : ℤ) * (f u - f v) * (f u - f v)) = 0 := by
      have h : sz n (fun v => f v * lap n adj f v) = 0 := by
        rw [sz_range]
        apply Finset.sum_eq_zero
        intro v hv
        rw [hf v (Finset.mem_range.mp hv), mul_zero]
      rw [h, mul_zero, sz_range] at e
      simpa only [sz_range] using e.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => Finset.sum_nonneg fun v _ => nonneg f u v)] at hzero
    have edge (u v : ℕ) (hu : u < n) (hv : v < n) (ha : 0 < adj u v) : f u = f v := by
      have hh := hzero u (Finset.mem_range.mpr hu)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => nonneg f u v)] at hh
      have hh' := hh v (Finset.mem_range.mpr hv)
      have hp : (adj u v : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
      rw [mul_assoc] at hh'
      have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hp)).elim id id
      omega
    intro u v hu hv
    obtain ⟨w, hw⟩ := connected u v hu hv
    have follow : ∀ (w : List ℕ) (a : ℕ), walk n adj a w v → a < n ∧ f a = f v := by
      intro w
      induction w with
      | nil =>
        intro a h
        change a < n ∧ a = v at h
        exact ⟨h.1, congrArg f h.2⟩
      | cons x w ih =>
        intro a h
        change a < n ∧ 0 < adj a x ∧ walk n adj x w v at h
        obtain ⟨hx, he⟩ := ih x h.2.2
        exact ⟨h.1, (edge a x h.1 hx h.2.1).trans he⟩
    exact (follow w u hw).2

private theorem complete (n : ℕ) (_ : 2 ≤ n) (D : ℕ → ℤ) (hD : sz n D = 0) :
    ∃ f, ∀ v, v < n → lap n kn f v = (n : ℤ) * D v := by
  refine ⟨D, fun v _ => ?_⟩
  rw [sz_range] at hD
  rw [lap, sz_range]
  calc
    _ = ∑ u ∈ Finset.range n, (D v - D u) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : v = u <;> simp [kn, h]
    _ = _ := by
      rw [Finset.sum_sub_distrib, hD, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private def prev (n v : ℕ) := if v = 0 then n - 1 else v - 1

private theorem cnLap (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℤ) (v : ℕ) (hv : v < n) :
    lap n (cn n) f v = (f v - f (prev n v)) - (f ((v + 1) % n) - f v) := by
  let a := (v + 1) % n
  let b := prev n v
  have ha : a < n := Nat.mod_lt _ (by omega)
  have hnext (u : ℕ) (hu : u < n) :
      (u + 1) % n = if u + 1 = n then 0 else u + 1 := by
    split
    · rename_i h
      rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    dsimp [a, b, prev]
    rw [hnext v hv]
    split <;> split <;> omega
  have hb : b < n := by
    dsimp [b, prev]
    split <;> omega
  have he (u : ℕ) (hu : u < n) : (u + 1) % n = v ↔ u = b := by
    dsimp [b, prev]
    rw [hnext u hu]
    split <;> split <;> omega
  rw [lap, sz_range]
  calc
    _ = ∑ u ∈ Finset.range n,
        ((if u = a then f v - f a else 0) + (if u = b then f v - f b else 0)) := by
      apply Finset.sum_congr rfl
      intro u hu
      unfold cn
      simp only [he u (Finset.mem_range.mp hu)]
      change (↑(if a = u ∨ u = b then (1 : ℕ) else 0) : ℤ) * (f v - f u) = _
      by_cases h₁ : u = a
      · subst u
        simp [hab]
      · by_cases h₂ : u = b
        · subst u
          simp [h₁]
        · simp [h₁, Ne.symm h₁, h₂]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_range, ha, hb, if_true]
      dsimp [a, b]
      ring

private theorem prefixSum (D : ℕ → ℤ) (n : ℕ) :
    sz n (fun j => sz (j + 1) D) =
      (n : ℤ) * sz n D - sz n (fun i => (i : ℤ) * D i) := by
  induction n with
  | zero => simp [sz]
  | succ n ih =>
    rw [sz_succ, ih, sz_succ n D, sz_succ n (fun i => (i : ℤ) * D i)]
    push_cast
    ring

private theorem slopeSum (D : ℕ → ℤ) (n : ℕ) (t : ℤ) (hD : sz n D = 0) :
    sz n (fun j => t - sz (j + 1) D) = (n : ℤ) * t + sz n (fun i => (i : ℤ) * D i) := by
  conv_lhs =>
    rw [sz_range, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← sz_range, prefixSum, hD]
  ring

private theorem cycle (n : ℕ) (hn : 3 ≤ n) :
    (∀ f, sz n (fun i => (i : ℤ) * lap n (cn n) f i) % (n : ℤ) = 0) ∧
    (∀ D, sz n D = 0 → sz n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0 →
      ∃ f, ∀ v, v < n → lap n (cn n) f v = D v) ∧
    (∀ r : ℕ, r < n → ∃ D, sz n D = 0 ∧
      sz n (fun i => (i : ℤ) * D i) % (n : ℤ) = (r : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    let D := lap n (cn n) f
    change sz n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0
    have hs : ∀ u v, u < n → v < n → cn n u v = cn n v u := by
      intros
      simp only [cn, or_comm]
    have hD : sz n D = 0 := (graph n (cn n) hs).1 f
    let F (i : ℕ) := f (i % n)
    let t := f 0 - f (n - 1)
    have hF (i : ℕ) (hi : i < n) : F i = f i := by
      simp only [F, Nat.mod_eq_of_lt hi]
    have hStep : ∀ i, i < n → F (i + 1) - F i = t - sz (i + 1) D := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h := cnLap n hn f 0 hi
        change D 0 = _ at h
        rw [sz_succ, show sz 0 D = 0 by rfl, zero_add, hF 0 hi]
        simp only [prev, if_true] at h
        dsimp only [t, F]
        change D 0 = (f 0 - f (n - 1)) - (f (1 % n) - f 0) at h
        omega
      | succ i ih =>
        intro hi
        have h := cnLap n hn f (i + 1) hi
        change D (i + 1) = _ at h
        have h' := ih (by omega)
        rw [hF i (by omega), hF (i + 1) hi] at h'
        rw [hF (i + 1) hi, sz_succ]
        simp only [prev, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false,
          Nat.add_sub_cancel] at h
        change f ((i + 1 + 1) % n) - f (i + 1) = _
        omega
    have hTel (m : ℕ) : sz m (fun i => F (i + 1) - F i) = F m - F 0 := by
      induction m with
      | zero => simp [sz]
      | succ m ih => rw [sz_succ, ih]; ring
    have hsum : sz n (fun i => t - sz (i + 1) D) = 0 := by
      calc
        _ = sz n (fun i => F (i + 1) - F i) := by
          rw [sz_range, sz_range]
          exact Finset.sum_congr rfl fun i hi => (hStep i (Finset.mem_range.mp hi)).symm
        _ = 0 := by rw [hTel]; simp [F]
    rw [slopeSum D n t hD] at hsum
    have hm : sz n (fun i => (i : ℤ) * D i) = (n : ℤ) * (-t) := by linarith
    rw [hm, Int.mul_emod_right]
  · intro D hD hm
    let M := sz n (fun i => (i : ℤ) * D i)
    let t := -(M / (n : ℤ))
    let f i := sz i (fun j => t - sz (j + 1) D)
    have hd := Int.emod_add_mul_ediv M (n : ℤ)
    change M % (n : ℤ) = 0 at hm
    have hfn : f n = 0 := by
      dsimp only [f]
      rw [slopeSum D n t hD]
      change (n : ℤ) * (-(M / (n : ℤ))) + M = 0
      rw [hm, zero_add] at hd
      rw [mul_neg, hd, neg_add_cancel]
    have hstep (i : ℕ) : f (i + 1) = f i + (t - sz (i + 1) D) := rfl
    refine ⟨f, fun v hv => ?_⟩
    have hprev : f v - f (prev n v) = t - sz v D := by
      cases v with
      | zero =>
        have he : n - 1 + 1 = n := by omega
        have hs := hstep (n - 1)
        rw [he, hfn, hD] at hs
        change 0 - f (n - 1) = t - 0
        omega
      | succ v =>
        simpa [prev] using (show f (v + 1) - f v = t - sz (v + 1) D by rw [hstep]; ring)
    have hnext : f ((v + 1) % n) = f (v + 1) := by
      by_cases he : v + 1 = n
      · rw [he, Nat.mod_self, hfn]
        rfl
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [cnLap n hn f v hv, hprev, hnext, hstep v, sz_succ v D]
    ring
  · intro r hr
    let D (i : ℕ) : ℤ := if i = 0 then -(r : ℤ) else if i = 1 then (r : ℤ) else 0
    have hsum (F : ℕ → ℤ) : sz n (fun i => F i * D i) =
        F 0 * (-(r : ℤ)) + F 1 * (r : ℤ) := by
      rw [sz_range]
      simp only [D, mul_ite, mul_zero]
      rw [show (∑ i ∈ Finset.range n, if i = 0 then F i * -(r : ℤ) else
          if i = 1 then F i * (r : ℤ) else 0) =
          ∑ i ∈ Finset.range n, ((if i = 0 then F i * -(r : ℤ) else 0) +
            (if i = 1 then F i * (r : ℤ) else 0)) by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = 0 <;> simp [hi]]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [show 0 < n by omega, show 1 < n by omega]
    refine ⟨D, ?_, ?_⟩
    · simpa using hsum (fun _ => 1)
    · rw [hsum]
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)

private def gauge {H : Type} (mul : H → H → H) (inv : H → H)
    (g : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ) :=
  mul (g u) (mul (A u v) (inv (g v)))

private def treeGauge {H : Type} (one : H) (mul : H → H → H) (inv : H → H)
    (n r : ℕ) (p d : ℕ → ℕ)
    (tree : ∀ v, v < n → v ≠ r → p v < n ∧ d (p v) < d v)
    (A : ℕ → ℕ → H) (v : ℕ) : H :=
  if _h : v < n ∧ v ≠ r then
    mul (treeGauge one mul inv n r p d tree A (p v)) (inv (A v (p v)))
  else one
termination_by d v
decreasing_by exact (tree v _h.1 _h.2).2

private theorem bundles (H : Type) (one : H) (mul : H → H → H) (inv : H → H)
    (ha : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hl : ∀ x, mul one x = x) (hr : ∀ x, mul x one = x)
    (hi : ∀ x, mul (inv x) x = one) (hj : ∀ x, mul x (inv x) = one) :
    (∀ A u v, gauge mul inv (fun _ => one) A u v = A u v) ∧
    (∀ g₁ g₂ A u v, gauge mul inv (fun w => mul (g₁ w) (g₂ w)) A u v =
      gauge mul inv g₁ (gauge mul inv g₂ A) u v) ∧
    (∀ (n : ℕ) g A, (∀ u v, u < n → v < n → A v u = inv (A u v)) →
      ∀ u v, u < n → v < n → gauge mul inv g A v u = inv (gauge mul inv g A u v)) ∧
    (∀ (n r : ℕ) (p d : ℕ → ℕ),
      (∀ v, v < n → v ≠ r → p v < n ∧ d (p v) < d v) →
      (∀ A, ∃ g, g r = one ∧
        (∀ v, v < n → v ≠ r → gauge mul inv g A v (p v) = one) ∧
        (∀ g', g' r = one → (∀ v, v < n → v ≠ r → gauge mul inv g' A v (p v) = one) →
          ∀ v, v < n → g' v = g v)) ∧
      (∀ (A₁ A₂ : ℕ → ℕ → H), (∀ v, v < n → v ≠ r → A₁ v (p v) = one) →
        (∀ v, v < n → v ≠ r → A₂ v (p v) = one) →
        ((∃ g, ∀ u v, u < n → v < n → gauge mul inv g A₁ u v = A₂ u v) ↔
          (∃ h, ∀ u v, u < n → v < n → A₂ u v = mul h (mul (A₁ u v) (inv h))))) ∧
      ((∀ x y, mul x y = mul y x) →
        ∀ (A₁ A₂ : ℕ → ℕ → H), (∀ v, v < n → v ≠ r → A₁ v (p v) = one) →
          (∀ v, v < n → v ≠ r → A₂ v (p v) = one) →
          ((∃ g, ∀ u v, u < n → v < n → gauge mul inv g A₁ u v = A₂ u v) ↔
            (∀ u v, u < n → v < n → A₁ u v = A₂ u v)))) := by
  have invUnique (x y : H) (h : mul x y = one) : inv x = y := by
    calc
      inv x = mul (inv x) (mul x y) := by rw [h, hr]
      _ = y := by rw [← ha, hi, hl]
  have invOne : inv one = one := invUnique one one (hl _)
  have invInv (x : H) : inv (inv x) = x := invUnique _ _ (hi x)
  have cancelL (x y : H) : mul (inv x) (mul x y) = y := by rw [← ha, hi, hl]
  have cancelR (x y : H) : mul x (mul (inv x) y) = y := by rw [← ha, hj, hl]
  have invMul (x y : H) : inv (mul x y) = mul (inv y) (inv x) := by
    apply invUnique
    simp only [ha, cancelR, hj]
  have edgeEq (x a y : H) : mul x (mul a (inv y)) = one ↔ x = mul y (inv a) := by
    constructor
    · intro h
      have hh := congrArg (fun z => mul z (mul y (inv a))) h
      simpa only [ha, cancelL, hj, hr, hl] using hh
    · rintro rfl
      simp only [ha, cancelL, hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A u v
    simp only [gauge, invOne, hr, hl]
  · intro g₁ g₂ A u v
    simp only [gauge, invMul, ha]
  · intro n g A h u v hu hv
    simp only [gauge, invMul, invInv, h u v hu hv, ha]
  · intro n r p d tree
    have equivConj (A₁ A₂ : ℕ → ℕ → H)
        (h₁ : ∀ v, v < n → v ≠ r → A₁ v (p v) = one)
        (h₂ : ∀ v, v < n → v ≠ r → A₂ v (p v) = one) :
        (∃ g, ∀ u v, u < n → v < n → gauge mul inv g A₁ u v = A₂ u v) ↔
        (∃ h, ∀ u v, u < n → v < n → A₂ u v = mul h (mul (A₁ u v) (inv h))) := by
      constructor
      · rintro ⟨g, hg⟩
        have hgconst (v : ℕ) : v < n → g v = g r := by
          induction v using (measure d).wf.induction with
          | h v ih =>
            intro hv
            by_cases hvr : v = r
            · rw [hvr]
            · obtain ⟨hp, hd⟩ := tree v hv hvr
              have he := hg v (p v) hv hp
              rw [gauge, h₁ v hv hvr, h₂ v hv hvr, edgeEq, invOne, hr] at he
              exact he.trans (ih (p v) hd hp)
        refine ⟨g r, fun u v hu hv => ?_⟩
        simpa only [gauge, hgconst u hu, hgconst v hv] using (hg u v hu hv).symm
      · rintro ⟨h, hh⟩
        exact ⟨fun _ => h, fun u v hu hv => (hh u v hu hv).symm⟩
    refine ⟨?_, equivConj, ?_⟩
    · intro A
      let g := treeGauge one mul inv n r p d tree A
      have gr : g r = one := by
        dsimp only [g]
        rw [treeGauge]
        simp
      have step (v : ℕ) (hv : v < n) (hvr : v ≠ r) :
          g v = mul (g (p v)) (inv (A v (p v))) := by
        conv_lhs => dsimp only [g]; rw [treeGauge]
        rw [dif_pos ⟨hv, hvr⟩]
      refine ⟨g, gr, fun v hv hvr => (edgeEq _ _ _).mpr (step v hv hvr), ?_⟩
      intro g' gr' h v
      induction v using (measure d).wf.induction with
      | h v ih =>
        intro hv
        by_cases hvr : v = r
        · rw [hvr, gr, gr']
        · obtain ⟨hp, hd⟩ := tree v hv hvr
          rw [(edgeEq _ _ _).mp (h v hv hvr), step v hv hvr, ih (p v) hd hp]
    · intro hc A₁ A₂ h₁ h₂
      rw [equivConj A₁ A₂ h₁ h₂]
      constructor
      · rintro ⟨h, hh⟩ u v hu hv
        rw [hh u v hu hv, hc h (mul (A₁ u v) (inv h)), ha, hi, hr]
      · intro hh
        exact ⟨one, fun u v hu hv => by rw [hh u v hu hv, invOne, hr, hl]⟩

private abbrev Mat := ℚ × ℚ × ℚ × ℚ

private def mm (A B : Mat) : Mat :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def mo : Mat := (1, 0, 0, 1)
private def md (A : Mat) : ℚ := A.1 * A.2.2.2 - A.2.1 * A.2.2.1
private def mt (A : Mat) : ℚ := A.1 + A.2.2.2
private def hol (A : ℕ → ℕ → Mat) (u : ℕ) (w : List ℕ) : Mat :=
  List.rec (fun _ => mo) (fun v _ ih cur => mm (A cur v) (ih v)) w u

private theorem ma (A B C : Mat) : mm (mm A B) C = mm A (mm B C) := by
  simp only [mm, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem ml (A : Mat) : mm mo A = A := by simp [mm, mo]
private theorem mr (A : Mat) : mm A mo = A := by simp [mm, mo]
private theorem detMul (A B : Mat) : md (mm A B) = md A * md B := by simp [md, mm]; ring
private theorem traceComm (A B : Mat) : mt (mm A B) = mt (mm B A) := by simp [mt, mm]; ring

private def mg (A : ℕ → ℕ → Mat) (g gi : ℕ → Mat) (u v : ℕ) :=
  mm (g u) (mm (A u v) (gi v))

private theorem matrices (n : ℕ) (A : ℕ → ℕ → Mat) (g gi : ℕ → Mat)
    (hA : ∀ u v, u < n → v < n → mm (A u v) (A v u) = mo)
    (hg : ∀ v, v < n → mm (g v) (gi v) = mo ∧ mm (gi v) (g v) = mo) :
    (∀ u v, u < n → v < n →
      mm (mg A g gi u v) (mg A g gi v u) = mo ∧
      md (mg A g gi u v) = md (g u) * md (A u v) * md (gi v) ∧
      md (g v) * md (gi v) = 1) ∧
    (∀ u w, u < n → (∀ v, v ∈ w → v < n) →
      hol (mg A g gi) u (w ++ [u]) = mm (g u) (mm (hol A u (w ++ [u])) (gi u)) ∧
      mt (hol (mg A g gi) u (w ++ [u])) = mt (hol A u (w ++ [u]))) := by
  have cancel (v : ℕ) (hv : v < n) (B : Mat) : mm (gi v) (mm (g v) B) = B := by
    rw [← ma, (hg v hv).2, ml]
  constructor
  · intro u v hu hv
    refine ⟨?_, ?_, ?_⟩
    · simp only [mg, ma, cancel v hv]
      rw [← ma (A u v), hA u v hu hv, ml, (hg u hu).1]
    · simp only [mg, detMul, mul_assoc]
    · rw [← detMul, (hg v hv).1]
      norm_num [md, mo]
  · have gain (w : List ℕ) (u e : ℕ) (hu : u < n) (he : e < n)
        (hw : ∀ v, v ∈ w → v < n) :
        hol (mg A g gi) u (w ++ [e]) = mm (g u) (mm (hol A u (w ++ [e])) (gi e)) := by
      induction w generalizing u with
      | nil =>
        change mm (mg A g gi u e) mo = mm (g u) (mm (mm (A u e) mo) (gi e))
        simp only [mr, mg]
      | cons v w ih =>
        change mm (mg A g gi u v) (hol (mg A g gi) v (w ++ [e])) =
          mm (g u) (mm (mm (A u v) (hol A v (w ++ [e]))) (gi e))
        have hv := hw v (List.mem_cons_self ..)
        rw [ih v hv (fun x hx => hw x (List.mem_cons_of_mem _ hx))]
        simp only [mg, ma, cancel v hv]
    intro u w hu hw
    refine ⟨gain w u u hu hu hw, ?_⟩
    rw [gain w u u hu hu hw, traceComm (g u), ma, (hg u hu).2, mr]

private def admiss (k a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0

private theorem theta (k a b c : ℕ) :
    admiss k a b c ↔
      ∃ x y z : ℕ, x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y := by
  constructor
  · intro h
    rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨(b + c - a) / 2, (a + c - b) / 2, (a + b - c) / 2, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    unfold admiss
    omega

private def box (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m)

private theorem cardBox (m : ℕ) (P : ℕ → ℕ → ℕ → Prop) [DecidablePred fun t : ℕ × ℕ × ℕ => P t.1 t.2.1 t.2.2]
    [∀ x y z, Decidable (P x y z)] :
    ((box m).filter (fun t => P t.1 t.2.1 t.2.2)).card =
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m, if P a b c then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [box, Finset.sum_product]

private theorem cut (m l : ℕ) (hl : l ≤ m) (F : ℕ → ℕ) :
    (∑ i ∈ Finset.range m, if i < l then F i else 0) = ∑ i ∈ Finset.range l, F i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem reflectSum (m : ℕ) (F : ℕ → ℕ) :
    (∑ i ∈ Finset.range (m + 1), F (m - i)) = ∑ i ∈ Finset.range (m + 1), F i := by
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect F (m + 1)

private theorem chooseSum (m j : ℕ) :
    (∑ i ∈ Finset.range (m + 1), Nat.choose (i + j) j) = Nat.choose (m + j + 1) (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (Nat.choose_succ_succ (m + j + 1) j).symm

private theorem simplexCount (k : ℕ) :
    (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
      ∑ z ∈ Finset.range (k + 1), if x + y + z ≤ k then 1 else 0) =
      Nat.choose (k + 3) 3 := by
  have slice (x : ℕ) (hx : x ≤ k) :
      (∑ y ∈ Finset.range (k + 1),
        ∑ z ∈ Finset.range (k + 1), if x + y + z ≤ k then 1 else 0) =
        Nat.choose (k - x + 2) 2 := by
    calc
      _ = ∑ y ∈ Finset.range (k + 1),
          if y < k - x + 1 then k - x - y + 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y < k - x + 1
        · rw [if_pos hy]
          have he (z : ℕ) : (x + y + z ≤ k) ↔ z < k - x - y + 1 := by omega
          simp_rw [he]
          rw [cut _ _ (by omega)]
          simp
        · rw [if_neg hy]
          exact Finset.sum_eq_zero fun z _ => if_neg (by omega)
      _ = ∑ y ∈ Finset.range (k - x + 1), (k - x - y + 1) := cut _ _ (by omega) (fun y => k - x - y + 1)
      _ = ∑ y ∈ Finset.range (k - x + 1), (y + 1) := reflectSum _ (· + 1)
      _ = _ := by simpa [Nat.add_assoc] using chooseSum (k - x) 1
  calc
    _ = ∑ x ∈ Finset.range (k + 1), Nat.choose (k - x + 2) 2 := by
      exact Finset.sum_congr rfl fun x hx => slice x (by have := Finset.mem_range.mp hx; omega)
    _ = ∑ x ∈ Finset.range (k + 1), Nat.choose (x + 2) 2 := reflectSum _ (fun x => Nat.choose (x + 2) 2)
    _ = _ := chooseSum k 2

private instance (k a b c : ℕ) : Decidable (admiss k a b c) := by
  unfold admiss
  infer_instance

private theorem count (k : ℕ) :
    sn (k + 1) (fun a => sn (k + 1) (fun b =>
      sn (k + 1) (fun c => if admiss k a b c then 1 else 0))) = Nat.choose (k + 3) 3 := by
  classical
  let P (t : ℕ × ℕ × ℕ) := admiss k t.1 t.2.1 t.2.2
  let Q (t : ℕ × ℕ × ℕ) := t.1 + t.2.1 + t.2.2 ≤ k
  let R := box (k + 1)
  have fwd (x y z : ℕ) (h : x + y + z ≤ k) :
      (y + z, x + z, x + y) ∈ R.filter P := by
    simp only [R, box, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, (theta _ _ _ _).mpr ⟨x,y,z,h,rfl,rfl,rfl⟩⟩
  have bij : (R.filter Q).card = (R.filter P).card := by
    refine Finset.card_bij (fun t _ => (t.2.1 + t.2.2, t.1 + t.2.2, t.1 + t.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      exact fwd x y z (Finset.mem_filter.mp ht).2
    · rintro ⟨x,y,z⟩ _ ⟨x',y',z'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      omega
    · rintro ⟨a,b,c⟩ ht
      obtain ⟨x,y,z,h,rfl,rfl,rfl⟩ := (theta k a b c).mp (Finset.mem_filter.mp ht).2
      refine ⟨(x,y,z), ?_, rfl⟩
      simp only [R, box, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega⟩, h⟩
  simp only [sn_range]
  calc
    _ = (R.filter P).card := (cardBox (k + 1) (admiss k)).symm
    _ = (R.filter Q).card := bij.symm
    _ = _ := (cardBox (k + 1) (fun x y z => x + y + z ≤ k)).trans (simplexCount k)

end OMA.Mo484596

open OMA.Mo484596 in
theorem OMA.solution : type_of% @OMA.S_mo_484596.main := by
  exact ⟨⟨graph, complete, cycle⟩, bundles, matrices, theta, count⟩

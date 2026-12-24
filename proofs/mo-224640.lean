import OMAStatements.S_mo_224640
import Mathlib
-- Credit: @pankajarm

namespace X149A

open OMA.S_mo_224640

theorem isCob_zero (C : IntCochainComplex) : ∀ n : ℕ, IsCoboundary C n 0
  | 0 => rfl
  | _ + 1 => ⟨0, map_zero _⟩

theorem memCob (C : IntCochainComplex) (m n : ℕ) (x : ModCocycle C m n) :
    x ∈ ModCoboundary C m n ↔ ∃ (y u : C.obj n), IsCoboundary C n y ∧ x.1 = y + m • u :=
  Iff.rfl

theorem tf (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) {n : ℕ} {a b : C.obj n}
    (h : p • a = p • b) : a = b := by
  have h2 : p • (a - b) = 0 := by rw [smul_sub, h, sub_self]
  exact sub_eq_zero.mp (C.torsionFree n p hp _ h2)

theorem cocyc_of (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) {n : ℕ} (x : C.obj n)
    (y : C.obj (n + 1)) (hy : C.d n x = p • y) : y ∈ ModCocycle C p (n + 1) := by
  refine ⟨0, ?_⟩
  have h0 : p • C.d (n + 1) y = p • 0 := by
    rw [← map_nsmul, ← hy, C.d_comp, smul_zero]
  rw [tf C p hp h0, smul_zero]

theorem bock_mk (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ) (x : ModCocycle C p n)
    (y : C.obj (n + 1)) (hy : C.d n x.1 = p • y) :
    bockstein C p hp n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨y, cocyc_of C p hp x.1 y hy⟩ : ModCocycle C p (n + 1)) := by
  show QuotientAddGroup.mk (bocksteinLift C p hp n x) = _
  congr 1
  apply Subtype.ext
  have hs : C.d n x.1 = p • Classical.choose x.2 := Classical.choose_spec x.2
  exact tf C p hp (hs.symm.trans hy)

theorem red_mk (C : IntCochainComplex) (p n : ℕ) (x : ModCocycle C (p * p) n) :
    ∃ h, redMap C p n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨x.1, h⟩ : ModCocycle C p n) := ⟨_, rfl⟩

theorem mulP_mk (C : IntCochainComplex) (p n : ℕ) (x : ModCocycle C p n) :
    ∃ h, mulPMap C p n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨p • x.1, h⟩ : ModCocycle C (p * p) n) := ⟨_, rfl⟩

theorem mk_eq_iff (C : IntCochainComplex) (m n : ℕ) (a b : ModCocycle C m n) :
    (QuotientAddGroup.mk a : ModCohom C m n) = QuotientAddGroup.mk b ↔
      ∃ (y u : C.obj n), IsCoboundary C n y ∧ a.1 - b.1 = y + m • u := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  rfl

theorem mk_eq_zero (C : IntCochainComplex) (m n : ℕ) (a : ModCocycle C m n) :
    (QuotientAddGroup.mk a : ModCohom C m n) = 0 ↔
      ∃ (y u : C.obj n), IsCoboundary C n y ∧ a.1 = y + m • u := by
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

theorem part1 : ∀ (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ),
      (∀ z : ModCohom C p n,
        bockstein C p hp n z = 0 ↔ ∃ x : ModCohom C (p * p) n, redMap C p n x = z) ∧
      (∀ z : ModCohom C p (n + 1),
        mulPMap C p (n + 1) z = 0 ↔ ∃ y : ModCohom C p n, bockstein C p hp n y = z) := by
  intro C p hp n
  constructor
  · intro z
    constructor
    · induction z using QuotientAddGroup.induction_on with
      | H x =>
      obtain ⟨y, hy⟩ := x.2
      rw [bock_mk C p hp n x y hy, mk_eq_zero]
      rintro ⟨y', u, ⟨w, hw⟩, hyu⟩
      change y = y' + p • u at hyu
      have hc : x.1 - p • w ∈ ModCocycle C (p * p) n := by
        refine ⟨u, ?_⟩
        rw [map_sub, hy, map_nsmul, hw, hyu, mul_nsmul, ← smul_sub, add_sub_cancel_left]
      refine ⟨QuotientAddGroup.mk ⟨_, hc⟩, ?_⟩
      obtain ⟨h1, h2⟩ := red_mk C p n ⟨_, hc⟩
      rw [h2, mk_eq_iff]
      refine ⟨0, -w, isCob_zero C n, ?_⟩
      simp
    · rintro ⟨x', rfl⟩
      induction x' using QuotientAddGroup.induction_on with
      | H x' =>
      obtain ⟨h1, h2⟩ := red_mk C p n x'
      rw [h2]
      obtain ⟨y2, hy2⟩ := x'.2
      rw [bock_mk C p hp n _ (p • y2) (by rw [hy2, mul_nsmul]), mk_eq_zero]
      exact ⟨0, y2, isCob_zero C _, by simp⟩
  · intro z
    constructor
    · induction z using QuotientAddGroup.induction_on with
      | H x =>
      obtain ⟨h1, h2⟩ := mulP_mk C p (n + 1) x
      rw [h2, mk_eq_zero]
      rintro ⟨y', u, ⟨w, hw⟩, hyu⟩
      change p • x.1 = y' + (p * p) • u at hyu
      have hw' : C.d n w = p • (x.1 - p • u) := by
        rw [hw, smul_sub, ← mul_nsmul]
        exact eq_sub_of_add_eq hyu.symm
      refine ⟨QuotientAddGroup.mk (⟨w, _, hw'⟩ : ModCocycle C p n), ?_⟩
      rw [bock_mk C p hp n _ _ hw', mk_eq_iff]
      exact ⟨0, -u, isCob_zero C _, by simp⟩
    · rintro ⟨y, rfl⟩
      induction y using QuotientAddGroup.induction_on with
      | H y =>
      obtain ⟨w, hw⟩ := y.2
      rw [bock_mk C p hp n y w hw]
      obtain ⟨h3, h4⟩ := mulP_mk C p (n + 1) (⟨w, cocyc_of C p hp y.1 w hw⟩ : ModCocycle C p (n + 1))
      rw [h4, mk_eq_zero]
      refine ⟨C.d n y.1, 0, ⟨y.1, rfl⟩, ?_⟩
      simp [hw]

theorem part2 : ∀ (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ) (x : ModCohom C p n),
      bockstein C p hp (n + 1) (bockstein C p hp n x) = 0 := by
  intro C p hp n x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
  obtain ⟨y, hy⟩ := x.2
  rw [bock_mk C p hp n x y hy]
  have hd : C.d (n + 1) y = p • 0 := by
    obtain ⟨z, hz⟩ := cocyc_of C p hp x.1 y hy
    have h0 : p • C.d (n + 1) y = p • 0 := by
      rw [← map_nsmul, ← hy, C.d_comp, smul_zero]
    rw [tf C p hp h0, smul_zero]
  rw [bock_mk C p hp (n + 1) _ 0 hd, mk_eq_zero]
  exact ⟨0, 0, isCob_zero C _, by simp⟩

end X149A

namespace X149A
open OMA.S_mo_224640

theorem cup_mk (A : IntDGAlgebra) (p : ℕ) {i j : ℕ} (a : ModCocycle A.toIntCochainComplex p i)
    (b : ModCocycle A.toIntCochainComplex p j) :
    ∃ h, modCup A p (QuotientAddGroup.mk a) (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (⟨A.mul a.1 b.1, h⟩ : ModCocycle A.toIntCochainComplex p (i + j)) :=
  ⟨_, rfl⟩

theorem cast_mk (C : IntCochainComplex) (p : ℕ) {r s : ℕ} (h : r = s) (a : ModCocycle C p r) :
    ∃ h', (h ▸ (QuotientAddGroup.mk a : ModCohom C p r) : ModCohom C p s) =
      QuotientAddGroup.mk (⟨h ▸ a.1, h'⟩ : ModCocycle C p s) := by
  subst h; exact ⟨_, rfl⟩

theorem cast_nsmul' (C : IntCochainComplex) {r s : ℕ} (h : r = s) (k : ℕ) (z : C.obj r) :
    (h ▸ (k • z) : C.obj s) = k • (h ▸ z) := by
  subst h; rfl

theorem mul_nsmul_l' (A : IntDGAlgebra) {r s : ℕ} (k : ℕ) (u : A.obj r) (v : A.obj s) :
    A.mul (k • u) v = k • A.mul u v := by
  induction k with
  | zero =>
    have h := A.mul_add_left (0 : A.obj r) 0 v
    simp only [add_zero] at h
    simpa using h
  | succ k ih => rw [succ_nsmul, succ_nsmul, A.mul_add_left, ih]

theorem mul_nsmul_r' (A : IntDGAlgebra) {r s : ℕ} (k : ℕ) (u : A.obj r) (v : A.obj s) :
    A.mul u (k • v) = k • A.mul u v := by
  induction k with
  | zero =>
    have h := A.mul_add_right u (0 : A.obj s) 0
    simp only [add_zero] at h
    simpa using h
  | succ k ih => rw [succ_nsmul, succ_nsmul, A.mul_add_right, ih]

theorem part3 : ∀ (A : IntDGAlgebra) (p : ℕ) (hp : p ≠ 0) (i j : ℕ)
      (x : ModCohom A.toIntCochainComplex p i) (y : ModCohom A.toIntCochainComplex p j),
      bockstein A.toIntCochainComplex p hp (i + j) (modCup A p x y) =
        (Nat.add_right_comm i 1 j ▸ modCup A p (bockstein A.toIntCochainComplex p hp i x) y) +
        (if i % 2 = 0 then modCup A p x (bockstein A.toIntCochainComplex p hp j y)
         else -(modCup A p x (bockstein A.toIntCochainComplex p hp j y))) := by
  intro A p hp i j x y
  induction x using QuotientAddGroup.induction_on with
  | H a =>
  induction y using QuotientAddGroup.induction_on with
  | H b =>
  obtain ⟨ua, hua⟩ := a.2
  obtain ⟨ub, hub⟩ := b.2
  rw [bock_mk _ p hp i a ua hua, bock_mk _ p hp j b ub hub]
  obtain ⟨h1, e1⟩ := cup_mk A p a b
  obtain ⟨h2, e2⟩ := cup_mk A p (⟨ua, cocyc_of _ p hp a.1 ua hua⟩ :
    ModCocycle A.toIntCochainComplex p (i + 1)) b
  obtain ⟨h3, e3⟩ := cup_mk A p a (⟨ub, cocyc_of _ p hp b.1 ub hub⟩ :
    ModCocycle A.toIntCochainComplex p (j + 1))
  rw [e1, e2, e3]
  obtain ⟨h4, e4⟩ := cast_mk A.toIntCochainComplex p (Nat.add_right_comm i 1 j)
    (⟨A.mul ua b.1, h2⟩ : ModCocycle A.toIntCochainComplex p (i + 1 + j))
  rw [e4]
  have hl := A.leibniz a.1 b.1
  rw [hua, hub, mul_nsmul_l', mul_nsmul_r', cast_nsmul'] at hl
  split_ifs with hpar
  · rw [if_pos hpar, ← smul_add] at hl
    rw [bock_mk _ p hp (i + j) ⟨A.mul a.1 b.1, h1⟩ _ hl, ← QuotientAddGroup.mk_add]
    rfl
  · rw [if_neg hpar, ← smul_neg, ← smul_add] at hl
    rw [bock_mk _ p hp (i + j) ⟨A.mul a.1 b.1, h1⟩ _ hl, ← QuotientAddGroup.mk_neg,
      ← QuotientAddGroup.mk_add]
    rfl

end X149A

namespace X149A
open OMA.S_mo_224640

abbrev mkZ (c : ℕ → ℤ) (hc : ∀ n, c (n + 1) * c n = 0) : IntCochainComplex where
  obj _ := ℤ
  addCommGroup _ := inferInstance
  d n := AddMonoidHom.mulLeft (c n)
  d_comp n x := by
    show c (n + 1) * (c n * x) = 0
    rw [← mul_assoc, hc, zero_mul]
  torsionFree n m hm x hx := by
    change m • (x : ℤ) = 0 at hx
    rw [nsmul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (by exact_mod_cast hm)

theorem cohZ (c : ℕ → ℤ) (hc : ∀ n, c (n + 1) * c n = 0) (p : ℕ) (hdiv : ∀ k, (p : ℤ) ∣ c k)
    (n : ℕ) (x : ModCocycle (mkZ c hc) p n) :
    (QuotientAddGroup.mk x : ModCohom (mkZ c hc) p n) = 0 ↔ (p : ℤ) ∣ (x.1 : ℤ) := by
  rw [mk_eq_zero]
  constructor
  · rintro ⟨y, u, hy, h⟩
    have hy' : (p : ℤ) ∣ (y : ℤ) := by
      cases n with
      | zero => change y = 0 at hy; rw [hy]; exact dvd_zero _
      | succ k =>
        obtain ⟨w, hw⟩ := hy
        change c k * (w : ℤ) = y at hw
        rw [← hw]; exact Dvd.dvd.mul_right (hdiv k) _
    change (x.1 : ℤ) = (y : ℤ) + p • (u : ℤ) at h
    rw [h, nsmul_eq_mul]
    exact dvd_add hy' (dvd_mul_right _ _)
  · rintro ⟨k, hk⟩
    refine ⟨0, k, isCob_zero _ n, ?_⟩
    change (x.1 : ℤ) = 0 + p • (k : ℤ)
    rw [hk, nsmul_eq_mul, zero_add]

theorem one_cocyc (c : ℕ → ℤ) (hc : ∀ n, c (n + 1) * c n = 0) (p : ℕ) (hdiv : ∀ k, (p : ℤ) ∣ c k)
    (n : ℕ) (x : ℤ) : (x : (mkZ c hc).obj n) ∈ ModCocycle (mkZ c hc) p n := by
  obtain ⟨k, hk⟩ := hdiv n
  refine ⟨k * x, ?_⟩
  change c n * x = p • (k * x)
  rw [hk, nsmul_eq_mul, mul_assoc]

theorem not_dvd_one (p : ℕ) (hp2 : 2 ≤ p) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  omega

def c1 (p : ℕ) (n : ℕ) : ℤ := if n % 2 = 0 then (p : ℤ) else 0

theorem c1_hc (p : ℕ) : ∀ n, c1 p (n + 1) * c1 p n = 0 := by
  intro n
  unfold c1
  by_cases h : n % 2 = 0
  · have h' : ¬ (n + 1) % 2 = 0 := by omega
    simp [h, h']
  · simp [h]

theorem c1_div (p : ℕ) : ∀ k, (p : ℤ) ∣ c1 p k := by
  intro k; unfold c1; split_ifs <;> simp

theorem C1_bock_even (p : ℕ) (hp : p ≠ 0) (n : ℕ) (hn : n % 2 = 0)
    (x : ModCocycle (mkZ (c1 p) (c1_hc p)) p n) :
    bockstein (mkZ (c1 p) (c1_hc p)) p hp n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨x.1, one_cocyc _ _ p (c1_div p) (n + 1) x.1⟩ :
        ModCocycle (mkZ (c1 p) (c1_hc p)) p (n + 1)) := by
  apply bock_mk
  change c1 p n * (x.1 : ℤ) = p • (x.1 : ℤ)
  rw [nsmul_eq_mul]; unfold c1; rw [if_pos hn]

theorem C1_inj (p : ℕ) (hp : p ≠ 0) (n : ℕ) (hn : n % 2 = 0) :
    Function.Injective (bockstein (mkZ (c1 p) (c1_hc p)) p hp n) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using QuotientAddGroup.induction_on with
  | H x =>
  rw [C1_bock_even p hp n hn, cohZ _ _ p (c1_div p)] at hz
  rw [cohZ _ _ p (c1_div p)]
  exact hz

theorem C1_surj (p : ℕ) (hp : p ≠ 0) (n : ℕ) (hn : n % 2 = 0) :
    Function.Surjective (bockstein (mkZ (c1 p) (c1_hc p)) p hp n) := by
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H x =>
  refine ⟨QuotientAddGroup.mk ⟨x.1, one_cocyc _ _ p (c1_div p) n x.1⟩, ?_⟩
  rw [C1_bock_even p hp n hn]

theorem C1_ne (p : ℕ) (hp2 : 2 ≤ p) (n : ℕ) :
    Nontrivial (ModCohom (mkZ (c1 p) (c1_hc p)) p n) := by
  refine ⟨⟨QuotientAddGroup.mk ⟨(1 : ℤ), one_cocyc _ _ p (c1_div p) n 1⟩, 0, ?_⟩⟩
  rw [Ne, cohZ _ _ p (c1_div p)]
  exact not_dvd_one p hp2

theorem quot_sub {G : Type} [AddCommGroup G] (H : AddSubgroup G) (h : ∀ g : G, g ∈ H) :
    Subsingleton (G ⧸ H) := by
  constructor
  intro a b
  induction a using QuotientAddGroup.induction_on with
  | H a =>
  induction b using QuotientAddGroup.induction_on with
  | H b =>
  rw [QuotientAddGroup.eq]; exact h _

theorem quot_sub2 {G : Type} [AddCommGroup G] (H : AddSubgroup G) (h : Subsingleton G) :
    Subsingleton (G ⧸ H) := by
  constructor
  intro a b
  induction a using QuotientAddGroup.induction_on with
  | H a =>
  induction b using QuotientAddGroup.induction_on with
  | H b =>
  rw [Subsingleton.elim a b]

theorem ker_sub {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Injective f) : Subsingleton f.ker := by
  constructor
  intro a b
  apply Subtype.ext
  have ha : f a.1 = 0 := a.2
  have hb : f b.1 = 0 := b.2
  exact hf (ha.trans hb.symm)

theorem C1_bc (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    Subsingleton (BocksteinCohom (mkZ (c1 p) (c1_hc p)) p hp n) := by
  cases n with
  | zero => exact ker_sub _ (C1_inj p hp 0 rfl)
  | succ m =>
    show Subsingleton ((bockstein (mkZ (c1 p) (c1_hc p)) p hp (m + 1)).ker ⧸
      bocksteinImage (mkZ (c1 p) (c1_hc p)) p hp m)
    by_cases hm : m % 2 = 0
    · apply quot_sub
      intro g
      obtain ⟨y, hy⟩ := C1_surj p hp m hm g.1
      exact ⟨y, hy⟩
    · exact quot_sub2 _ (ker_sub _ (C1_inj p hp (m + 1) (by omega)))

end X149A

namespace X149A
open OMA.S_mo_224640

theorem c0_hc : ∀ n : ℕ, (fun _ : ℕ => (0 : ℤ)) (n + 1) * (fun _ : ℕ => (0 : ℤ)) n = 0 := by
  intro n; simp

theorem c0_div (p : ℕ) : ∀ k : ℕ, (p : ℤ) ∣ (fun _ : ℕ => (0 : ℤ)) k := by
  intro k; simp

theorem C2_zero (p : ℕ) (hp : p ≠ 0) (n : ℕ) (x : ModCohom (mkZ (fun _ => 0) c0_hc) p n) :
    bockstein (mkZ (fun _ => 0) c0_hc) p hp n x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
  rw [bock_mk _ p hp n x 0 (by change (0 : ℤ) * (x.1 : ℤ) = p • (0 : ℤ); simp),
    cohZ _ _ p (c0_div p)]
  exact dvd_zero _

theorem C2_nt0 (p : ℕ) (hp2 : 2 ≤ p) (hp : p ≠ 0) :
    Nontrivial (BocksteinCohom (mkZ (fun _ => 0) c0_hc) p hp 0) := by
  show Nontrivial (bockstein (mkZ (fun _ => 0) c0_hc) p hp 0).ker
  refine ⟨⟨⟨QuotientAddGroup.mk ⟨(1 : ℤ), one_cocyc _ _ p (c0_div p) 0 1⟩, C2_zero p hp 0 _⟩,
    0, ?_⟩⟩
  intro h
  have h2 := congrArg Subtype.val h
  change (QuotientAddGroup.mk _ : ModCohom _ p 0) = 0 at h2
  rw [cohZ _ _ p (c0_div p)] at h2
  exact not_dvd_one p hp2 h2

theorem C2_nt1 (p : ℕ) (hp2 : 2 ≤ p) (hp : p ≠ 0) :
    Nontrivial (BocksteinCohom (mkZ (fun _ => 0) c0_hc) p hp 1) := by
  show Nontrivial ((bockstein (mkZ (fun _ => 0) c0_hc) p hp 1).ker ⧸
      bocksteinImage (mkZ (fun _ => 0) c0_hc) p hp 0)
  refine ⟨⟨QuotientAddGroup.mk ⟨QuotientAddGroup.mk ⟨(1 : ℤ), one_cocyc _ _ p (c0_div p) 1 1⟩,
    C2_zero p hp 1 _⟩, 0, ?_⟩⟩
  rw [Ne, QuotientAddGroup.eq_zero_iff]
  rintro ⟨y, hy⟩
  rw [C2_zero p hp 0 y] at hy
  have h2 := hy.symm
  change (QuotientAddGroup.mk _ : ModCohom _ p 1) = 0 at h2
  rw [cohZ _ _ p (c0_div p)] at h2
  exact not_dvd_one p hp2 h2

def f3 (p : ℕ) : ℤ × ℤ →+ ℤ × ℤ where
  toFun x := ((p : ℤ) * x.1, 0)
  map_zero' := by simp
  map_add' a b := by ext <;> simp [mul_add]

def d3 (p : ℕ) : ∀ n : ℕ, ℤ × ℤ →+ ℤ × ℤ
  | 0 => f3 p
  | _ + 1 => 0

abbrev C3 (p : ℕ) : IntCochainComplex where
  obj _ := ℤ × ℤ
  addCommGroup _ := inferInstance
  d n := d3 p n
  d_comp _ _ := rfl
  torsionFree n m hm x hx := by
    change m • (x : ℤ × ℤ) = 0 at hx
    exact (smul_eq_zero.mp hx).resolve_left hm

theorem C3_beta (p : ℕ) (hp2 : 2 ≤ p) (hp : p ≠ 0) :
    ∃ x, bockstein (C3 p) p hp 0 x ≠ 0 := by
  have hc : ((1 : ℤ), (0 : ℤ)) ∈ ModCocycle (C3 p) p 0 := ⟨((1 : ℤ), (0 : ℤ)), by
    change ((p : ℤ) * 1, (0 : ℤ)) = p • ((1 : ℤ), (0 : ℤ)); ext <;> simp⟩
  refine ⟨QuotientAddGroup.mk ⟨_, hc⟩, ?_⟩
  rw [bock_mk _ p hp 0 ⟨_, hc⟩ ((1 : ℤ), (0 : ℤ))
    (by change ((p : ℤ) * 1, (0 : ℤ)) = p • ((1 : ℤ), (0 : ℤ)); ext <;> simp)]
  rw [Ne, mk_eq_zero]
  rintro ⟨y, u, ⟨w, hw⟩, h⟩
  change ((1 : ℤ), (0 : ℤ)) = y + p • u at h
  change ((p : ℤ) * w.1, (0 : ℤ)) = y at hw
  have h1 := congrArg Prod.fst h
  rw [← hw] at h1
  simp only [Prod.fst_add, nsmul_eq_mul] at h1
  apply not_dvd_one p hp2
  rw [h1]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem C3_nt (p : ℕ) (hp2 : 2 ≤ p) (hp : p ≠ 0) :
    Nontrivial (BocksteinCohom (C3 p) p hp 0) := by
  show Nontrivial (bockstein (C3 p) p hp 0).ker
  have hd : (C3 p).d 0 ((0 : ℤ), (1 : ℤ)) = p • (0 : (C3 p).obj 1) := by
    change ((p : ℤ) * 0, (0 : ℤ)) = p • ((0 : ℤ), (0 : ℤ)); ext <;> simp
  have hc : ((0 : ℤ), (1 : ℤ)) ∈ ModCocycle (C3 p) p 0 := ⟨0, hd⟩
  have hb : bockstein (C3 p) p hp 0 (QuotientAddGroup.mk ⟨_, hc⟩) = 0 := by
    rw [bock_mk _ p hp 0 ⟨_, hc⟩ 0 hd, mk_eq_zero]
    exact ⟨0, 0, isCob_zero _ _, by simp⟩
  refine ⟨⟨⟨QuotientAddGroup.mk ⟨_, hc⟩, hb⟩, 0, ?_⟩⟩
  intro h
  have h2 := congrArg Subtype.val h
  change (QuotientAddGroup.mk _ : ModCohom _ p 0) = 0 at h2
  rw [mk_eq_zero] at h2
  obtain ⟨y, u, hy, h3⟩ := h2
  change y = 0 at hy
  change ((0 : ℤ), (1 : ℤ)) = y + p • u at h3
  rw [hy] at h3
  have h1 := congrArg Prod.snd h3
  simp only [Prod.snd_add, Prod.smul_snd, nsmul_eq_mul, Prod.snd_zero, zero_add] at h1
  apply not_dvd_one p hp2
  rw [h1]
  exact dvd_mul_right _ _

end X149A

theorem OMA.solution : type_of% @OMA.S_mo_224640.main := by
  refine ⟨X149A.part1, X149A.part2, X149A.part3, ?_⟩
  intro p hp2 hp
  refine ⟨⟨X149A.mkZ (X149A.c1 p) (X149A.c1_hc p), X149A.C1_ne p hp2 0, X149A.C1_ne p hp2 1,
    ⟨X149A.C1_inj p hp 0 rfl, X149A.C1_surj p hp 0 rfl⟩, X149A.C1_bc p hp⟩,
    ⟨X149A.mkZ (fun _ => 0) X149A.c0_hc, X149A.C2_zero p hp, X149A.C2_nt0 p hp2 hp,
      X149A.C2_nt1 p hp2 hp⟩,
    ⟨X149A.C3 p, X149A.C3_beta p hp2 hp, X149A.C3_nt p hp2 hp⟩⟩

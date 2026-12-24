import OMAStatements.S_mo_110101
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_110101

namespace X411B

/-! Index helpers -/

theorem allDeg {Q : ℤ → Prop} (h : ∀ n, Q (n + 1)) (n : ℤ) : Q n := by
  have := h (n - 1)
  rwa [sub_add_cancel] at this

theorem reidx {R : Type} [CommRing R] {A B : ℤ → Type} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (A n)] [∀ n, Module R (B n)]
    (φ : ∀ n, A (n + 1) →ₗ[R] B (n + 1)) :
    ∃ ψ : ∀ n, A n →ₗ[R] B n, ∀ n, ψ (n + 1) = φ n := by
  have key : ∀ m, ∃ ψ : A m →ₗ[R] B m, ∀ n (e : n + 1 = m), ψ = e ▸ φ n := by
    refine allDeg fun n => ⟨φ n, fun k e => ?_⟩
    obtain rfl : k = n := by omega
    rfl
  choose ψ h using key
  exact ⟨ψ, fun n => h (n + 1) n rfl⟩

section DS
variable {R : Type} [CommRing R] {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)]

theorem ds_ext {a b : DirectSumMod R A} (h : ∀ i, a.val i = b.val i) : a = b := by
  cases a; cases b
  obtain rfl := funext h
  rfl

theorem single_same (i : I) (x : A i) : (directSumSingle (R := R) i x).val i = x := by
  simp [directSumSingle]

theorem single_ne {i j : I} (h : j ≠ i) (x : A i) : (directSumSingle (R := R) i x).val j = 0 := by
  simp [directSumSingle, h]

/-- evaluation at a coordinate -/
def ev (i : I) : DirectSumMod R A →ₗ[R] A i where
  toFun a := a.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sum_val {J : Type} (s : Finset J) (f : J → DirectSumMod R A) (i : I) :
    (∑ j ∈ s, f j).val i = ∑ j ∈ s, (f j).val i :=
  map_sum (ev (R := R) (A := A) i) f s

theorem eq_sum_single {s : Finset I} (a : DirectSumMod R A) (hs : ∀ i, i ∉ s → a.val i = 0) :
    a = ∑ i ∈ s, directSumSingle (R := R) i (a.val i) := by
  classical
  refine ds_ext fun j => ?_
  rw [sum_val]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single_of_mem j hj (fun i _ hij => single_ne hij.symm _), single_same]
  · rw [hs j hj]
    refine (Finset.sum_eq_zero fun i hi => single_ne ?_ _).symm
    rintro rfl; exact hj hi

theorem hom_ext {M : Type} [AddCommGroup M] [Module R M] {φ ψ : DirectSumMod R A →ₗ[R] M}
    (h : ∀ i x, φ (directSumSingle i x) = ψ (directSumSingle i x)) (a : DirectSumMod R A) :
    φ a = ψ a := by
  obtain ⟨s, hs⟩ := a.finite_support
  rw [eq_sum_single a hs, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _

theorem lift_eq {M : Type} [AddCommGroup M] [Module R M] (g : ∀ i, A i →ₗ[R] M)
    (a : DirectSumMod R A) {s : Finset I} (hs : ∀ i, i ∉ s → a.val i = 0) :
    directSumLift g a = ∑ i ∈ s, g i (a.val i) := by
  classical
  have ht := Classical.choose_spec a.finite_support
  change ∑ i ∈ Classical.choose a.finite_support, g i (a.val i) = _
  refine (Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun i _ hi => by
      rw [ht i hi, map_zero]).trans ?_
  exact (Finset.sum_subset (Finset.subset_union_right (s₁ := Classical.choose a.finite_support))
      fun i _ hi => by rw [hs i hi, map_zero]).symm

theorem lift_single {M : Type} [AddCommGroup M] [Module R M] (g : ∀ i, A i →ₗ[R] M)
    (i : I) (x : A i) : directSumLift g (directSumSingle i x) = g i x := by
  rw [lift_eq g _ (s := {i}) fun j hj => single_ne (by simpa using hj) x]
  rw [Finset.sum_singleton, single_same]

end DS

section Seq
variable {R : Type} [CommRing R] {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

/-- `1 - shift` on a sequence of modules -/
noncomputable def sig (st : ∀ k, A k →ₗ[R] A (k + 1)) : DirectSumMod R A →ₗ[R] DirectSumMod R A :=
  directSumLift fun k => directSumSingle k - (directSumSingle (k + 1)).comp (st k)

theorem sig_single (st : ∀ k, A k →ₗ[R] A (k + 1)) (k : ℕ) (x : A k) :
    sig st (directSumSingle k x) = directSumSingle k x - directSumSingle (k + 1) (st k x) := by
  unfold sig; rw [lift_single]; rfl

theorem ds_sub_val (a b : DirectSumMod R A) (i : ℕ) : (a - b).val i = a.val i - b.val i :=
  map_sub (ev (R := R) (A := A) i) a b

theorem ev_apply' {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (a : DirectSumMod R A) (i : I) : ev i a = a.val i := rfl

theorem ev_apply (a : DirectSumMod R A) (i : ℕ) : ev i a = a.val i := rfl

theorem sig_val_zero (st : ∀ k, A k →ₗ[R] A (k + 1)) (a : DirectSumMod R A) :
    (sig st a).val 0 = a.val 0 := by
  refine hom_ext (φ := (ev 0).comp (sig st)) (ψ := ev 0) (fun i x => ?_) a
  rw [LinearMap.comp_apply, sig_single, ev_apply, ev_apply, ds_sub_val,
    single_ne (Nat.succ_ne_zero i).symm, sub_zero]

theorem sig_val_succ (st : ∀ k, A k →ₗ[R] A (k + 1)) (a : DirectSumMod R A) (k : ℕ) :
    (sig st a).val (k + 1) = a.val (k + 1) - st k (a.val k) := by
  refine hom_ext (φ := (ev (k + 1)).comp (sig st)) (ψ := ev (k + 1) - (st k).comp (ev k))
    (fun i x => ?_) a
  rw [LinearMap.comp_apply, sig_single, LinearMap.sub_apply, LinearMap.comp_apply, ev_apply,
    ev_apply, ev_apply, ds_sub_val]
  congr 1
  by_cases h : k = i
  · subst h; rw [single_same, single_same]
  · rw [single_ne h, single_ne (by omega), map_zero]

theorem sig_inj (st : ∀ k, A k →ₗ[R] A (k + 1)) (a : DirectSumMod R A) (h : sig st a = 0) :
    a = 0 := by
  refine ds_ext fun k => ?_
  show a.val k = 0
  induction k with
  | zero => rw [← sig_val_zero st, h]; rfl
  | succ k ih =>
    have h1 := sig_val_succ st a k
    rw [h, ih, map_zero, sub_zero] at h1
    exact h1.symm

theorem lift_sig {M : Type} [AddCommGroup M] [Module R M] (st : ∀ k, A k →ₗ[R] A (k + 1))
    (g : ∀ k, A k →ₗ[R] M) (hg : ∀ k x, g (k + 1) (st k x) = g k x) (a : DirectSumMod R A) :
    directSumLift g (sig st a) = 0 := by
  refine hom_ext (φ := (directSumLift g).comp (sig st)) (ψ := 0) (fun i x => ?_) a
  rw [LinearMap.comp_apply, sig_single, map_sub, lift_single, lift_single, hg, sub_self]
  rfl

end Seq

section Colim
variable {R : Type} [CommRing R] {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- structure maps of the colimit -/
def cmk (M : DirectedModSystem R I) (i : I) : M.obj i →ₗ[R] FilteredColimitMod R M where
  toFun := colimitModMk M i
  map_add' x y := by
    have hk := Classical.choose_spec (directed_of (· ≤ ·) i i)
    apply Quotient.sound
    refine ⟨_, hk.1, le_refl _, ?_⟩
    change M.map hk.1 (x + y) = M.map (le_refl _) (M.map hk.1 x + M.map hk.2 y)
    rw [M.map_id, map_add]
  map_smul' _ _ := rfl

theorem cmk_surj (M : DirectedModSystem R I) (z : FilteredColimitMod R M) :
    ∃ i x, cmk M i x = z :=
  Quotient.inductionOn z fun a => ⟨a.1, a.2, rfl⟩

theorem cmk_map (M : DirectedModSystem R I) {i j : I} (h : i ≤ j) (x : M.obj i) :
    cmk M j (M.map h x) = cmk M i x :=
  Quotient.sound ⟨j, le_refl j, h, M.map_id _ _⟩

theorem cmk_zero (M : DirectedModSystem R I) {i : I} {x : M.obj i} (h : cmk M i x = 0) :
    ∃ (k : I) (hik : i ≤ k), M.map hik x = 0 := by
  obtain ⟨k, h1, h2, e⟩ := Quotient.exact h
  exact ⟨k, h1, e.trans (map_zero _)⟩

theorem cmk_zero_ge (M : DirectedModSystem R I) {i : I} {x : M.obj i} (h : cmk M i x = 0) :
    ∃ (k : I) (_ : i ≤ k), ∀ l (_ : k ≤ l) (hil : i ≤ l), M.map hil x = 0 := by
  obtain ⟨k, hk, e⟩ := cmk_zero M h
  exact ⟨k, hk, fun l hkl hil => by rw [M.map_comp hk hkl, e, map_zero]⟩

/-- uniform stage -/
theorem uniform {Q : ℤ → I → Prop} (up : ∀ n i j, i ≤ j → Q n i → Q n j) (h : ∀ n, ∃ i, Q n i)
    (lo hi : ℤ) (i0 : I) (h0 : ∀ n, n < lo ∨ hi < n → Q n i0) : ∃ i, i0 ≤ i ∧ ∀ n, Q n i := by
  choose f hf using h
  classical
  obtain ⟨i1, h1⟩ := Finset.exists_le ((Finset.Icc lo hi).image f)
  obtain ⟨i, h2, h3⟩ := directed_of (· ≤ ·) i0 i1
  refine ⟨i, h2, fun n => ?_⟩
  by_cases hn : n ∈ Finset.Icc lo hi
  · exact up n _ _ (le_trans (h1 _ (Finset.mem_image_of_mem f hn)) h3) (hf n)
  · refine up n _ _ h2 (h0 n ?_)
    rw [Finset.mem_Icc] at hn
    omega

theorem stage_lift {A : ℤ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    {r : ℤ → ℕ} (b : ∀ n, Module.Basis (Fin (r n)) R (A n)) (lo hi : ℤ)
    (hA : ∀ n, n < lo ∨ hi < n → ∀ x : A n, x = 0) (M : ℤ → DirectedModSystem R I)
    (g : ∀ n, A n →ₗ[R] FilteredColimitMod R (M n)) (i0 : I) :
    ∃ i, i0 ≤ i ∧ ∃ φ : ∀ n, A n →ₗ[R] (M n).obj i, ∀ n x, cmk (M n) i (φ n x) = g n x := by
  have := uniform (Q := fun n i => ∃ φ : A n →ₗ[R] (M n).obj i, ∀ x, cmk (M n) i (φ x) = g n x)
    ?_ ?_ lo hi i0 ?_
  · obtain ⟨i, h, h1⟩ := this
    choose φ hφ using h1
    exact ⟨i, h, φ, hφ⟩
  · rintro n i j hij ⟨φ, hφ⟩
    exact ⟨((M n).map hij).comp φ, fun x => by rw [LinearMap.comp_apply, cmk_map, hφ]⟩
  · intro n
    choose f y hy using fun j => cmk_surj (M n) (g n (b n j))
    obtain ⟨i, hi⟩ := Finite.exists_le f
    refine ⟨i, (b n).constr R fun j => (M n).map (hi j) (y j), fun x => ?_⟩
    have : (cmk (M n) i).comp ((b n).constr R fun j => (M n).map (hi j) (y j)) = g n := by
      refine (b n).ext fun j => ?_
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, cmk_map, hy]
    rw [← this]; rfl
  · intro n hn
    exact ⟨0, fun x => by rw [hA n hn x, map_zero, map_zero, map_zero]⟩

theorem stage_zero {A : ℤ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    {r : ℤ → ℕ} (b : ∀ n, Module.Basis (Fin (r n)) R (A n)) (lo hi : ℤ)
    (hA : ∀ n, n < lo ∨ hi < n → ∀ x : A n, x = 0) (M : ℤ → DirectedModSystem R I) (i : I)
    (φ : ∀ n, A n →ₗ[R] (M n).obj i) (h : ∀ n x, cmk (M n) i (φ n x) = 0) :
    ∃ (j : I) (hij : i ≤ j), ∀ n x, (M n).map hij (φ n x) = 0 := by
  obtain ⟨j, h1, h2⟩ := uniform (Q := fun n j => ∃ hij : i ≤ j, ∀ x, (M n).map hij (φ n x) = 0)
    (by
      rintro n j k hjk ⟨hij, e⟩
      exact ⟨le_trans hij hjk, fun x => by rw [(M n).map_comp hij hjk, e, map_zero]⟩)
    (by
      intro n
      choose f hf hy using fun j => cmk_zero_ge (M n) (h n (b n j))
      obtain ⟨k, hk⟩ := Finite.exists_le f
      obtain ⟨l, hl, hil⟩ := directed_of (· ≤ ·) k i
      refine ⟨l, hil, fun x => ?_⟩
      have : ((M n).map hil).comp (φ n) = 0 := by
        refine (b n).ext fun j => ?_
        exact hy j l (le_trans (hk j) hl) hil
      exact LinearMap.congr_fun this x)
    lo hi i (by
      intro n hn
      exact ⟨le_refl i, fun x => by rw [hA n hn x, map_zero, map_zero]⟩)
  exact ⟨j, h1, fun n => (h2 n).2⟩

end Colim

section Hom
variable {R : Type} [CommRing R]

/-- class of a cochain map -/
def mkK {C D : CochainComplex R} (f : CochainMap C D) : HomK C D := Quotient.mk (homKSetoid C D) f

theorem mkK_surj {C D : CochainComplex R} (z : HomK C D) : ∃ f, mkK f = z :=
  Quotient.inductionOn z fun f => ⟨f, rfl⟩

theorem mkK_eq {C D : CochainComplex R} {f g : CochainMap C D} : mkK f = mkK g ↔
    ∃ h : ∀ n, C.X (n + 1) →ₗ[R] D.X n, ∀ n x, f.f (n + 1) x - g.f (n + 1) x =
      D.d n (h n x) + h (n + 1) (C.d (n + 1) x) := by
  constructor
  · intro h
    obtain ⟨H⟩ := (Quotient.exact h : ChainHomotopic f g)
    exact ⟨H.h, H.homotopy⟩
  · rintro ⟨h, e⟩
    exact Quotient.sound ⟨⟨h, e⟩⟩

theorem mkK_zero_iff {C D : CochainComplex R} {f : CochainMap C D} : mkK f = 0 ↔
    ∃ h : ∀ n, C.X (n + 1) →ₗ[R] D.X n, ∀ n x, f.f (n + 1) x =
      D.d n (h n x) + h (n + 1) (C.d (n + 1) x) := by
  have : (0 : HomK C D) = mkK (CochainMap.zero C D) := rfl
  rw [this, mkK_eq]
  refine exists_congr fun h => forall_congr' fun n => forall_congr' fun x => ?_
  have : (CochainMap.zero C D).f (n + 1) x = 0 := rfl
  rw [this, sub_zero]

theorem mkK_congr {C D : CochainComplex R} {f g : CochainMap C D}
    (h : ∀ n x, f.f n x = g.f n x) : mkK f = mkK g := by
  refine mkK_eq.2 ⟨fun _ => 0, fun n x => ?_⟩
  rw [h, sub_self]; simp

theorem mkK_add {C D : CochainComplex R} (f g : CochainMap C D) :
    mkK (f.add g) = mkK f + mkK g := rfl

theorem mkK_sub {C D : CochainComplex R} (f g : CochainMap C D) :
    mkK (f.add g.neg) = mkK f - mkK g := by
  rw [sub_eq_add_neg]; rfl

theorem post_mk (P : CochainComplex R) {C D : CochainComplex R} (u : CochainMap C D)
    (f : CochainMap P C) : postcompK P u (mkK f) = mkK (u.comp f) := rfl

/-- finite sums of cochain maps -/
def sumMap {C D : CochainComplex R} {J : Type} (s : Finset J) (φ : J → CochainMap C D) :
    CochainMap C D where
  f n := ∑ i ∈ s, (φ i).f n
  comm n x := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (φ i).comm n x

theorem mkK_sum {C D : CochainComplex R} {J : Type} (s : Finset J) (φ : J → CochainMap C D) :
    mkK (sumMap s φ) = ∑ i ∈ s, mkK (φ i) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← mkK_add]
    refine mkK_congr fun n x => ?_
    show (∑ i ∈ insert a s, (φ i).f n) x = _
    rw [Finset.sum_insert ha]; rfl

/-! Cones -/

def cFst {C D : CochainComplex R} (u : CochainMap C D) (n : ℤ) :
    (coneComplex u).X n →ₗ[R] C.X (n + 1) where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cSnd {C D : CochainComplex R} (u : CochainMap C D) (n : ℤ) :
    (coneComplex u).X n →ₗ[R] D.X n where
  toFun p := p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cPair {C D : CochainComplex R} (u : CochainMap C D) (n : ℤ) {M : Type} [AddCommGroup M]
    [Module R M] (a : M →ₗ[R] C.X (n + 1)) (b : M →ₗ[R] D.X n) :
    M →ₗ[R] (coneComplex u).X n where
  toFun x := (a x, b x)
  map_add' x y := Prod.ext (map_add a x y) (map_add b x y)
  map_smul' r x := Prod.ext (map_smul a r x) (map_smul b r x)

section
variable {C D : CochainComplex R} (u : CochainMap C D)

theorem c_ext {n : ℤ} {p q : (coneComplex u).X n} (h1 : cFst u n p = cFst u n q)
    (h2 : cSnd u n p = cSnd u n q) : p = q := Prod.ext h1 h2

theorem cFst_d (n : ℤ) (p : (coneComplex u).X n) :
    cFst u (n + 1) ((coneComplex u).d n p) = -C.d (n + 1) (cFst u n p) := rfl
theorem cSnd_d (n : ℤ) (p : (coneComplex u).X n) :
    cSnd u (n + 1) ((coneComplex u).d n p) = u.f (n + 1) (cFst u n p) + D.d n (cSnd u n p) := rfl
theorem cFst_pair (n : ℤ) {M : Type} [AddCommGroup M] [Module R M] (a : M →ₗ[R] C.X (n + 1))
    (b : M →ₗ[R] D.X n) (x : M) : cFst u n (cPair u n a b x) = a x := rfl
theorem cSnd_pair (n : ℤ) {M : Type} [AddCommGroup M] [Module R M] (a : M →ₗ[R] C.X (n + 1))
    (b : M →ₗ[R] D.X n) (x : M) : cSnd u n (cPair u n a b x) = b x := rfl

/-- inclusion of the target in the cone -/
def inr : CochainMap D (coneComplex u) where
  f n := cPair u n 0 LinearMap.id
  comm n x := by
    refine c_ext u ?_ ?_
    · rw [cFst_d, cFst_pair, cFst_pair]; simp
    · rw [cSnd_d, cFst_pair, cSnd_pair, cSnd_pair]; simp

theorem cFst_inr (n : ℤ) (x : D.X n) : cFst u n ((inr u).f n x) = 0 := rfl
theorem cSnd_inr (n : ℤ) (x : D.X n) : cSnd u n ((inr u).f n x) = x := rfl

theorem cone_lift {P : CochainComplex R} (g : CochainMap P D)
    (h : mkK ((inr u).comp g) = 0) : ∃ p : CochainMap P C, mkK (u.comp p) = mkK g := by
  obtain ⟨H, hH⟩ := mkK_zero_iff.1 h
  obtain ⟨ψ, hψ⟩ := reidx (A := P.X) (B := C.X) fun n => (cFst u n).comp (H n)
  have e1 : ∀ n x, C.d (n + 1) (cFst u n (H n x)) = cFst u (n + 1) (H (n + 1) (P.d (n + 1) x)) := by
    intro n x
    have := congrArg (cFst u (n + 1)) (hH n x)
    rw [map_add, cFst_d] at this
    have h0 : cFst u (n + 1) (((inr u).comp g).f (n + 1) x) = 0 := rfl
    rw [h0] at this
    exact neg_add_eq_zero.1 this.symm
  refine ⟨⟨ψ, allDeg fun n x => ?_⟩, ?_⟩
  · rw [hψ, hψ]; exact e1 n x
  · refine (mkK_eq.2 ⟨fun n => (cSnd u n).comp (H n), fun n x => ?_⟩).symm
    have := congrArg (cSnd u (n + 1)) (hH n x)
    rw [map_add, cSnd_d] at this
    have h0 : cSnd u (n + 1) (((inr u).comp g).f (n + 1) x) = g.f (n + 1) x := rfl
    have h1 : (u.comp ⟨ψ, allDeg fun n x => by rw [hψ, hψ]; exact e1 n x⟩).f (n + 1) x =
        u.f (n + 1) (cFst u n (H n x)) := by
      show u.f (n + 1) (ψ (n + 1) x) = _
      rw [hψ]; rfl
    rw [h1]
    rw [h0] at this
    rw [this]
    simp only [LinearMap.comp_apply]
    abel

theorem cone_reduce {P : CochainComplex R} (g : CochainMap P (coneComplex u))
    (h : ∀ n, P.X (n + 1) →ₗ[R] C.X (n + 1))
    (hh : ∀ n x, cFst u (n + 1) (g.f (n + 1) x) =
      -C.d (n + 1) (h n x) + h (n + 1) (P.d (n + 1) x)) :
    ∃ b : CochainMap P D, mkK ((inr u).comp b) = mkK g := by
  obtain ⟨ψ, hψ⟩ := reidx (A := P.X) (B := D.X) fun n =>
    (cSnd u (n + 1)).comp (g.f (n + 1)) - (u.f (n + 1)).comp (h n)
  have hb : ∀ n x, D.d n (ψ n x) = ψ (n + 1) (P.d n x) := by
    refine allDeg fun n x => ?_
    rw [hψ, hψ]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    have h1 := congrArg (cSnd u (n + 1 + 1)) (g.comm (n + 1) x)
    rw [cSnd_d, hh, map_add, map_neg, ← u.comm] at h1
    rw [← h1, map_sub]
    abel
  refine ⟨⟨ψ, hb⟩, ?_⟩
  refine (mkK_eq.2 ⟨fun n => cPair u n (h n) 0, fun n x => ?_⟩).symm
  refine c_ext u ?_ ?_
  · rw [map_sub, map_add, cFst_d, cFst_pair, cFst_pair, hh]
    have : cFst u (n + 1) (((inr u).comp ⟨ψ, hb⟩).f (n + 1) x) = 0 := rfl
    rw [this, sub_zero]
  · rw [map_sub, map_add, cSnd_d, cSnd_pair, cSnd_pair, cFst_pair]
    have : cSnd u (n + 1) (((inr u).comp ⟨ψ, hb⟩).f (n + 1) x) = ψ (n + 1) x := rfl
    rw [this, hψ]
    simp
end

/-- shifted complex -/
def sh (C : CochainComplex R) : CochainComplex R where
  X n := C.X (n + 1)
  d n := -C.d (n + 1)
  d_comp_d n x := by
    show -C.d (n + 1 + 1) (-C.d (n + 1) x) = 0
    rw [map_neg, C.d_comp_d]; simp

theorem sh_d (C : CochainComplex R) (n : ℤ) (x : C.X (n + 1)) :
    (sh C).d n x = (-C.d (n + 1) x : C.X (n + 1 + 1)) := rfl

/-! Bounded free complexes -/

structure SP (P : CochainComplex R) where
  r : ℤ → ℕ
  b : ∀ n, Module.Basis (Fin (r n)) R (P.X n)
  lo : ℤ
  hi : ℤ
  bd : ∀ n, n < lo ∨ hi < n → ∀ x : P.X n, x = 0

def SP.shift {P : CochainComplex R} (h : SP P) : SP (sh P) where
  r n := h.r (n + 1)
  b n := h.b (n + 1)
  lo := h.lo - 1
  hi := h.hi - 1
  bd n hn := h.bd (n + 1) (by omega)

def Acyclic (E : CochainComplex R) : Prop :=
  ∀ n (x : E.X (n + 1)), E.d (n + 1) x = 0 → ∃ y, E.d n y = x

theorem SP.null {P E : CochainComplex R} (hP : SP P) (hE : Acyclic E) (g : CochainMap P E) :
    mkK g = 0 := by
  have key : ∀ k : ℕ, ∃ s : ∀ n, P.X (n + 1) →ₗ[R] E.X n, ∀ n, hP.hi - k ≤ n → ∀ x,
      g.f (n + 1) x = E.d n (s n x) + s (n + 1) (P.d (n + 1) x) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 0, fun n hn x => ?_⟩
      rw [hP.bd (n + 1) (Or.inr (by push_cast at hn; omega)) x]
      simp
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      set N : ℤ := hP.hi - (k + 1 : ℕ) with hN
      have h1 : ∀ x : P.X (N + 1), ∃ y : E.X N,
          E.d N y = g.f (N + 1) x - s (N + 1) (P.d (N + 1) x) := by
        intro x
        refine hE N _ ?_
        have := hs (N + 1) (by rw [hN]; push_cast; omega) (P.d (N + 1) x)
        rw [P.d_comp_d, map_zero, add_zero] at this
        rw [map_sub, g.comm, this, sub_self]
      choose y hy using fun i => h1 (hP.b (N + 1) i)
      let t : P.X (N + 1) →ₗ[R] E.X N := (hP.b (N + 1)).constr R y
      have ht : ∀ x, E.d N (t x) = g.f (N + 1) x - s (N + 1) (P.d (N + 1) x) := by
        intro x
        have : (E.d N).comp t = g.f (N + 1) - (s (N + 1)).comp (P.d (N + 1)) := by
          refine (hP.b (N + 1)).ext fun i => ?_
          rw [LinearMap.comp_apply, Module.Basis.constr_basis, hy]; rfl
        exact LinearMap.congr_fun this x
      refine ⟨Function.update s N t, fun n hn x => ?_⟩
      rcases eq_or_lt_of_le hn with h | h
      · subst h
        rw [Function.update_self, Function.update_of_ne (by omega), ht, sub_add_cancel]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hs n (by rw [hN] at h; push_cast at h; omega) x
  obtain ⟨s, hs⟩ := key (hP.hi - hP.lo + 2).toNat
  refine mkK_zero_iff.2 ⟨s, fun n x => ?_⟩
  by_cases hn : hP.hi - ((hP.hi - hP.lo + 2).toNat : ℤ) ≤ n
  · exact hs n hn x
  · rw [hP.bd (n + 1) (Or.inl (by omega)) x]; simp

theorem cone_acyclic {C D : CochainComplex R} (f : CochainMap C D) (hf : IsQuasiIso f) :
    Acyclic (coneComplex f) := by
  intro n z hz
  have h1 := congrArg (cFst f (n + 1 + 1)) hz
  have h2 := congrArg (cSnd f (n + 1 + 1)) hz
  rw [cFst_d, map_zero, neg_eq_zero] at h1
  rw [cSnd_d, map_zero] at h2
  obtain ⟨c, hc⟩ := (hf (n + 1)).1 (cFst f (n + 1) z) h1 ⟨-cSnd f (n + 1) z, by
    rw [map_neg]; exact neg_eq_of_add_eq_zero_left h2⟩
  obtain ⟨x, hx, w, hw⟩ := (hf n).2 (cSnd f (n + 1) z + f.f (n + 1) c) (by
    rw [map_add, f.comm, hc]; exact (add_comm _ _).trans h2)
  refine ⟨((x - c, -w) : C.X (n + 1) × D.X n), c_ext f ?_ ?_⟩
  · show -C.d (n + 1) (x - c) = _
    rw [map_sub, hx, hc, zero_sub, neg_neg]
  · show f.f (n + 1) (x - c) + D.d n (-w) = _
    rw [map_neg, ← hw, map_sub]
    abel

theorem SP.kproj {P : CochainComplex R} (hP : SP P) {C D : CochainComplex R} (f : CochainMap C D)
    (hf : IsQuasiIso f) : Function.Bijective (postcompK P f) := by
  have hE := cone_acyclic f hf
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨k, rfl⟩ := mkK_surj z
    rw [post_mk] at hz
    obtain ⟨h, hh⟩ := mkK_zero_iff.1 hz
    let K : CochainMap (sh P) (coneComplex f) :=
      { f := fun n => cPair (M := P.X (n + 1)) f n (k.f (n + 1)) (-h n)
        comm := fun n x => by
          refine c_ext f ?_ ?_
          · show -C.d (n + 1) (k.f (n + 1) x) = k.f (n + 1 + 1) (-P.d (n + 1) x)
            exact (congrArg Neg.neg (k.comm (n + 1) x)).trans
              (map_neg (k.f (n + 1 + 1)) (P.d (n + 1) x)).symm
          · show f.f (n + 1) (k.f (n + 1) x) + D.d n (-h n x) = -h (n + 1) (-P.d (n + 1) x)
            have : f.f (n + 1) (k.f (n + 1) x) = _ := hh n x
            rw [this, map_neg, map_neg]; abel }
    obtain ⟨H, hH⟩ := mkK_zero_iff.1 (hP.shift.null hE K)
    obtain ⟨ψ, hψ⟩ := reidx (A := fun n => P.X (n + 1)) (B := C.X)
      (fun n => (-((cFst f n).comp (H n)) : P.X (n + 1 + 1) →ₗ[R] C.X (n + 1)))
    refine mkK_zero_iff.2 ⟨ψ, allDeg fun n x => ?_⟩
    rw [hψ, hψ]
    have h1 := congrArg (cFst f (n + 1)) (hH n x)
    rw [map_add, cFst_d] at h1
    have h2 : k.f (n + 1 + 1) x = -C.d (n + 1) (cFst f n (H n x)) +
      cFst f (n + 1) (H (n + 1) (-P.d (n + 1 + 1) x : P.X (n + 1 + 1 + 1))) := h1
    rw [h2]
    show _ = C.d (n + 1) (-(cFst f n (H n x))) +
      -(cFst f (n + 1) (H (n + 1) (P.d (n + 1 + 1) x)))
    have h3 : cFst f (n + 1) (H (n + 1) (-P.d (n + 1 + 1) x : P.X (n + 1 + 1 + 1))) =
        -(cFst f (n + 1) (H (n + 1) (P.d (n + 1 + 1) x))) :=
      map_neg ((cFst f (n + 1)).comp (H (n + 1))) (P.d (n + 1 + 1) x)
    rw [h3, map_neg]
  · intro z
    obtain ⟨g, rfl⟩ := mkK_surj z
    obtain ⟨p, hp⟩ := cone_lift f g (hP.null hE _)
    exact ⟨mkK p, hp⟩

end Hom

section SeqColim
variable {R : Type} [CommRing R]

theorem mapLe_succ (S : SeqSystem R) (k : ℕ) (h : k ≤ k + 1) (n : ℤ) (x : (S.obj k).X n) :
    (S.mapLe h).f n x = (S.step k).f n x := by
  have h1 : ∀ (a : ℕ) (_ : a = 1) (ea : k + a = k + 1),
      (S.step k).f n x = (ea ▸ S.iterStep k a).f n x := by
    intro a ha ea; subst ha; rfl
  exact (h1 (k + 1 - k) (Nat.add_sub_cancel_left k 1) (Nat.add_sub_of_le h)).symm

theorem oms_eq (S : SeqSystem R) (n : ℤ) (a : DirectSumMod R fun k => (S.obj k).X n) :
    (oneMinusShift S).f n a = sig (fun k => (S.step k).f n) a := by
  refine ds_ext fun k => ?_
  cases k with
  | zero => exact (sig_val_zero _ a).symm
  | succ k => exact (sig_val_succ (fun k => (S.step k).f n) a k).symm

variable (M : DirectedModSystem R ℕ) (st : ∀ k, M.obj k →ₗ[R] M.obj (k + 1))
  (hst : ∀ k x, M.map (Nat.le_succ k) x = st k x)

include hst in
theorem move {m N : ℕ} (h : m ≤ N) (x : M.obj m) :
    (directSumSingle m x - directSumSingle N (M.map h x) : DirectSumMod R M.obj) ∈
      LinearMap.range (sig st) := by
  induction N, h using Nat.le_induction with
  | base => rw [M.map_id, sub_self]; exact Submodule.zero_mem _
  | succ N h ih =>
    have e : M.map (le_trans h (Nat.le_succ N)) x = st N (M.map h x) := by
      rw [M.map_comp h (Nat.le_succ N), hst]
    have h2 := Submodule.add_mem _ ih ⟨directSumSingle N (M.map h x), rfl⟩
    rw [sig_single, ← e, sub_add_sub_cancel] at h2
    exact h2

include hst in
theorem ker_lift (a : DirectSumMod R M.obj) (h : directSumLift (cmk M) a = 0) :
    ∃ r, sig st r = a := by
  classical
  obtain ⟨s, hs⟩ := a.finite_support
  obtain ⟨N, hN⟩ := Finset.exists_le s
  let y : M.obj N := ∑ i ∈ s, if h : i ≤ N then M.map h (a.val i) else 0
  have h1 : a - directSumSingle N y ∈ LinearMap.range (sig st) := by
    have : a - directSumSingle N y = ∑ i ∈ s, (directSumSingle i (a.val i) -
        directSumSingle N (if h : i ≤ N then M.map h (a.val i) else 0)) := by
      rw [Finset.sum_sub_distrib, ← eq_sum_single a hs, ← map_sum]
    rw [this]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [dif_pos (hN i hi)]
    exact move M st hst _ _
  have h2 : cmk M N y = 0 := by
    obtain ⟨r, hr⟩ := h1
    have := lift_sig st (cmk M) (fun k x => by rw [← hst, cmk_map]) r
    rw [hr, map_sub, h, lift_single, zero_sub, neg_eq_zero] at this
    exact this
  obtain ⟨k, hk, h3⟩ := cmk_zero M h2
  have h4 := move M st hst hk y
  rw [h3, map_zero, sub_zero] at h4
  have h5 := Submodule.add_mem _ h1 h4
  rw [sub_add_cancel] at h5
  exact h5

end SeqColim

section Parts
variable {R : Type} [CommRing R]

/-! Part 3 -/

/-- the degreewise map from the sum to the colimit -/
noncomputable def Lf (S : SeqSystem R) (n : ℤ) : (directSumComplex S.obj).X n →ₗ[R]
    (filteredColimitComplex (seqToDirected S)).X n :=
  directSumLift (cmk ((seqToDirected S).degSystem n))

theorem tc_apply (S : SeqSystem R) (n : ℤ) (p : (telescopeComplex S).X n) :
    (telToColim S).f n p = Lf S n (cSnd (oneMinusShift S) n p) := rfl

theorem Lf_single (S : SeqSystem R) (n : ℤ) (k : ℕ) (x : (S.obj k).X n) :
    Lf S n (directSumSingle (A := fun k => (S.obj k).X n) k x) =
      cmk ((seqToDirected S).degSystem n) k x :=
  lift_single (cmk ((seqToDirected S).degSystem n)) k x

theorem Lf_d (S : SeqSystem R) (n : ℤ) (a : (directSumComplex S.obj).X n) :
    (filteredColimitComplex (seqToDirected S)).d n (Lf S n a) =
      Lf S (n + 1) ((directSumComplex S.obj).d n a) := by
  have h := (telToColim S).comm n ((inr (oneMinusShift S)).f n a)
  rw [(inr (oneMinusShift S)).comm n a] at h
  exact h

theorem Lf_ker (S : SeqSystem R) (n : ℤ) (a : (directSumComplex S.obj).X n) (h : Lf S n a = 0) :
    ∃ r, (oneMinusShift S).f n r = a := by
  obtain ⟨r, hr⟩ := ker_lift ((seqToDirected S).degSystem n) (fun k => (S.step k).f n)
    (fun k x => mapLe_succ S k _ n x) a h
  exact ⟨r, (oms_eq S n r).trans hr⟩

theorem oms_inj (S : SeqSystem R) (n : ℤ) (a : (directSumComplex S.obj).X n)
    (h : (oneMinusShift S).f n a = 0) : a = 0 :=
  sig_inj (fun k => (S.step k).f n) a ((oms_eq S n a).symm.trans h)

theorem part3 (S : SeqSystem R) : IsQuasiIso (telToColim S) := by
  intro n
  constructor
  · rintro x hx ⟨w, hw⟩
    have h1 := congrArg (cSnd (oneMinusShift S) (n + 1 + 1)) hx
    rw [cSnd_d, map_zero] at h1
    obtain ⟨k, w0, rfl⟩ := cmk_surj ((seqToDirected S).degSystem n) w
    let q : (directSumComplex S.obj).X n := directSumSingle (A := fun k => (S.obj k).X n) k w0
    have hq : Lf S n q = cmk ((seqToDirected S).degSystem n) k w0 := Lf_single S n k w0
    have h2 : Lf S (n + 1) (cSnd (oneMinusShift S) (n + 1) x - (directSumComplex S.obj).d n q) =
        0 := by
      rw [map_sub, ← Lf_d, hq, sub_eq_zero, ← tc_apply]
      exact hw.symm
    obtain ⟨r, hr⟩ := Lf_ker S (n + 1) _ h2
    refine ⟨((r, q) : (directSumComplex S.obj).X (n + 1) × (directSumComplex S.obj).X n),
      c_ext _ ?_ ?_⟩
    · show -(directSumComplex S.obj).d (n + 1) r = _
      refine sub_eq_zero.1 (oms_inj S _ _ ?_)
      rw [map_sub, map_neg, ← (oneMinusShift S).comm, hr, map_sub,
        (directSumComplex S.obj).d_comp_d, sub_zero, sub_eq_zero]
      exact (eq_neg_of_add_eq_zero_left h1).symm
    · show (oneMinusShift S).f (n + 1) r + (directSumComplex S.obj).d n q = _
      rw [hr, sub_add_cancel]
  · intro z hz
    obtain ⟨k, z0, rfl⟩ := cmk_surj ((seqToDirected S).degSystem (n + 1)) z
    let q : (directSumComplex S.obj).X (n + 1) :=
      directSumSingle (A := fun k => (S.obj k).X (n + 1)) k z0
    have hq : Lf S (n + 1) q = cmk ((seqToDirected S).degSystem (n + 1)) k z0 :=
      Lf_single S (n + 1) k z0
    obtain ⟨r, hr⟩ := Lf_ker S (n + 1 + 1) ((directSumComplex S.obj).d (n + 1) q) (by
      rw [← Lf_d, hq]; exact hz)
    refine ⟨((-r, q) : (directSumComplex S.obj).X (n + 1 + 1) × (directSumComplex S.obj).X (n + 1)),
      c_ext _ ?_ ?_, 0, ?_⟩
    · show -(directSumComplex S.obj).d (n + 1 + 1) (-r) = 0
      rw [map_neg, neg_neg]
      refine oms_inj S _ _ ?_
      rw [← (oneMinusShift S).comm, hr, (directSumComplex S.obj).d_comp_d]
    · show (oneMinusShift S).f (n + 1 + 1) (-r) + (directSumComplex S.obj).d (n + 1) q = 0
      rw [map_neg, hr, neg_add_cancel]
    · exact (sub_eq_zero.2 hq).trans (map_zero _).symm

/-! Part 2 -/

theorem part2 {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D E : DirectedSystem R I} (α : DirectedSystemMap D E) (h : ∀ i, IsQuasiIso (α.map i)) :
    IsQuasiIso (colimitMap α) := by
  intro n
  constructor
  · rintro x hx ⟨w, hw⟩
    obtain ⟨i, x0, rfl⟩ := cmk_surj (D.degSystem (n + 1)) x
    obtain ⟨j, w0, rfl⟩ := cmk_surj (E.degSystem n) w
    obtain ⟨k, hik, h1⟩ := cmk_zero_ge (D.degSystem (n + 1 + 1))
      (x := (D.obj i).d (n + 1) x0) hx
    obtain ⟨k', hjk', hik', h2⟩ : ∃ (k : I) (hjk : j ≤ k) (hik : i ≤ k),
        (E.map hjk).f (n + 1) ((E.obj j).d n w0) =
          (E.map hik).f (n + 1) ((α.map i).f (n + 1) x0) := Quotient.exact hw
    obtain ⟨m, hkm, hkm'⟩ := directed_of (· ≤ ·) k k'
    have him := le_trans hik hkm
    have hjm := le_trans hjk' hkm'
    obtain ⟨y, hy⟩ := (h m n).1 ((D.map him).f (n + 1) x0)
      (by rw [(D.map him).comm]; exact h1 m hkm him) ⟨(E.map hjm).f n w0, by
        rw [(E.map hjm).comm, E.map_comp hjk' hkm', h2, ← E.map_comp, α.comm]⟩
    refine ⟨cmk (D.degSystem n) m y, ?_⟩
    show cmk (D.degSystem (n + 1)) m ((D.obj m).d n y) = _
    rw [hy]
    exact cmk_map (D.degSystem (n + 1)) him x0
  · intro z hz
    obtain ⟨j, z0, rfl⟩ := cmk_surj (E.degSystem (n + 1)) z
    obtain ⟨k, hjk, h1⟩ := cmk_zero (E.degSystem (n + 1 + 1))
      (x := (E.obj j).d (n + 1) z0) hz
    obtain ⟨x, hx, w, hw⟩ := (h k n).2 ((E.map hjk).f (n + 1) z0)
      (by rw [(E.map hjk).comm]; exact h1)
    refine ⟨cmk (D.degSystem (n + 1)) k x, ?_, cmk (E.degSystem n) k w, ?_⟩
    · show cmk (D.degSystem (n + 1 + 1)) k ((D.obj k).d (n + 1) x) = _
      rw [hx, map_zero]; rfl
    · show cmk (E.degSystem (n + 1)) k ((α.map k).f (n + 1) x) - _ =
        cmk (E.degSystem (n + 1)) k ((E.obj k).d n w)
      rw [← hw, map_sub]
      congr 1
      exact (cmk_map (E.degSystem (n + 1)) hjk z0).symm

/-! Sums -/

/-- projection to a summand -/
def pr {I : Type} (F : I → CochainComplex R) (i : I) : CochainMap (directSumComplex F) (F i) where
  f n := ev (A := fun i => (F i).X n) i
  comm _ _ := rfl

theorem dsHom_single {I : Type} (P : CochainComplex R) (F : I → CochainComplex R) (i : I)
    (f : CochainMap P (F i)) :
    directSumHomMap P F (directSumSingle i (mkK f)) = mkK ((directSumInl F i).comp f) :=
  lift_single _ i _

theorem dsHom_inj {I : Type} (P : CochainComplex R) (F : I → CochainComplex R) :
    Function.Injective (directSumHomMap P F) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  refine ds_ext fun j => ?_
  have : ∀ c, postcompK P (pr F j) (directSumHomMap P F c) = ev j c := by
    refine hom_ext (φ := (postcompK P (pr F j)).comp (directSumHomMap P F)) (ψ := ev j)
      fun i z => ?_
    obtain ⟨f, rfl⟩ := mkK_surj z
    rw [LinearMap.comp_apply, dsHom_single, post_mk, ev_apply']
    by_cases h : j = i
    · subst h
      rw [single_same]
      exact mkK_congr fun n x => single_same (R := R) (A := fun i => (F i).X n) j (f.f n x)
    · rw [single_ne h]
      exact mkK_congr (g := CochainMap.zero _ _) fun n x =>
        single_ne (R := R) (A := fun i => (F i).X n) h (f.f n x)
  have h2 := this c
  rw [hc, map_zero] at h2
  exact h2.symm

theorem dsHom_range {I : Type} (P : CochainComplex R) (F : I → CochainComplex R)
    (g : CochainMap P (directSumComplex F)) (s : Finset I)
    (hs : ∀ n x i, i ∉ s → (pr F i).f n (g.f n x) = 0) :
    ∃ c, directSumHomMap P F c = mkK g := by
  refine ⟨∑ i ∈ s, directSumSingle i (mkK ((pr F i).comp g)), ?_⟩
  rw [map_sum]
  simp only [dsHom_single]
  rw [← mkK_sum]
  refine mkK_congr fun n x => ?_
  refine Eq.trans ?_ (eq_sum_single (R := R) (A := fun i => (F i).X n) (s := s) (g.f n x)
    (hs n x)).symm
  exact LinearMap.sum_apply _ _ _

theorem part4b {I : Type} {P : CochainComplex R} (hP : SP P) (F : I → CochainComplex R) :
    Function.Bijective (directSumHomMap P F) := by
  refine ⟨dsHom_inj P F, fun z => ?_⟩
  obtain ⟨g, rfl⟩ := mkK_surj z
  classical
  obtain ⟨s, -, hs⟩ := uniform (I := Finset I)
    (Q := fun n s => ∀ x i, i ∉ s → (pr F i).f n (g.f n x) = 0)
    (fun n i j hij h x k hk => h x k fun hk' => hk (Finset.mem_of_subset hij hk'))
    (by
      intro n
      choose f hf using fun j => (g.f n (hP.b n j)).finite_support
      obtain ⟨s, hs⟩ := Finite.exists_le f
      refine ⟨s, fun x i hi => ?_⟩
      have : (ev (A := fun i => (F i).X n) i).comp (g.f n) = 0 := by
        refine (hP.b n).ext fun j => ?_
        exact hf j i fun h => hi (Finset.mem_of_subset (hs j) h)
      exact LinearMap.congr_fun this x)
    hP.lo hP.hi ∅ (fun n hn x i _ => by rw [hP.bd n hn x, map_zero, map_zero])
  exact dsHom_range P F g s hs

/-! Filtered colimits -/

theorem part4c {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {P : CochainComplex R} (hP : SP P) (D : DirectedSystem R I) :
    Function.Bijective (colimitHomMap P D) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨i, z, rfl⟩ := cmk_surj _ z
    obtain ⟨f, rfl⟩ : ∃ f : CochainMap P (D.obj i), mkK f = z := mkK_surj z
    obtain ⟨h, hh⟩ := mkK_zero_iff.1
      (show mkK ((colimitInl D i).comp f) = 0 from hz)
    obtain ⟨j, hij, ψ, hψ⟩ := stage_lift (A := fun n => P.X (n + 1)) hP.shift.b hP.shift.lo
      hP.shift.hi hP.shift.bd D.degSystem h i
    obtain ⟨k, hjk, hk⟩ := stage_zero (A := fun n => P.X (n + 1)) hP.shift.b hP.shift.lo
      hP.shift.hi hP.shift.bd (fun n => D.degSystem (n + 1)) j
      (fun n => ((D.map hij).f (n + 1)).comp (f.f (n + 1)) - ((D.obj j).d n).comp (ψ n) -
        (ψ (n + 1)).comp (P.d (n + 1)))
      (by
        intro n x
        have h1 := hh n x
        have e1 := congrArg ((filteredColimitComplex D).d n) (hψ n x)
        have e2 := hψ (n + 1) (P.d (n + 1) x)
        have h2 : cmk (D.degSystem (n + 1)) j ((D.map hij).f (n + 1) (f.f (n + 1) x)) =
          cmk (D.degSystem (n + 1)) i (f.f (n + 1) x) := cmk_map (D.degSystem (n + 1)) hij _
        rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, sub_sub, sub_eq_zero]
        exact h2.trans (h1.trans (congrArg₂ (· + ·) e1.symm e2.symm)))
    refine (cmk_map (homDirectedSystem P D) (le_trans hij hjk) (mkK f)).symm.trans ?_
    have : (homDirectedSystem P D).map (le_trans hij hjk) (mkK f) = 0 := by
      refine (mkK_zero_iff (f := (D.map (le_trans hij hjk)).comp f)).2
        ⟨fun n => ((D.map hjk).f n).comp (ψ n), fun n x => ?_⟩
      have h1 : (D.map hjk).f (n + 1) ((D.map hij).f (n + 1) (f.f (n + 1) x) -
        (D.obj j).d n (ψ n x) - ψ (n + 1) (P.d (n + 1) x)) = 0 := hk n x
      rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h1
      show (D.map (le_trans hij hjk)).f (n + 1) (f.f (n + 1) x) = _
      rw [D.map_comp hij hjk, h1, LinearMap.comp_apply, LinearMap.comp_apply, (D.map hjk).comm]
    rw [this, map_zero]
  · intro z
    obtain ⟨g, rfl⟩ := mkK_surj z
    obtain ⟨j, -, φ, hφ⟩ := stage_lift hP.b hP.lo hP.hi hP.bd D.degSystem g.f
      (Classical.arbitrary I)
    obtain ⟨k, hjk, hk⟩ := stage_zero hP.b hP.lo hP.hi hP.bd (fun n => D.degSystem (n + 1)) j
      (fun n => ((D.obj j).d n).comp (φ n) - (φ (n + 1)).comp (P.d n))
      (by
        intro n x
        have h1 := g.comm n x
        rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
        exact (congrArg ((filteredColimitComplex D).d n) (hφ n x)).trans
          (h1.trans (hφ (n + 1) _).symm))
    let f : CochainMap P (D.obj k) :=
      { f := fun n => ((D.map hjk).f n).comp (φ n)
        comm := fun n x => by
          have h1 : (D.map hjk).f (n + 1) ((D.obj j).d n (φ n x) - φ (n + 1) (P.d n x)) = 0 :=
            hk n x
          rw [map_sub, sub_eq_zero] at h1
          rw [LinearMap.comp_apply, (D.map hjk).comm, h1]; rfl }
    refine ⟨cmk (homDirectedSystem P D) k (mkK f), ?_⟩
    show mkK ((colimitInl D k).comp f) = mkK g
    refine mkK_congr fun n x => ?_
    exact (cmk_map (D.degSystem n) hjk (φ n x)).trans (hφ n x)

end Parts

section PartOne
variable {R : Type} [CommRing R]

theorem shift_nat (P : CochainComplex R) (S : SeqSystem R)
    (c : DirectSumMod R fun k => HomK P (S.obj k)) :
    postcompK P (oneMinusShift S) (directSumHomMap P S.obj c) =
      directSumHomMap P S.obj (sig (fun k => postcompK P (S.step k)) c) := by
  refine hom_ext (φ := (postcompK P (oneMinusShift S)).comp (directSumHomMap P S.obj))
    (ψ := (directSumHomMap P S.obj).comp (sig fun k => postcompK P (S.step k)))
    (fun k z => ?_) c
  obtain ⟨f, rfl⟩ := mkK_surj z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, dsHom_single, sig_single, map_sub, post_mk,
    post_mk, dsHom_single, dsHom_single, ← mkK_sub]
  refine mkK_congr fun n x => ?_
  refine (oms_eq S n _).trans ((sig_single (fun k => (S.step k).f n) k (f.f n x)).trans ?_)
  exact sub_eq_add_neg _ _

theorem ker_shift (P : CochainComplex R) (S : SeqSystem R)
    (H : Function.Bijective (directSumHomMap P S.obj)) (p : CochainMap P (directSumComplex S.obj))
    (h : mkK ((oneMinusShift S).comp p) = 0) : mkK p = 0 := by
  obtain ⟨c, hc⟩ := H.2 (mkK p)
  rw [← post_mk, ← hc, shift_nat] at h
  have h1 := H.1 (h.trans (map_zero _).symm)
  rw [← hc, sig_inj _ c h1, map_zero]

theorem hom_step (P : CochainComplex R) (S : SeqSystem R) (k : ℕ) (z : HomK P (S.obj k)) :
    (homDirectedSystem P (seqToDirected S)).map (Nat.le_succ k) z =
      postcompK P (S.step k) z := by
  obtain ⟨f, rfl⟩ := mkK_surj z
  exact mkK_congr fun n x => mapLe_succ S k (Nat.le_succ k) n (f.f n x)

theorem cmk_step (P : CochainComplex R) (S : SeqSystem R) (k : ℕ) (z : HomK P (S.obj k)) :
    cmk (homDirectedSystem P (seqToDirected S)) (k + 1) (postcompK P (S.step k) z) =
      cmk (homDirectedSystem P (seqToDirected S)) k z := by
  rw [← hom_step]; exact cmk_map _ _ _

theorem colim_zero (P : CochainComplex R) (S : SeqSystem R)
    (H : Function.Bijective (directSumHomMap P S.obj)) (p : CochainMap P (directSumComplex S.obj))
    (k : ℕ) (f : CochainMap P (S.obj k))
    (h : mkK ((oneMinusShift S).comp p) = mkK ((directSumInl S.obj k).comp f)) :
    cmk (homDirectedSystem P (seqToDirected S)) k (mkK f) = 0 := by
  obtain ⟨c, hc⟩ := H.2 (mkK p)
  rw [← post_mk, ← hc, shift_nat, ← dsHom_single] at h
  have h1 := H.1 h
  have h2 := lift_sig (fun k => postcompK P (S.step k))
    (fun k => cmk (homDirectedSystem P (seqToDirected S)) k) (cmk_step P S) c
  rw [h1] at h2
  exact (lift_single (A := fun k => HomK P (S.obj k))
    (fun k => cmk (homDirectedSystem P (seqToDirected S)) k) k (mkK f)).symm.trans h2

theorem tel_nat (P : CochainComplex R) (S : SeqSystem R)
    (c : DirectSumMod R fun k => HomK P (S.obj k)) :
    postcompK P (inr (oneMinusShift S)) (directSumHomMap P S.obj c) =
      telHomMap P S (directSumLift (A := fun k => HomK P (S.obj k))
        (fun k => cmk (homDirectedSystem P (seqToDirected S)) k) c) := by
  refine hom_ext (φ := (postcompK P (inr (oneMinusShift S))).comp (directSumHomMap P S.obj))
    (ψ := (telHomMap P S).comp (directSumLift (A := fun k => HomK P (S.obj k))
        (fun k => cmk (homDirectedSystem P (seqToDirected S)) k))) (fun k z => ?_) c
  obtain ⟨f, rfl⟩ := mkK_surj z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, dsHom_single]
  refine Eq.trans ?_ (congrArg (telHomMap P S) (lift_single (A := fun k => HomK P (S.obj k))
    (fun k => cmk (homDirectedSystem P (seqToDirected S)) k) k (mkK f))).symm
  exact mkK_congr fun n x => rfl

/-- shifted sequential system -/
def shS (S : SeqSystem R) : SeqSystem R where
  obj k := sh (S.obj k)
  step k :=
    { f := fun n => (S.step k).f (n + 1)
      comm := fun n x => (congrArg Neg.neg ((S.step k).comm (n + 1) x)).trans
        (map_neg ((S.step k).f (n + 1 + 1)) ((S.obj k).d (n + 1) x)).symm }

theorem shS_d (S : SeqSystem R) (n : ℤ) (y : DirectSumMod R fun k => (S.obj k).X (n + 1)) :
    (directSumComplex (shS S).obj).d n y =
      (-(directSumComplex S.obj).d (n + 1) y :
        DirectSumMod R fun k => (S.obj k).X (n + 1 + 1)) := rfl

theorem shS_oms (S : SeqSystem R) (n : ℤ) (y : DirectSumMod R fun k => (S.obj k).X (n + 1)) :
    (oneMinusShift (shS S)).f n y = (oneMinusShift S).f (n + 1) y :=
  ds_ext (R := R) (A := fun k => (S.obj k).X (n + 1)) fun k => by cases k <;> rfl

theorem part1_mp (P : CochainComplex R)
    (H : ∀ F : ℕ → CochainComplex R, Function.Bijective (directSumHomMap P F)) (S : SeqSystem R) :
    Function.Bijective (telHomMap P S) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨k, z, rfl⟩ := cmk_surj _ z
    obtain ⟨f, rfl⟩ : ∃ f : CochainMap P (S.obj k), mkK f = z := mkK_surj z
    have h1 : mkK ((inr (oneMinusShift S)).comp ((directSumInl S.obj k).comp f)) = 0 :=
      (mkK_congr fun n x => rfl).trans hz
    obtain ⟨p, hp⟩ := cone_lift _ _ h1
    exact colim_zero P S (H _) p k f hp
  · intro z
    obtain ⟨g, rfl⟩ := mkK_surj z
    let a : CochainMap P (directSumComplex (shS S).obj) :=
      { f := fun n => (cFst (oneMinusShift S) n).comp (g.f n)
        comm := fun n x => congrArg (cFst (oneMinusShift S) (n + 1)) (g.comm n x) }
    have ha : mkK ((oneMinusShift (shS S)).comp a) = 0 := by
      refine mkK_zero_iff.2 ⟨fun n => (cSnd (oneMinusShift S) (n + 1)).comp (g.f (n + 1)),
        fun n x => ?_⟩
      refine (shS_oms S (n + 1) _).trans ?_
      have h1 := congrArg (cSnd (oneMinusShift S) (n + 1 + 1)) (g.comm (n + 1) x)
      rw [cSnd_d] at h1
      have h2 := eq_sub_of_add_eq h1
      refine h2.trans ((sub_eq_add_neg _ _).trans (add_comm _ _))
    obtain ⟨h, hh⟩ := mkK_zero_iff.1 (ker_shift P (shS S) (H _) a ha)
    obtain ⟨b, hb⟩ := cone_reduce (oneMinusShift S) g h hh
    obtain ⟨c, hc⟩ := (H S.obj).2 (mkK b)
    refine ⟨_, (tel_nat P S c).symm.trans ?_⟩
    rw [hc]; exact hb

/-! The truncated sums -/

def tr (F : ℕ → CochainComplex R) (k : ℕ) (n : ℤ) : Submodule R ((directSumComplex F).X n) where
  carrier := {a | ∀ i, k < i → (pr F i).f n a = 0}
  add_mem' {a b} ha hb i hi := by
    show (pr F i).f n (a + b) = 0
    rw [map_add, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := map_zero _
  smul_mem' r a ha i hi := by
    show (pr F i).f n (r • a) = 0
    rw [map_smul, ha i hi, smul_zero]

def trC (F : ℕ → CochainComplex R) (k : ℕ) : CochainComplex R where
  X n := tr F k n
  d n := ((directSumComplex F).d n).restrict (p := tr F k n) (q := tr F k (n + 1))
    fun x hx i hi => by rw [← (pr F i).comm, hx i hi, map_zero]
  d_comp_d n x := Subtype.ext ((directSumComplex F).d_comp_d n x.val)

def trInc (F : ℕ → CochainComplex R) (k : ℕ) : CochainMap (trC F k) (directSumComplex F) where
  f n := (tr F k n).subtype
  comm _ _ := rfl

def trS (F : ℕ → CochainComplex R) : SeqSystem R where
  obj := trC F
  step k :=
    { f := fun n => Submodule.inclusion (p := tr F k n) (p' := tr F (k + 1) n)
        fun x hx i hi => hx i (by omega)
      comm := fun _ _ => rfl }

noncomputable def trSec (F : ℕ → CochainComplex R) :
    CochainMap (directSumComplex F) (directSumComplex (trS F).obj) where
  f n :=
    { toFun := fun x => ⟨fun k => ⟨(directSumInl F k).f n ((pr F k).f n x), fun i hi =>
          single_ne (R := R) (A := fun i => (F i).X n) (by omega) _⟩, by
        obtain ⟨s, hs⟩ := x.finite_support
        refine ⟨s, fun k hk => Subtype.ext ?_⟩
        have : (pr F k).f n x = 0 := hs k hk
        show (directSumInl F k).f n ((pr F k).f n x) = 0
        rw [this, map_zero]⟩
      map_add' := fun x y => ds_ext fun k => Subtype.ext (by
        show (directSumInl F k).f n ((pr F k).f n (x + y)) =
          (directSumInl F k).f n ((pr F k).f n x) + (directSumInl F k).f n ((pr F k).f n y)
        rw [map_add, map_add])
      map_smul' := fun r x => ds_ext fun k => Subtype.ext (by
        show (directSumInl F k).f n ((pr F k).f n (r • x)) =
          r • (directSumInl F k).f n ((pr F k).f n x)
        rw [map_smul, map_smul]) }
  comm n x := ds_ext fun k => Subtype.ext (by
    show (directSumComplex F).d n ((directSumInl F k).f n ((pr F k).f n x)) =
      (directSumInl F k).f (n + 1) ((pr F k).f (n + 1) ((directSumComplex F).d n x))
    rw [(directSumInl F k).comm, (pr F k).comm])

noncomputable def trL (F : ℕ → CochainComplex R) (n : ℤ) :
    (directSumComplex (trS F).obj).X n →ₗ[R] (directSumComplex F).X n :=
  directSumLift (A := fun k => ((trS F).obj k).X n) fun k => (trInc F k).f n

theorem trL_single (F : ℕ → CochainComplex R) (n : ℤ) (k : ℕ) (x : (trC F k).X n) :
    trL F n (directSumSingle (A := fun k => ((trS F).obj k).X n) k x) = (trInc F k).f n x :=
  lift_single (A := fun k => ((trS F).obj k).X n) (fun k => (trInc F k).f n) k x

theorem trL_oms (F : ℕ → CochainComplex R) (n : ℤ) (a : (directSumComplex (trS F).obj).X n) :
    trL F n ((oneMinusShift (trS F)).f n a) = 0 :=
  (congrArg (trL F n) (oms_eq (trS F) n a)).trans
    (lift_sig (A := fun k => ((trS F).obj k).X n) (fun k => ((trS F).step k).f n)
      (fun k => (trInc F k).f n) (fun _ _ => rfl) a)

theorem trL_d (F : ℕ → CochainComplex R) (n : ℤ) (a : (directSumComplex (trS F).obj).X n) :
    (directSumComplex F).d n (trL F n a) =
      trL F (n + 1) ((directSumComplex (trS F).obj).d n a) := by
  refine hom_ext (A := fun k => ((trS F).obj k).X n) (φ := ((directSumComplex F).d n).comp (trL F n))
    (ψ := (trL F (n + 1)).comp ((directSumComplex (trS F).obj).d n)) (fun k x => ?_) a
  refine (congrArg ((directSumComplex F).d n) (trL_single F n k x)).trans ?_
  refine Eq.trans ?_ (congrArg (trL F (n + 1)) ((directSumInl (trS F).obj k).comm n x)).symm
  exact (trL_single F (n + 1) k ((trC F k).d n x)).symm

theorem trL_sec (F : ℕ → CochainComplex R) (n : ℤ) (x : (directSumComplex F).X n) :
    trL F n ((trSec F).f n x) = x := by
  obtain ⟨s, hs⟩ := x.finite_support
  have h0 : ∀ k, k ∉ s → DirectSumMod.val (R := R) (A := fun k => ((trS F).obj k).X n)
      ((trSec F).f n x) k = 0 := by
    intro k hk
    refine Subtype.ext ?_
    exact (congrArg ((directSumInl F k).f n) (show (pr F k).f n x = 0 from hs k hk)).trans
      (map_zero _)
  refine (lift_eq (A := fun k => ((trS F).obj k).X n) (fun k => (trInc F k).f n)
    ((trSec F).f n x) h0).trans ?_
  refine Eq.trans ?_ (eq_sum_single (R := R) (A := fun k => (F k).X n) x hs).symm
  exact Finset.sum_congr rfl fun k _ => rfl

noncomputable def trDesc (F : ℕ → CochainComplex R) :
    CochainMap (telescopeComplex (trS F)) (directSumComplex F) where
  f n := (trL F n).comp (cSnd (oneMinusShift (trS F)) n)
  comm n x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cSnd_d, map_add, trL_oms, zero_add, trL_d]

theorem part1_mpr (P : CochainComplex R)
    (H : ∀ S : SeqSystem R, Function.Bijective (telHomMap P S)) (F : ℕ → CochainComplex R) :
    Function.Bijective (directSumHomMap P F) := by
  refine ⟨dsHom_inj P F, fun z => ?_⟩
  obtain ⟨g, rfl⟩ := mkK_surj z
  obtain ⟨z, hz⟩ := (H (trS F)).2 (mkK ((inr (oneMinusShift (trS F))).comp ((trSec F).comp g)))
  obtain ⟨k, z, rfl⟩ := cmk_surj _ z
  obtain ⟨f, rfl⟩ : ∃ f : CochainMap P (trC F k), mkK f = z := mkK_surj z
  have h1 : mkK ((telInl (trS F) k).comp f) =
      mkK ((inr (oneMinusShift (trS F))).comp ((trSec F).comp g)) := hz
  have h2 := congrArg (postcompK P (trDesc F)) h1
  rw [post_mk, post_mk] at h2
  have h3 : mkK ((trDesc F).comp ((inr (oneMinusShift (trS F))).comp ((trSec F).comp g))) =
      mkK g := mkK_congr fun n x => trL_sec F n (g.f n x)
  have h4 : mkK ((trDesc F).comp ((telInl (trS F) k).comp f)) = mkK ((trInc F k).comp f) :=
    mkK_congr fun n x => trL_single F n k (f.f n x)
  rw [← h3, ← h2, h4]
  refine dsHom_range P F _ (Finset.range (k + 1)) fun n x i hi => ?_
  rw [Finset.mem_range] at hi
  exact (f.f n x).2 i (by omega)

end PartOne

noncomputable def perfSP {R : Type} [CommRing R] (P : StrictPerfect R) : SP P.toCochainComplex where
  r := P.rank
  b n := Pi.basisFun R (Fin (P.rank n))
  lo := P.lo
  hi := P.hi
  bd n hn x := by
    funext i
    have := P.rank_eq_zero n hn
    exact absurd i.2 (by omega)

end X411B

open X411B in
theorem OMA.solution : type_of% @OMA.S_mo_110101.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ P
    exact ⟨part1_mp P, part1_mpr P⟩
  · intro R _ I _ _ _ D E α h
    exact part2 α h
  · intro R _ S
    exact part3 S
  · intro R _ P
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C D f hf
      exact (perfSP P).kproj f hf
    · intro I F
      exact part4b (perfSP P) F
    · intro I _ _ _ D
      exact part4c (perfSP P) D
    · intro S
      exact (perfSP P).kproj _ (part3 S)

import OMAStatements.S_mo_207383
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_207383 Topology

lemma tripleMap_comp {A B C : Type} (g : B → C) (f : A → B) (z : Bar3 A) :
    tripleMap g (tripleMap f z) = tripleMap (fun x => g (f x)) z := by
  unfold tripleMap
  rw [← FreeAbelianGroup.map_comp_apply]
  rfl

lemma general : generalCriterion := by
  intro n R hR z M X _ _ _ π hπ hT φ
  constructor
  · rintro ⟨w, v, hrel, hinv, hab, hsign⟩
    let F : PresentedGroup R →* PresentedGroup R :=
      PresentedGroup.toGroup (f := fun i => PresentedGroup.mk R (w i)) (fun r hr => (hrel r hr).1)
    let H : PresentedGroup R →* PresentedGroup R :=
      PresentedGroup.toGroup (f := fun i => PresentedGroup.mk R (v i)) (fun r hr => (hrel r hr).2)
    have hF : ∀ x : Word n, F (PresentedGroup.mk R x) = subWords R w x := fun x => rfl
    have hH : ∀ x : Word n, H (PresentedGroup.mk R x) = subWords R v x := fun x => rfl
    have hFi : ∀ i, F (PresentedGroup.of i) = PresentedGroup.mk R (w i) := fun i =>
      PresentedGroup.toGroup.of _
    have hHi : ∀ i, H (PresentedGroup.of i) = PresentedGroup.mk R (v i) := fun i =>
      PresentedGroup.toGroup.of _
    have h1 : H.comp F = MonoidHom.id _ := PresentedGroup.ext (fun i => by
      rw [MonoidHom.comp_apply, hFi, hH, (hinv i).1]; rfl)
    have h2 : F.comp H = MonoidHom.id _ := PresentedGroup.ext (fun i => by
      rw [MonoidHom.comp_apply, hHi, hF, (hinv i).2]; rfl)
    let β : PresentedGroup R ≃* PresentedGroup R := MonoidHom.toMulEquiv F H h1 h2
    refine ⟨β, ?_, (hT β).2 ?_⟩
    · have h3 : (Abelianization.of.comp F) = φ.toMonoidHom.comp Abelianization.of :=
        PresentedGroup.ext (fun i => by
          rw [MonoidHom.comp_apply, hFi, hab]; rfl)
      exact fun g => DFunLike.congr_fun h3 g
    · rw [tripleMap_comp]
      exact hsign
  · rintro ⟨β, hm, ha⟩
    choose w hw using fun i => PresentedGroup.mk_surjective R (β (PresentedGroup.of i))
    choose v hv using fun i => PresentedGroup.mk_surjective R (β.symm (PresentedGroup.of i))
    have hW : ∀ x, subWords R w x = β (PresentedGroup.mk R x) := by
      have : subWords R w = β.toMonoidHom.comp (PresentedGroup.mk R) :=
        FreeGroup.ext_hom _ _ (fun i => by
          unfold subWords; rw [FreeGroup.lift_apply_of, hw]; rfl)
      exact fun x => DFunLike.congr_fun this x
    have hV : ∀ x, subWords R v x = β.symm (PresentedGroup.mk R x) := by
      have : subWords R v = β.symm.toMonoidHom.comp (PresentedGroup.mk R) :=
        FreeGroup.ext_hom _ _ (fun i => by
          unfold subWords; rw [FreeGroup.lift_apply_of, hv]; rfl)
      exact fun x => DFunLike.congr_fun this x
    refine ⟨w, v, fun r hr => ?_, fun i => ⟨?_, ?_⟩, fun i => ?_, ?_⟩
    · have : PresentedGroup.mk R r = 1 := PresentedGroup.one_of_mem hr
      rw [hW, hV, this]; simp
    · rw [hV, hw]; simp
    · rw [hW, hv]; simp
    · rw [hw]; exact hm _
    · have := (hT β).1 ha
      rw [tripleMap_comp] at this
      have e : (fun x => subWords R w x) = fun x => β (PresentedGroup.mk R x) := funext hW
      change upToSign (tripleMap (fun x => subWords R w x) z) _
      rw [e]; exact this

def PP {G : Type} [Group G] (q : G → G) (u : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => PP q u k * q ((u k)⁻¹ * u (k+1))

section
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]

lemma memB {p : X} {r : ℝ} {g : G} : g ∈ band G p r ↔ dist p (g • p) ≤ r := Iff.rfl

variable [IsIsometricSMul G X]

lemma len (p : X) (a b : G) : dist p ((a⁻¹ * b) • p) = dist (a • p) (b • p) := by
  rw [← dist_smul a p, smul_smul]; simp

lemma split {p : X} {D : ℝ} (hg : Geometry G p D) (s : G) : ∃ a b : G, a * b = s ∧
    dist p (a • p) ≤ dist p (s • p) / 2 + D ∧ dist p (b • p) ≤ dist p (s • p) / 2 + D := by
  obtain ⟨m, h1, h2⟩ := hg.mid p (s • p)
  obtain ⟨g, h3⟩ := hg.dense m
  refine ⟨g, g⁻¹ * s, by group, ?_, ?_⟩
  · have := dist_triangle p m (g • p)
    rw [dist_comm m] at this; linarith
  · rw [len]
    have := dist_triangle (g • p) m (s • p)
    linarith

lemma gen {p : X} {D : ℝ} (hg : Geometry G p D) :
    Submonoid.closure (band G p (6*D+2)) = ⊤ := by
  have hD := hg.nonneg
  obtain ⟨R⟩ := hg.radial
  choose c hc using hg.dense
  rw [eq_top_iff]
  intro g _
  have key : ∀ k, c (R.proj k (g • p)) ∈ Submonoid.closure (band G p (6*D+2)) := by
    intro k
    induction k with
    | zero =>
      apply Submonoid.subset_closure
      rw [R.start]
      have := hc p
      rw [dist_comm] at this
      exact memB.2 (by linarith)
    | succ k ih =>
      have : c (R.proj (k+1) (g • p)) = c (R.proj k (g • p)) *
        ((c (R.proj k (g • p)))⁻¹ * c (R.proj (k+1) (g • p))) := by group
      rw [this]
      refine mul_mem ih (Submonoid.subset_closure (memB.2 ?_))
      rw [len]
      have h1 := hc (R.proj k (g • p))
      have h2 := hc (R.proj (k+1) (g • p))
      rw [dist_comm] at h2
      have h3 := R.step k (g • p)
      have := dist_triangle4 (c (R.proj k (g • p)) • p) (R.proj k (g • p))
        (R.proj (k+1) (g • p)) (c (R.proj (k+1) (g • p)) • p)
      linarith
  have h := key ⌈dist p (g • p)⌉₊
  rw [R.fix _ _ (Nat.le_ceil _)] at h
  have : g = c (g • p) * ((c (g • p))⁻¹ * g) := by group
  rw [this]
  refine mul_mem h (Submonoid.subset_closure (memB.2 ?_))
  rw [len]
  linarith [hc (g • p)]

lemma extend {p : X} {D : ℝ} (hg : Geometry G p D) (q : G → G)
    (hq : ∀ a b, dist p (a • p) ≤ 6*D+2 → dist p (b • p) ≤ 6*D+2 →
      dist p ((a*b) • p) ≤ 6*D+2 → q a * q b = q (a * b)) :
    ∃ F : G →* G, ∀ s, dist p (s • p) ≤ 6*D+2 → F s = q s := by
  have hD := hg.nonneg
  obtain ⟨R⟩ := hg.radial
  choose c hc using hg.dense
  have hc' : ∀ x, dist x (c x • p) ≤ D := fun x => by rw [dist_comm]; exact hc x
  have q1 : q 1 = 1 := by
    have := hq 1 1 (by simp; linarith) (by simp; linarith) (by simp; linarith)
    simpa using this
  -- composing two short segments
  have tri : ∀ a b d : G, dist (a • p) (b • p) ≤ 6*D+2 → dist (b • p) (d • p) ≤ 6*D+2 →
      dist (a • p) (d • p) ≤ 6*D+2 → q (a⁻¹ * b) * q (b⁻¹ * d) = q (a⁻¹ * d) := by
    intro a b d h1 h2 h3
    have e : a⁻¹ * b * (b⁻¹ * d) = a⁻¹ * d := by group
    rw [hq _ _ (by rwa [len]) (by rwa [len]) (by rwa [e, len]), e]
  have cc : ∀ x y, dist (c x • p) (c y • p) ≤ 2*D + dist x y := fun x y => by
    have := dist_triangle4 (c x • p) x y (c y • p)
    linarith [hc x, hc' y]
  let P : ℕ → X → G := fun k x => PP q (fun j => c (R.proj j x)) k
  have Ps : ∀ k x, P (k+1) x = P k x * q ((c (R.proj k x))⁻¹ * c (R.proj (k+1) x)) :=
    fun k x => rfl
  have Pxy : ∀ x y, dist x y ≤ 4*D+1 → ∀ k,
      P k y = P k x * q ((c (R.proj k x))⁻¹ * c (R.proj k y)) := by
    intro x y hxy k
    induction k with
    | zero => simp [P, PP, R.start, q1]
    | succ k ih =>
      have s1 := R.step k x
      have s2 := R.step k y
      have t1 := (R.contract k x y).trans hxy
      have t2 := (R.contract (k+1) x y).trans hxy
      have t3 := dist_triangle (R.proj k x) (R.proj k y) (R.proj (k+1) y)
      have u1 := cc (R.proj k x) (R.proj k y)
      have u2 := cc (R.proj k y) (R.proj (k+1) y)
      have u3 := cc (R.proj k x) (R.proj (k+1) y)
      have u4 := cc (R.proj k x) (R.proj (k+1) x)
      have u5 := cc (R.proj (k+1) x) (R.proj (k+1) y)
      rw [Ps, Ps, ih, mul_assoc, mul_assoc, tri, tri] <;> linarith
  let Ψ : X → G := fun x => P ⌈dist p x⌉₊ x
  have PΨ : ∀ x k, ⌈dist p x⌉₊ ≤ k → P k x = Ψ x := by
    intro x k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h1 : dist p x ≤ k := Nat.ceil_le.1 hk
      rw [Ps, ih, R.fix k x h1, R.fix (k+1) x (by push_cast; linarith)]
      simp [q1]
  have Ψxy : ∀ x y, dist x y ≤ 4*D+1 → Ψ y = Ψ x * q ((c x)⁻¹ * c y) := by
    intro x y hxy
    have h := Pxy x y hxy (max ⌈dist p x⌉₊ ⌈dist p y⌉₊)
    rwa [PΨ x _ (le_max_left _ _), PΨ y _ (le_max_right _ _),
      R.fix _ x (Nat.ceil_le.1 (le_max_left _ _)),
      R.fix _ y (Nat.ceil_le.1 (le_max_right _ _))] at h
  let E : G → G := fun g => Ψ (g • p) * q ((c (g • p))⁻¹ * g)
  have E1 : ∀ g s, dist p (s • p) ≤ 4*D+1 → E (g * s) = E g * q s := by
    intro g s hs
    have hd : dist (g • p) ((g * s) • p) ≤ 4*D+1 := by rw [← len]; simpa using hs
    have v1 := cc (g • p) ((g*s) • p)
    have v2 := hc (g • p)
    have v3 := hc ((g*s) • p)
    have v4 := dist_triangle (c (g • p) • p) (g • p) ((g*s) • p)
    have e : q s = q (g⁻¹ * (g * s)) := by simp
    change Ψ _ * _ = Ψ _ * _ * _
    rw [Ψxy _ _ hd, mul_assoc, mul_assoc, e, tri, tri] <;> linarith
  have E2 : ∀ g s, dist p (s • p) ≤ 6*D+2 → E (g * s) = E g * q s := by
    intro g s hs
    obtain ⟨a, b, rfl, ha, hb⟩ := split hg s
    rw [← mul_assoc, E1 _ _ (by linarith), E1 _ _ (by linarith), mul_assoc,
      hq _ _ (by linarith) (by linarith) hs]
  let F : G → G := fun g => (E 1)⁻¹ * E g
  have F1 : F 1 = 1 := by simp [F]
  have F2 : ∀ g s, dist p (s • p) ≤ 6*D+2 → F (g * s) = F g * q s := by
    intro g s hs
    change (E 1)⁻¹ * E (g * s) = (E 1)⁻¹ * E g * q s
    rw [E2 g s hs]
    exact (mul_assoc _ _ _).symm
  have F3 : ∀ s, dist p (s • p) ≤ 6*D+2 → F s = q s := by
    intro s hs
    have := F2 1 s hs
    rwa [one_mul, F1, one_mul] at this
  have F4 : ∀ h g, F (g * h) = F g * F h := by
    intro h
    have hh : h ∈ Submonoid.closure (band G p (6*D+2)) := by rw [gen hg]; trivial
    induction hh using Submonoid.closure_induction with
    | mem s hs => intro g; rw [F2 g s hs, F3 s hs]
    | one => intro g; simp [F1]
    | mul a b _ _ ha hb => intro g; rw [← mul_assoc, hb, ha, hb, mul_assoc]
  exact ⟨⟨⟨F, F1⟩, fun a b => F4 b a⟩, F3⟩

lemma extTable {p : X} {D : ℝ} (hg : Geometry G p D) (f : Table G p D) (hf : triangles f) :
    ∃ F : G →* G, ∀ s : ↥(band G p (6*D+2)), F s.val = (f s).val := by
  classical
  obtain ⟨F, hF⟩ := extend hg
    (fun g => if h : g ∈ band G p (6*D+2) then (f ⟨g, h⟩).val else 1) (by
      intro a b ha hb hab
      have ha' : a ∈ band G p (6*D+2) := ha
      have hb' : b ∈ band G p (6*D+2) := hb
      have hab' : a * b ∈ band G p (6*D+2) := hab
      simp only [dif_pos ha', dif_pos hb', dif_pos hab']
      exact hf ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨a * b, hab'⟩ rfl)
  refine ⟨F, fun s => ?_⟩
  rw [hF s.val s.2]
  simp

lemma homExt {N : Type} [Monoid N] {p : X} {D : ℝ} (hg : Geometry G p D) (F H : G →* N)
    (h : ∀ s : ↥(band G p (6*D+2)), F s.val = H s.val) : F = H :=
  MonoidHom.eq_of_eqOn_denseM (gen hg) (fun s hs => h ⟨s, hs⟩)

lemma test_to {p : X} {D : ℝ} (hg : Geometry G p D)
    (φ : Abelianization G ≃* Abelianization G) (h : tableTest p D φ) :
    ∃ β : G ≃* G, marks β φ := by
  obtain ⟨f, h, tf, th, u1, u2, hm⟩ := h
  obtain ⟨F, hF⟩ := extTable hg f tf
  obtain ⟨H, hH⟩ := extTable hg h th
  have h1 : H.comp F = MonoidHom.id _ := homExt hg _ _ (fun s => by
    obtain ⟨a, b, e1, e2⟩ := u1 s
    rw [MonoidHom.comp_apply, hF, e1, map_mul, hH, hH, e2]; rfl)
  have h2 : F.comp H = MonoidHom.id _ := homExt hg _ _ (fun s => by
    obtain ⟨a, b, e1, e2⟩ := u2 s
    rw [MonoidHom.comp_apply, hH, e1, map_mul, hF, hF, e2]; rfl)
  refine ⟨MonoidHom.toMulEquiv F H h1 h2, ?_⟩
  have h3 : (Abelianization.of.comp F) = φ.toMonoidHom.comp Abelianization.of :=
    homExt hg _ _ (fun s => by rw [MonoidHom.comp_apply, hF, hm]; rfl)
  exact fun g => DFunLike.congr_fun h3 g

lemma bound {p : X} {D : ℝ} (β : G ≃* G) (A : X → X) (hi : ∀ x y, dist (A x) (A y) = dist x y)
    (hA : ∀ (g : G) x, A (g • x) = β g • A x) (hp : dist p (A p) ≤ D) (s : G) :
    dist p (β s • p) ≤ dist p (s • p) + 2 * D := by
  have h := dist_triangle4 p (A p) (A (s • p)) (β s • p)
  rw [hi, hA, dist_smul, dist_comm (A p) p] at h
  linarith

lemma to_test {p : X} {D : ℝ} (hg : Geometry G p D)
    (φ : Abelianization G ≃* Abelianization G) (β₀ : G ≃* G) (hm : marks β₀ φ)
    (A : X ≃ᵢ X) (hA : ∀ (g : G) x, A (g • x) = β₀ g • A x) : tableTest p D φ := by
  have hD := hg.nonneg
  obtain ⟨g, hgA⟩ := hg.dense (A p)
  let β : G ≃* G := β₀.trans (MulAut.conj g⁻¹)
  have hβ : ∀ s, β s = g⁻¹ * β₀ s * g := fun s => by simp [β]
  let A' : X ≃ᵢ X := A.trans (IsometryEquiv.constSMul g⁻¹)
  have hA'0 : ∀ x, A' x = g⁻¹ • A x := fun x => rfl
  have hA' : ∀ (s : G) x, A' (s • x) = β s • A' x := by
    intro s x
    rw [hA'0, hA'0, hA, hβ, smul_smul, smul_smul]; simp
  have hp : dist p (A' p) ≤ D := by
    rw [hA'0, ← dist_smul g, smul_smul]; simpa using hgA
  have hAs : ∀ (s : G) x, A'.symm (s • x) = β.symm s • A'.symm x := by
    intro s x
    apply A'.injective
    rw [hA']; simp
  have hps : dist p (A'.symm p) ≤ D := by
    rw [← A'.dist_eq, dist_comm, A'.apply_symm_apply]; exact hp
  have b1 := bound β A' A'.dist_eq hA' hp
  have b2 := bound β.symm A'.symm A'.symm.dist_eq hAs hps
  let f : Table G p D := fun s => ⟨β s.val, memB.2 (by
    have h1 := b1 s.val
    have h2 := memB.1 s.2
    linarith)⟩
  let h : Table G p D := fun s => ⟨β.symm s.val, memB.2 (by
    have h1 := b2 s.val
    have h2 := memB.1 s.2
    linarith)⟩
  refine ⟨f, h, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c e
    simp only [f]; rw [← map_mul, e]
  · intro a b c e
    simp only [h]; rw [← map_mul, e]
  · intro s
    obtain ⟨a, b, e, ha, hb⟩ := split hg (f s).val
    have hs := memB.1 (f s).2
    refine ⟨⟨a, memB.2 (by linarith)⟩, ⟨b, memB.2 (by linarith)⟩, e.symm, ?_⟩
    simp only [h]; rw [← map_mul, e]; simp [f]
  · intro s
    obtain ⟨a, b, e, ha, hb⟩ := split hg (h s).val
    have hs := memB.1 (h s).2
    refine ⟨⟨a, memB.2 (by linarith)⟩, ⟨b, memB.2 (by linarith)⟩, e.symm, ?_⟩
    simp only [f]; rw [← map_mul, e]; simp [h]
  · intro s
    simp only [f]
    rw [hβ, ← hm, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

omit [IsIsometricSMul G X] in
lemma descend {M : Type} [TopologicalSpace M] (π : X → M) (hπ : IsQuotientMap π)
    (ho : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (β : G ≃* G)
    (A : X ≃ᵢ X) (hA : ∀ (g : G) x, A (g • x) = β g • A x) : ∃ e : M ≃ₜ M, lifts π β e := by
  have hAs : ∀ (s : G) x, A.symm (s • x) = β.symm s • A.symm x := by
    intro s x
    apply A.injective
    rw [hA]; simp
  choose σ hσ using hπ.surjective
  have k1 : ∀ x, π (A (σ (π x))) = π (A x) := fun x => by
    obtain ⟨g, hg⟩ := (ho _ _).1 (hσ (π x))
    exact (ho _ _).2 ⟨β g, by rw [← hA, hg]⟩
  have k2 : ∀ x, π (A.symm (σ (π x))) = π (A.symm x) := fun x => by
    obtain ⟨g, hg⟩ := (ho _ _).1 (hσ (π x))
    exact (ho _ _).2 ⟨β.symm g, by rw [← hAs, hg]⟩
  refine ⟨{ toFun := fun m => π (A (σ m)), invFun := fun m => π (A.symm (σ m)),
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ },
          A, A.continuous, fun x => (k1 x).symm, hA⟩
  · intro m
    change π (A.symm (σ (π (A (σ m))))) = m
    rw [k2]; simp [hσ]
  · intro m
    change π (A (σ (π (A.symm (σ m))))) = m
    rw [k1]; simp [hσ]
  · rw [hπ.continuous_iff]
    exact (hπ.continuous.comp A.continuous).congr (fun x => (k1 x).symm)
  · rw [hπ.continuous_iff]
    exact (hπ.continuous.comp A.symm.continuous).congr (fun x => (k2 x).symm)

end

lemma bounded : boundedCriterion := by
  intro G X M _ _ _ _ _ π hπ ho mostow p D hg
  have : Finite ↥(band G p (6*D+2)) := (hg.proper _).to_subtype
  have : Finite ↥(band G p (8*D+2)) := (hg.proper _).to_subtype
  refine ⟨inferInstance, ?_, fun φ => ?_⟩
  · intro f hf
    obtain ⟨F, hF⟩ := extTable hg f hf
    exact ⟨F, hF, fun H hH => homExt hg _ _ (fun s => (hH s).trans (hF s).symm)⟩
  · have back : ∀ β : G ≃* G, marks β φ → tableTest p D φ := fun β hm => by
      obtain ⟨A, hA⟩ := mostow β
      exact to_test hg φ β hm A hA
    have homeo : ∀ β : G ≃* G, ∃ e : M ≃ₜ M, lifts π β e := fun β => by
      obtain ⟨A, hA⟩ := mostow β
      exact descend π hπ ho β A hA
    refine ⟨⟨test_to hg φ, fun ⟨β, hm⟩ => back β hm⟩, ⟨fun h => ?_, fun ⟨β, hm, _⟩ => back β hm⟩,
      ⟨fun h => ?_, fun ⟨β, hm, _⟩ => back β hm⟩⟩
    · obtain ⟨β, hm⟩ := test_to hg φ h
      obtain ⟨e, he⟩ := homeo β
      exact ⟨β, hm, e.toHomotopyEquiv, he⟩
    · obtain ⟨β, hm⟩ := test_to hg φ h
      exact ⟨β, hm, homeo β⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_207383.main := by
  exact ⟨OMA_Helpers.general, OMA_Helpers.bounded⟩

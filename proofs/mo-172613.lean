import OMAStatements.S_mo_172613

open OMA.S_mo_172613
open scoped BigOperators DirectSum
namespace OMA
section
variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
variable (G : ℤ × ℤ → Submodule A T) [GradedAlgebra G]
variable (V : Bool) (m : ℤ)

lemma trans_add (a b : ℤ × ℤ) : transverse V (a + b) = transverse V a + transverse V b := by
  cases V <;> rfl

noncomputable def numeratorProj : T →ₗ[A] T := by
  classical
  exact (DirectSum.toModule A (ℤ × ℤ) T (fun j =>
    if transverse V j = m then (G j).subtype else 0)).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap

lemma numeratorProj_hom {j : ℤ × ℤ} {u : T} (hu : u ∈ G j) :
    numeratorProj G V m u = if transverse V j = m then u else 0 := by
  classical
  simp only [numeratorProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem G hu]
  rw [← DirectSum.lof_eq_of A, DirectSum.toModule_lof]
  split <;> simp_all

lemma numeratorProj_mul {b : ℤ × ℤ} {v : T} (hv : v ∈ G b) (hb : transverse V b = 0)
    (u : T) : numeratorProj G V m (v * u) = v * numeratorProj G V m u := by
  classical
  rw [← DirectSum.sum_support_decompose G u]
  simp only [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hu : (↑(DirectSum.decompose G u j) : T) ∈ G j := Subtype.property _
  rw [numeratorProj_hom G V m (SetLike.mul_mem_graded hv hu), numeratorProj_hom G V m hu,
    trans_add, hb, zero_add]
  split <;> simp_all

variable {S : Submonoid T}

lemma locProj_wd (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    {u u' : T} {v v' : S} (h : Localization.r S (u,v) (u',v')) :
    Localization.mk (numeratorProj G V m u) v = Localization.mk (numeratorProj G V m u') v' := by
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
  obtain ⟨d, hd, hcG⟩ := hS c
  obtain ⟨b, hb, hvG⟩ := hS v
  obtain ⟨b', hb', hv'G⟩ := hS v'
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_iff_exists.mpr
  refine ⟨c, ?_⟩
  have e := congrArg (numeratorProj G V m) hc
  simpa only [numeratorProj_mul G V m hcG hd, numeratorProj_mul G V m hvG hb,
    numeratorProj_mul G V m hv'G hb'] using e

noncomputable def locProj (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b) :
    letI : Module A (Localization S) := Module.compHom _ (algebraMap A T)
    Localization S →ₗ[A] Localization S := by
  letI : Module A (Localization S) := Module.compHom _ (algebraMap A T)
  let f (z : Localization S) := Localization.liftOn z
    (fun u v => Localization.mk (numeratorProj G V m u) v) (fun h => locProj_wd G V m hS h)
  refine { toFun := f, map_add' := ?_, map_smul' := ?_ }
  · intro z z'
    induction z, z' using Localization.induction_on₂ with
    | _ p q =>
      rcases p with ⟨u,v⟩
      rcases q with ⟨u',v'⟩
      simp only [f, Localization.add_mk, Localization.liftOn_mk, map_add]
      obtain ⟨b, hb, hv⟩ := hS v
      obtain ⟨b', hb', hv'⟩ := hS v'
      rw [numeratorProj_mul G V m hv hb, numeratorProj_mul G V m hv' hb']
  · intro a z
    induction z using Localization.induction_on with
    | _ p =>
      rcases p with ⟨u,v⟩
      change f ((algebraMap A T a) • Localization.mk u v) =
        (algebraMap A T a) • f (Localization.mk u v)
      rw [Localization.smul_mk]
      change Localization.mk (numeratorProj G V m ((algebraMap A T a) • u)) v =
        (algebraMap A T a) • Localization.mk (numeratorProj G V m u) v
      rw [Localization.smul_mk]
      simp only [smul_eq_mul, ← Algebra.smul_def, map_smul]

@[simp] lemma locProj_mk (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    (u : T) (v : S) : locProj G V m hS (Localization.mk u v) =
      Localization.mk (numeratorProj G V m u) v := rfl

lemma locProj_smul (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    (a : A) (w : Localization S) :
    locProj G V m hS ((algebraMap A T a) • w) =
      (algebraMap A T a) • locProj G V m hS w := by
  letI : Module A (Localization S) := Module.compHom _ (algebraMap A T)
  exact (locProj G V m hS).map_smul' a w

lemma frac_degree (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    {u : T} {v : S} {b : ℤ × ℤ} (hv : (v : T) ∈ G b) :
    transverse V b = 0 ∨ Localization.mk u v = 0 := by
  classical
  by_cases hb : transverse V b = 0
  · exact Or.inl hb
  right
  obtain ⟨c, hc, hv'⟩ := hS v
  have e : (v : T) = 0 := by
    have e₁ := numeratorProj_hom G V 0 hv'
    rw [if_pos hc, numeratorProj_hom G V 0 hv, if_neg hb] at e₁
    exact e₁.symm
  rw [← Localization.mk_zero v, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨v, by simp [e]⟩

lemma locProj_frac (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    {u : T} {v : S} {a b : ℤ × ℤ} (hu : u ∈ G (a+b)) (hv : (v : T) ∈ G b) :
    locProj G V m hS (Localization.mk u v) =
      if transverse V a = m then Localization.mk u v else 0 := by
  classical
  rcases frac_degree G V hS (u := u) hv with hb | hz
  · rw [locProj_mk, numeratorProj_hom G V m hu, trans_add, hb, add_zero]
    split <;> simp only [Localization.mk_zero]
  · rw [hz, map_zero]
    split <;> rfl

variable {n : ℕ} {x : Fin n → T}

lemma cechDenom_hom (hx : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b) (s : Finset (Fin n))
    (v : cechDenoms x s) : ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b := by
  rcases v with ⟨v,hv⟩
  induction hv using Submonoid.closure_induction with
  | mem z hz =>
    obtain ⟨j, -, rfl⟩ := hz
    exact hx j
  | one => exact ⟨0, by cases V <;> rfl, SetLike.one_mem_graded G⟩
  | mul y z hy hz ihy ihz =>
    obtain ⟨b, hb, hby⟩ := ihy
    obtain ⟨c, hc, hcz⟩ := ihz
    exact ⟨b+c, by rw [trans_add, hb, hc, add_zero], SetLike.mul_mem_graded hby hcz⟩

lemma restrict_mk {s t : Finset (Fin n)} (h : s ⊆ t)
    (u : T) (v : cechDenoms x s) :
    cechRestriction x s t h (Localization.mk u v) =
      Localization.mk u ⟨v, (Submonoid.closure_mono (Set.image_mono h)) v.property⟩ := by
  simp only [Localization.mk_eq_mk']
  change (cechRestriction x s t h).toRingHom _ = _
  unfold cechRestriction
  dsimp only
  rw [IsLocalization.map_mk']
  rfl

abbrev csSingle (x : Fin n → T) (s : Finset (Fin n)) (w : Localization (cechDenoms x s)) :
    CechSpace x := Pi.single (M := fun t => Localization (cechDenoms x t)) s w

variable (hx : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b)

noncomputable def cechProj :
    letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
    CechSpace x →ₗ[A] CechSpace x := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  exact { toFun := fun z s => locProj G V m (cechDenom_hom G V hx s) (z s)
          map_add' := fun a b => funext fun s => (locProj G V m (cechDenom_hom G V hx s)).map_add' (a s) (b s)
          map_smul' := fun a b => funext fun s => locProj_smul G V m (cechDenom_hom G V hx s) a (b s) }

lemma cechProj_single (s : Finset (Fin n)) (w : Localization (cechDenoms x s)) :
    cechProj G V m hx (csSingle x s w) =
      csSingle x s (locProj G V m (cechDenom_hom G V hx s) w) := by
  funext t
  change locProj G V m (cechDenom_hom G V hx t) (csSingle x s w t) = _
  by_cases h : t = s
  · subst t
    simp [csSingle]
  · simp [csSingle, Pi.single_eq_of_ne h]

lemma cech_diff_eval (z : CechSpace x) (s : Finset (Fin n)) :
    cechDifferential x z s = ∑ j ∈ s, (-1 : T) ^ (s.filter fun k => k < j).card •
      cechRestriction x (s.erase j) s (Finset.erase_subset j s) (z (s.erase j)) := by
  simp [cechDifferential]

lemma cechProj_comm (z : CechSpace x) :
    cechProj G V m hx (cechDifferential x z) = cechDifferential x (cechProj G V m hx z) := by
  funext s
  change locProj G V m (cechDenom_hom G V hx s) (cechDifferential x z s) = _
  rw [cech_diff_eval, cech_diff_eval, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  generalize (s.filter fun k => k < j).card = r
  have he : (-1 : T) ^ r = algebraMap A T ((-1 : A) ^ r) := by simp
  rw [he, locProj_smul]
  congr 1
  change locProj G V m (cechDenom_hom G V hx s) (cechRestriction x (s.erase j) s _ (z (s.erase j))) =
    cechRestriction x (s.erase j) s _ (locProj G V m (cechDenom_hom G V hx (s.erase j)) (z (s.erase j)))
  generalize z (s.erase j) = w
  induction w using Localization.induction_on with
  | _ p =>
    rcases p with ⟨u,v⟩
    simp only [restrict_mk, locProj_mk]
    rfl

noncomputable def degreePiece (j : ℕ) (P : ℤ × ℤ → Prop) :
    letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
    Submodule A (CechSpace x) := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  exact Submodule.span A {c | ∃ (s : Finset (Fin n)) (u : T) (v : cechDenoms x s) (a b : ℤ × ℤ),
    s.card = j ∧ u ∈ G (a+b) ∧ (v : T) ∈ G b ∧ P a ∧ c = csSingle x s (Localization.mk u v)}

noncomputable def fullPiece (x : Fin n → T) (j : ℕ) :
    letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
    Submodule A (CechSpace x) := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  exact Submodule.span A {c | ∃ (s : Finset (Fin n)) (w : Localization (cechDenoms x s)),
    s.card = j ∧ c = csSingle x s w}

noncomputable def singleFrac (s : Finset (Fin n)) (v : cechDenoms x s) :
    letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
    T →ₗ[A] CechSpace x := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  exact { toFun := fun u => csSingle x s (Localization.mk u v)
          map_add' := fun u w => by simp only [csSingle, ← Localization.add_mk_self, Pi.single_add]
          map_smul' := fun a u => by
            change csSingle x s (Localization.mk (a • u) v) = (algebraMap A T a) • csSingle x s (Localization.mk u v)
            simp only [csSingle, ← Pi.single_smul, Localization.smul_mk, smul_eq_mul, ← Algebra.smul_def] }

lemma degreePiece_mono (j : ℕ) (P Q : ℤ × ℤ → Prop) (h : ∀ a, P a → Q a) :
    degreePiece (x := x) G j P ≤ degreePiece (x := x) G j Q := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  unfold degreePiece
  apply Submodule.span_mono
  rintro z ⟨s,u,v,a,b,hs,hu,hv,ha,rfl⟩
  exact ⟨s,u,v,a,b,hs,hu,hv,h a ha,rfl⟩

lemma degreePiece_le_full (j : ℕ) (P : ℤ × ℤ → Prop) :
    degreePiece (x := x) G j P ≤ fullPiece (A := A) x j := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  unfold degreePiece fullPiece
  apply Submodule.span_mono
  rintro z ⟨s,u,v,a,b,hs,hu,hv,ha,rfl⟩
  exact ⟨s,_,hs,rfl⟩

lemma full_le_all (hx' : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b)
    (j : ℕ) : fullPiece (A := A) x j ≤ degreePiece G j (fun _ => True) := by
  classical
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  unfold fullPiece
  apply Submodule.span_le.mpr
  rintro z ⟨s,w,hs,rfl⟩
  induction w using Localization.induction_on with
  | _ p =>
    rcases p with ⟨u,v⟩
    obtain ⟨b,hb,hv⟩ := cechDenom_hom G V hx' s v
    change singleFrac (A := A) s v u ∈ degreePiece G j (fun _ => True)
    rw [← DirectSum.sum_support_decompose G u, map_sum]
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.subset_span
    refine ⟨s, ↑(DirectSum.decompose G u a), v, a-b, b, hs, ?_, hv, trivial, rfl⟩
    rw [sub_add_cancel]
    exact Subtype.property _

lemma project_into (j : ℕ) (P Q : ℤ × ℤ → Prop)
    (h : ∀ a, P a → transverse V a = m → Q a) {z : CechSpace x}
    (hz : z ∈ degreePiece G j P) : cechProj G V m hx z ∈ degreePiece G j Q := by
  classical
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  have hh : (degreePiece G j P).map (cechProj G V m hx) ≤ degreePiece G j Q := by
    unfold degreePiece
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro y ⟨w, ⟨s,u,v,a,b,hs,hu,hv,ha,rfl⟩, rfl⟩
    change cechProj G V m hx (csSingle x s (Localization.mk u v)) ∈ degreePiece G j Q
    rw [cechProj_single, locProj_frac G V m _ hu hv]
    split
    · rename_i hm
      exact Submodule.subset_span ⟨s,u,v,a,b,hs,hu,hv,h a ha hm,rfl⟩
    · simpa only [csSingle, Pi.single_zero] using (degreePiece (x := x) G j Q).zero_mem
  exact hh ⟨z,hz,rfl⟩

lemma project_fixed (j : ℕ) (P : ℤ × ℤ → Prop)
    (h : ∀ a, P a → transverse V a = m) {z : CechSpace x}
    (hz : z ∈ degreePiece G j P) : cechProj G V m hx z = z := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  have le : degreePiece G j P ≤ LinearMap.ker (cechProj G V m hx - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro y ⟨s,u,v,a,b,hs,hu,hv,ha,rfl⟩
    change cechProj G V m hx (csSingle x s (Localization.mk u v)) - csSingle x s (Localization.mk u v) = 0
    rw [sub_eq_zero, cechProj_single, locProj_frac G V m _ hu hv, if_pos (h a ha)]
  exact sub_eq_zero.mp (le hz)

lemma degreePiece_neg (hx' : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b)
    (j : ℕ) (k : ℤ × ℤ) (hk : transverse V k < 0)
    (hneg : ∀ p q : ℤ, p < 0 ∨ q < 0 → G (p,q) = ⊥) :
    degreePiece (x := x) G j (fun a => a = k) ≤ ⊥ := by
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  apply Submodule.span_le.mpr
  rintro z ⟨s,u,v,a,b,hs,hu,hv,ha,rfl⟩
  subst a
  have e : Localization.mk u v = 0 := by
    rcases frac_degree G V (cechDenom_hom G V hx' s) (u := u) hv with hb | hz
    · have hkb : transverse V (k+b) < 0 := by rwa [trans_add, hb, add_zero]
      have hg : G (k+b) = ⊥ := by
        apply hneg
        cases V
        · exact Or.inr hkb
        · exact Or.inl hkb
      rw [hg, Submodule.mem_bot] at hu
      rw [hu, Localization.mk_zero]
    · exact hz
  change csSingle x s (Localization.mk u v) ∈ (⊥ : Submodule A (CechSpace x))
  simp [e, csSingle]

end

lemma quotientCompare {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (Zs Z Bs B : Submodule A M) (hZ : Zs = Z)
    (hB : ∀ z : Z, (z : M) ∈ Bs ↔ (z : M) ∈ B) :
    let R := Bs.comap Zs.subtype
    let L := B.comap Z.subtype
    ∃ e : (↥Zs ⧸ R) ≃ₗ[A] (↥Z ⧸ L),
      ∀ z : Zs, ∃ w : Z, (w : M) = (z : M) ∧ e (R.mkQ z) = L.mkQ w := by
  subst Zs
  have h : Bs.comap Z.subtype = B.comap Z.subtype := SetLike.ext hB
  exact ⟨Submodule.quotEquivOfEq _ _ h, fun z => ⟨z,rfl,rfl⟩⟩

section
variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]

lemma compareAxis (G : ℤ × ℤ → Submodule A T) [GradedAlgebra G]
    (hneg : ∀ p q : ℤ, p < 0 ∨ q < 0 → G (p,q) = ⊥)
    (V : Bool) {n : ℕ} (x : Fin n → T) (hx : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b)
    (i : ℕ) (k : ℤ × ℤ) : axisComparison G V x i k := by
  classical
  letI : Module A (CechSpace x) := Module.compHom _ (algebraMap A T)
  let d : CechSpace x →ₗ[A] CechSpace x :=
    { toFun := cechDifferential x
      map_add' := fun a b => (cechDifferential x).map_add a b
      map_smul' := fun a b => (cechDifferential x).map_smul (algebraMap A T a) b }
  let piece := degreePiece (x := x) G
  let slice (j : ℕ) := piece j (fun a => transverse V a = transverse V k)
  let along (j : ℕ) := piece j (fun a => transverse (!V) a = transverse (!V) k)
  let Z := piece i (fun a => a = k) ⊓ d.ker
  let Zs := (slice i ⊓ along i) ⊓ d.ker
  let B := if i = 0 then ⊥ else (fullPiece x (i - 1)).map d
  let Bs := if i = 0 then ⊥ else (slice (i - 1)).map d
  let L := B.comap Z.subtype
  let R := Bs.comap Zs.subtype
  change (∃ e : (↥Zs ⧸ R) ≃ₗ[A] (↥Z ⧸ L),
    ∀ z : Zs, ∃ w : Z, (w : CechSpace x) = (z : CechSpace x) ∧ e (R.mkQ z) = L.mkQ w) ∧
    (transverse V k < 0 → Subsingleton (↥Z ⧸ L))
  have fix (j : ℕ) {z : CechSpace x} (hz : z ∈ slice j) :
      cechProj G V (transverse V k) hx z = z := project_fixed G V _ hx j _ (fun _ h => h) hz
  have hle (j : ℕ) : piece j (fun a => a = k) ≤ slice j :=
    degreePiece_mono G j _ _ (fun a h => congrArg (transverse V) h)
  have hZ : Zs = Z := by
    apply le_antisymm
    · intro z hz
      refine ⟨?_, hz.2⟩
      have hp := project_into G V (transverse V k) hx i _ (fun a => a = k)
        (fun a ha hm => by cases V <;> exact Prod.ext (by assumption) (by assumption)) hz.1.2
      rwa [fix i hz.1.1] at hp
    · intro z hz
      exact ⟨⟨hle i hz.1, degreePiece_mono G i _ _
        (fun a h => congrArg (transverse (!V)) h) hz.1⟩, hz.2⟩
  constructor
  · apply quotientCompare Zs Z Bs B hZ
    intro z
    by_cases hi : i = 0
    · simp [Bs, B, hi]
    simp only [Bs, B, if_neg hi]
    constructor
    · rintro ⟨w,hw,e⟩
      exact ⟨w, degreePiece_le_full G _ _ hw,e⟩
    · rintro ⟨w,hw,e⟩
      refine ⟨cechProj G V (transverse V k) hx w, ?_, ?_⟩
      · exact project_into G V _ hx _ (fun _ => True) _ (fun _ _ h => h)
          (full_le_all G V hx _ hw)
      · change cechDifferential x (cechProj G V (transverse V k) hx w) = (z : CechSpace x)
        rw [← cechProj_comm G V _ hx, show cechDifferential x w = (z : CechSpace x) from e,
          fix i (hle i z.property.1)]
  · intro hk
    have hzero (z : Z) : z = 0 := Subtype.ext (degreePiece_neg G V hx i k hk hneg z.property.1)
    refine ⟨fun a b => ?_⟩
    obtain ⟨za,rfl⟩ := Submodule.Quotient.mk_surjective L a
    obtain ⟨zb,rfl⟩ := Submodule.Quotient.mk_surjective L b
    rw [hzero za, hzero zb]

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_172613.main := by
  intro A T _ _ _ _ _ _ G _ _ _ hneg _ n₁ n₂ x₁ x₂ h₁ h₂ p q i
  exact ⟨OMA.compareAxis G hneg false x₁ h₁.1 i (p,q),
    OMA.compareAxis G hneg true x₂ h₂.1 i (p,q)⟩

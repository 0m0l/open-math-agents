import OMAStatements.S_mo_161031

/-!
Counterexample: G = H × H with H = C₁₁ ⋊ C₅. The invariant
D(σ) = det of the images of σ(x), σ(y) in G^ab ≅ (ZMod 5)² is multiplied by ±1 under
Aut(F₂) and Aut(G), but there are surjections with D = 1 and D = 2.
(Cf. Garion–Shalev, arXiv:0708.3664, on multiple T₂-systems.)
-/

namespace OMA.S_mo_161031.CE

open OMA.S_mo_161031

theorem lin {R : Type} [CommRing R] (f : FreeGroup (Fin 2) →* Multiplicative R)
    (w : FreeGroup (Fin 2)) :
    Multiplicative.toAdd (f w) =
      ((Multiplicative.toAdd (expSum 0 w) : ℤ) : R) * Multiplicative.toAdd (f (FreeGroup.of 0)) +
      ((Multiplicative.toAdd (expSum 1 w) : ℤ) : R) * Multiplicative.toAdd (f (FreeGroup.of 1)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => fin_cases i <;> simp [expSum]
  | inv_of i ih =>
    rw [map_inv f, map_inv (expSum 0), map_inv (expSum 1), toAdd_inv, toAdd_inv, toAdd_inv, ih]
    push_cast; ring
  | mul x y hx hy =>
    rw [map_mul f, map_mul (expSum 0), map_mul (expSum 1), toAdd_mul, toAdd_mul, toAdd_mul, hx, hy]
    push_cast; ring

theorem abDet_pm (φ : MulAut (FreeGroup (Fin 2))) : abDet φ = 1 ∨ abDet φ = -1 := by
  have key : ∀ (i j : Fin 2), Multiplicative.toAdd (expSum i (φ (φ.symm (FreeGroup.of j)))) =
      (Multiplicative.toAdd (expSum 0 (φ.symm (FreeGroup.of j))) : ℤ) *
          Multiplicative.toAdd (expSum i (φ (FreeGroup.of 0))) +
      (Multiplicative.toAdd (expSum 1 (φ.symm (FreeGroup.of j))) : ℤ) *
          Multiplicative.toAdd (expSum i (φ (FreeGroup.of 1))) := by
    intro i j
    have := lin ((expSum i).comp φ.toMonoidHom) (φ.symm (FreeGroup.of j))
    simpa using this
  have e : ∀ i j : Fin 2, Multiplicative.toAdd (expSum i (FreeGroup.of j)) = if j = i then 1 else 0 := by
    intro i j; simp [expSum]
  have k00 := key 0 0
  have k01 := key 0 1
  have k10 := key 1 0
  have k11 := key 1 1
  simp only [MulEquiv.apply_symm_apply, e] at k00 k01 k10 k11
  norm_num at k00 k01 k10 k11
  have h1 : abDet φ * abDet φ.symm = 1 := by
    unfold abDet
    set A00 := Multiplicative.toAdd (expSum 0 (φ (FreeGroup.of 0)))
    set A01 := Multiplicative.toAdd (expSum 1 (φ (FreeGroup.of 0)))
    set A10 := Multiplicative.toAdd (expSum 0 (φ (FreeGroup.of 1)))
    set A11 := Multiplicative.toAdd (expSum 1 (φ (FreeGroup.of 1)))
    set B00 := Multiplicative.toAdd (expSum 0 (φ.symm (FreeGroup.of 0)))
    set B01 := Multiplicative.toAdd (expSum 1 (φ.symm (FreeGroup.of 0)))
    set B10 := Multiplicative.toAdd (expSum 0 (φ.symm (FreeGroup.of 1)))
    set B11 := Multiplicative.toAdd (expSum 1 (φ.symm (FreeGroup.of 1)))
    linear_combination (-(B10 * A01 + B11 * A11)) * k00 - k11 + (B10 * A00 + B11 * A10) * k10
  exact Int.eq_one_or_neg_one_of_mul_eq_one h1


structure H where
  u : ZMod 11
  i : ZMod 5
deriving DecidableEq, Fintype

theorem Hext {a b : H} (h1 : a.u = b.u) (h2 : a.i = b.i) : a = b := by
  cases a; cases b; simp_all

def pw (i : ZMod 5) : ZMod 11 := 4 ^ i.val

theorem pw_add (i j : ZMod 5) : pw (i + j) = pw i * pw j := by
  revert i j; decide

theorem pw_zero : pw 0 = 1 := by decide

instance : Mul H := ⟨fun a b => ⟨a.u + pw a.i * b.u, a.i + b.i⟩⟩
instance : One H := ⟨⟨0, 0⟩⟩
instance : Inv H := ⟨fun a => ⟨-(pw (-a.i) * a.u), -a.i⟩⟩

theorem mul_def (a b : H) : a * b = ⟨a.u + pw a.i * b.u, a.i + b.i⟩ := rfl
theorem one_def : (1 : H) = ⟨0, 0⟩ := rfl
theorem inv_def (a : H) : a⁻¹ = ⟨-(pw (-a.i) * a.u), -a.i⟩ := rfl

instance : Group H := Group.ofLeftAxioms
  (fun a b c => by
    refine Hext ?_ ?_ <;> simp only [mul_def, pw_add] <;> ring)
  (fun a => by refine Hext ?_ ?_ <;> simp [mul_def, one_def, pw_zero])
  (fun a => by
    refine Hext ?_ ?_ <;> simp only [mul_def, inv_def, one_def]
    · ring
    · ring)

abbrev G := H × H


theorem L1 : ∀ h : H, h ^ 11 = 1 → h.i = 0 := by decide

theorem L2 : ∀ h : H, h ^ 5 = 1 → h.i = 0 → h = 1 := by decide

theorem pw_eq_one : ∀ i : ZMod 5, pw i = 1 → i = 0 := by decide

theorem pw_inj : ∀ a b : ZMod 5, pw a = pw b → a = b := by decide

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem L3 (h k : H) (hk : k.i = 0) (hc : h * k = k * h) : h.i = 0 ∨ k = 1 := by
  have := congrArg H.u hc
  simp only [mul_def, hk, pw_zero] at this
  have h2 : (pw h.i - 1) * k.u = 0 := by linear_combination this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; exact pw_eq_one _ (sub_eq_zero.mp h3)
  · right; refine Hext ?_ ?_
    · simpa [one_def] using h3
    · simpa [one_def] using hk

theorem powH (u : ZMod 11) (n : ℕ) : (⟨u, 0⟩ : H) ^ n = ⟨n * u, 0⟩ := by
  induction n with
  | zero => rw [pow_zero]; refine Hext ?_ ?_ <;> simp [one_def]
  | succ n ih =>
    rw [pow_succ, ih, mul_def]
    refine Hext ?_ ?_
    · simp [pw_zero]; ring
    · simp

theorem conjH (h k : H) (hk : k.i = 0) : h * k = k ^ (4 ^ h.i.val) * h := by
  obtain ⟨u, i⟩ := k
  simp only at hk
  subst hk
  rw [powH, mul_def, mul_def]
  refine Hext ?_ ?_
  · simp [pw]; ring
  · simp

theorem cancelH (k : H) (hk : k.i = 0) (hne : k ≠ 1) (a b : ZMod 5)
    (h : k ^ (4 ^ a.val) = k ^ (4 ^ b.val)) : a = b := by
  obtain ⟨u, i⟩ := k
  simp only at hk
  subst hk
  rw [powH, powH] at h
  have hu : u ≠ 0 := by
    intro hu; apply hne; subst hu; rfl
  have := congrArg H.u h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at this
  apply pw_inj
  unfold pw
  exact mul_right_cancel₀ hu this


def Dp (a b : G) : ZMod 5 := a.1.i * b.2.i - a.2.i * b.1.i

theorem side (α : MulAut G) (e g0 : G) (c : G → ZMod 5) (he : e ^ 11 = 1) (hg0 : g0 ^ 5 = 1)
    (hg0n : g0 ≠ 1) (hc : g0 * e = e * g0) (hen : e ≠ 1)
    (conj : ∀ g : G, g * e = e ^ (4 ^ (c g).val) * g) :
    (∀ g, c g = (α g).1.i) ∨ (∀ g, c g = (α g).2.i) := by
  set m := α e with hm
  have hm11 : m ^ 11 = 1 := by rw [hm, ← map_pow, he, map_one]
  have hm1 : m.1.i = 0 := L1 _ (by rw [← Prod.pow_fst, hm11]; rfl)
  have hm2 : m.2.i = 0 := L1 _ (by rw [← Prod.pow_snd, hm11]; rfl)
  have hmn : m ≠ 1 := by
    rw [hm]; intro h; exact hen (by simpa using h)
  set gg := α g0 with hgg
  have hgg5 : gg ^ 5 = 1 := by rw [hgg, ← map_pow, hg0, map_one]
  have hggn : gg ≠ 1 := by
    rw [hgg]; intro h; exact hg0n (by simpa using h)
  have hggc : gg * m = m * gg := by rw [hgg, hm, ← map_mul, hc, map_mul]
  have conj' : ∀ g : G, α g * m = m ^ (4 ^ (c g).val) * α g := by
    intro g; rw [hm, ← map_pow, ← map_mul, ← map_mul, conj g]
  by_cases h1 : gg.1.i = 0
  · have h2 : gg.2.i ≠ 0 := by
      intro h2; apply hggn
      exact Prod.ext (L2 _ (by rw [← Prod.pow_fst, hgg5]; rfl) h1)
        (L2 _ (by rw [← Prod.pow_snd, hgg5]; rfl) h2)
    have hm2' : m.2 = 1 := by
      rcases L3 gg.2 m.2 hm2 (by rw [← Prod.snd_mul, hggc]; rfl) with h | h
      · exact absurd h h2
      · exact h
    have hm1n : m.1 ≠ 1 := by
      intro h; exact hmn (Prod.ext h hm2')
    left
    intro g
    have e1 := congrArg Prod.fst (conj' g)
    simp only [Prod.fst_mul, Prod.pow_fst] at e1
    rw [conjH _ _ hm1] at e1
    exact (cancelH _ hm1 hm1n _ _ (mul_right_cancel e1)).symm
  · have hm1' : m.1 = 1 := by
      rcases L3 gg.1 m.1 hm1 (by rw [← Prod.fst_mul, hggc]; rfl) with h | h
      · exact absurd h h1
      · exact h
    have hm2n : m.2 ≠ 1 := by
      intro h; exact hmn (Prod.ext hm1' h)
    right
    intro g
    have e1 := congrArg Prod.snd (conj' g)
    simp only [Prod.snd_mul, Prod.pow_snd] at e1
    rw [conjH _ _ hm2] at e1
    exact (cancelH _ hm2 hm2n _ _ (mul_right_cancel e1)).symm

theorem autD (α : MulAut G) (a b : G) : Dp (α a) (α b) = Dp a b ∨ Dp (α a) (α b) = -Dp a b := by
  have s1 := side α (⟨1, 0⟩, 1) (1, ⟨0, 1⟩) (fun g => g.1.i) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      intro g; refine Prod.ext ?_ ?_
      · simp only [Prod.fst_mul, Prod.pow_fst]; exact conjH _ _ rfl
      · simp)
  have s2 := side α (1, ⟨1, 0⟩) (⟨0, 1⟩, 1) (fun g => g.2.i) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      intro g; refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_mul, Prod.pow_snd]; exact conjH _ _ rfl)
  rcases s1 with h1 | h1 <;> rcases s2 with h2 | h2
  · exfalso
    have x1 := h1 (⟨0, 1⟩, 1)
    have x2 := h2 (⟨0, 1⟩, 1)
    rw [← x1] at x2; exact absurd x2 (by decide)
  · left; unfold Dp; rw [← h1, ← h1, ← h2, ← h2]
  · right; unfold Dp; rw [← h1, ← h1, ← h2, ← h2]; ring
  · exfalso
    have x1 := h1 (⟨0, 1⟩, 1)
    have x2 := h2 (⟨0, 1⟩, 1)
    rw [← x1] at x2; exact absurd x2 (by decide)


def cH : H →* Multiplicative (ZMod 5) where
  toFun h := Multiplicative.ofAdd h.i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem detφ (ρ : FreeGroup (Fin 2) →* G) (φ : MulAut (FreeGroup (Fin 2))) :
    Dp (ρ (φ (FreeGroup.of 0))) (ρ (φ (FreeGroup.of 1))) =
      (abDet φ : ZMod 5) * Dp (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) := by
  have l1 := fun w => lin ((cH.comp (MonoidHom.fst H H)).comp ρ) w
  have l2 := fun w => lin ((cH.comp (MonoidHom.snd H H)).comp ρ) w
  have a1 := l1 (φ (FreeGroup.of 0))
  have a2 := l1 (φ (FreeGroup.of 1))
  have a3 := l2 (φ (FreeGroup.of 0))
  have a4 := l2 (φ (FreeGroup.of 1))
  change (ρ _).1.i = _ * (ρ _).1.i + _ * (ρ _).1.i at a1 a2
  change (ρ _).2.i = _ * (ρ _).2.i + _ * (ρ _).2.i at a3 a4
  unfold Dp abDet
  rw [a1, a2, a3, a4]
  push_cast
  ring

theorem orbit (ρ σ : FreeGroup (Fin 2) →* G) (α : MulAut G) (φ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ w, σ w = α (ρ (φ w))) :
    Dp (σ (FreeGroup.of 0)) (σ (FreeGroup.of 1)) = Dp (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) ∨
    Dp (σ (FreeGroup.of 0)) (σ (FreeGroup.of 1)) = -Dp (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) := by
  rw [h, h]
  have hd := detφ ρ φ
  rcases abDet_pm φ with e | e <;> rw [e] at hd <;> push_cast at hd <;>
    rcases autD α (ρ (φ (FreeGroup.of 0))) (ρ (φ (FreeGroup.of 1))) with k | k <;> rw [k, hd]
  · left; ring
  · right; ring
  · right; ring
  · left; ring

def aa : G := (⟨0, 1⟩, ⟨1, 0⟩)
def bb : G := (⟨1, 0⟩, ⟨0, 1⟩)

def σ1 : FreeGroup (Fin 2) →* G := FreeGroup.lift ![aa, bb]
def σ2 : FreeGroup (Fin 2) →* G := FreeGroup.lift ![aa, bb ^ 2]

theorem powT (n : ℕ) : (⟨0, 1⟩ : H) ^ n = ⟨0, n⟩ := by
  induction n with
  | zero => rw [pow_zero]; refine Hext ?_ ?_ <;> simp [one_def]
  | succ n ih =>
    rw [pow_succ, ih, mul_def]
    refine Hext ?_ ?_
    · simp
    · simp

theorem decomp (g : G) : g =
    ((⟨1, 0⟩, 1) : G) ^ g.1.u.val * ((⟨0, 1⟩, 1) : G) ^ g.1.i.val *
      (((1, ⟨1, 0⟩) : G) ^ g.2.u.val * ((1, ⟨0, 1⟩) : G) ^ g.2.i.val) := by
  obtain ⟨⟨u, i⟩, ⟨v, j⟩⟩ := g
  simp only [Prod.pow_mk, one_pow, powH, powT, Prod.mk_mul_mk, mul_one, one_mul,
    ZMod.natCast_val, ZMod.cast_id', id, mul_def]
  refine Prod.ext (Hext ?_ ?_) (Hext ?_ ?_) <;> simp [pw_zero]

theorem surj1 : Function.Surjective σ1 := by
  intro g
  have m : g ∈ σ1.range := by
    rw [decomp g]
    have h1 : ((⟨1, 0⟩, 1) : G) ∈ σ1.range := ⟨FreeGroup.of 1 ^ 45, by simp [σ1]; decide⟩
    have h2 : ((⟨0, 1⟩, 1) : G) ∈ σ1.range := ⟨FreeGroup.of 0 ^ 11, by simp [σ1]; decide⟩
    have h3 : ((1, ⟨1, 0⟩) : G) ∈ σ1.range := ⟨FreeGroup.of 0 ^ 45, by simp [σ1]; decide⟩
    have h4 : ((1, ⟨0, 1⟩) : G) ∈ σ1.range := ⟨FreeGroup.of 1 ^ 11, by simp [σ1]; decide⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ h1 _) (Subgroup.pow_mem _ h2 _))
      (Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 _) (Subgroup.pow_mem _ h4 _))
  exact m

theorem surj2 : Function.Surjective σ2 := by
  intro g
  obtain ⟨w, hw⟩ := surj1 g
  let ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 ^ 1513]
  have hc : σ2.comp ψ = σ1 := by
    refine FreeGroup.ext_hom _ _ (fun k => ?_)
    have hb : bb ^ 55 = 1 := by decide
    fin_cases k
    · simp [ψ, σ1, σ2]
    · simp only [ψ, σ1, σ2, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [map_pow, FreeGroup.lift_apply_of]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← pow_mul, show 2 * 1513 = 55 * 55 + 1 by norm_num, pow_succ, pow_mul, hb, one_pow,
        one_mul]
  exact ⟨ψ w, by rw [← hw, ← hc]; rfl⟩

end OMA.S_mo_161031.CE

open OMA.S_mo_161031.CE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161031.main) := by
  intro hmain
  have hn : ¬ ∀ g h : G, g * h = h * g := by
    intro h; exact absurd (h aa bb) (by decide)
  have hA : OMA.S_mo_161031.AlmostNice G := by
    rcases hmain G hn ⟨σ1, surj1⟩ with ⟨ρ, hρ, h⟩ | h
    · exact ⟨ρ, hρ, fun σ hσ => by
        obtain ⟨α, φ, -, hw⟩ := h σ hσ
        exact ⟨α, φ, hw⟩⟩
    · exact h
  obtain ⟨ρ, -, h⟩ := hA
  obtain ⟨α1, φ1, h1⟩ := h σ1 surj1
  obtain ⟨α2, φ2, h2⟩ := h σ2 surj2
  have e1 : Dp (σ1 (FreeGroup.of 0)) (σ1 (FreeGroup.of 1)) = 1 := by
    simp [σ1]; decide
  have e2 : Dp (σ2 (FreeGroup.of 0)) (σ2 (FreeGroup.of 1)) = 2 := by
    simp [σ2]; decide
  have o1 := orbit ρ σ1 α1 φ1 h1
  have o2 := orbit ρ σ2 α2 φ2 h2
  rw [e1] at o1
  rw [e2] at o2
  generalize Dp (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) = d at o1 o2
  rcases o1 with r | r <;> rcases o2 with q | q
  · rw [← r] at q; exact absurd q (by decide)
  · rw [← r] at q; exact absurd q (by decide)
  · rw [show d = -1 by rw [r]; ring] at q; exact absurd q (by decide)
  · rw [show d = -1 by rw [r]; ring] at q; exact absurd q (by decide)
